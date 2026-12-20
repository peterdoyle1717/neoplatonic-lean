import IdealPrime.NonprimeBranchLiftContact
import IdealPrime.NonprimeCyclicEdgeContact
import IdealPrime.NonprimeProjectiveHull

/-! Contacts of all closed branch-hull points outside the closed core. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FiniteRadius

private theorem klein_hull_four_lifts (A B C D X : Fin 4 → ℝ)
    (hA : 0 < A 3) (hB : 0 < B 3) (hC : 0 < C 3) (hD : 0 < D 3) (hX : 0 < X 3) :
    klein X ∈ convexHull ℝ ({klein A,klein B,klein C,klein D} : Set (Fin 3 → ℝ)) ↔
      ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ X = a • A+b • B+c • C+d • D := by
  let V : Fin 4 → Fin 4 → ℝ := ![A,B,C,D]
  have hV (i : Fin 4) : 0 < V i 3 := by fin_cases i <;> assumption
  have hset : Set.range (klein ∘ V) = {klein A,klein B,klein C,klein D} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [V]
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩]
  rw [← hset,klein_mem_hull_iff_nonneg_sum V hV X hX]
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨w 0,w 1,w 2,w 3,hw 0,hw 1,hw 2,hw 3,by simpa [V,Fin.sum_univ_four] using h⟩
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,h⟩
    let w : Fin 4 → ℝ := ![a,b,c,d]
    refine ⟨w,fun i => ?_,?_⟩
    · fin_cases i <;> assumption
    · simpa [V,w,Fin.sum_univ_four] using h

private theorem positive_face_contact_weights {N : Net} (R : IdealRealization N)
    {a b c : Fin N.V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    {u v w h : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hh : 0 < h) :
    ∃ s : Fin N.V → ℝ, (∀ i ∈ faceVerts (a,b,c), 0 < s i) ∧
      h⁻¹ • (u • R.vec a+v • R.vec b+w • R.vec c) =
        ∑ i ∈ faceVerts (a,b,c), s i • R.vec i := by
  classical
  let s (i : Fin N.V) := h⁻¹ * (if i = a then u else if i = b then v else w)
  have ha : s a = h⁻¹*u := by simp [s]
  have hb : s b = h⁻¹*v := by simp [s,hab.symm]
  have hc : s c = h⁻¹*w := by simp [s,hca,hbc.symm]
  refine ⟨s,fun i hi => ?_,?_⟩
  · simp only [faceVerts,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · rw [ha]; positivity
    · rw [hb]; positivity
    · rw [hc]; positivity
  · simp [faceVerts,Finset.sum_insert,hab,hbc,hca.symm,ha,hb,hc,smul_add,smul_smul,add_assoc]

set_option maxHeartbeats 800000 in
theorem ideal_first_closed_branch_contact {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (X : Fin 4 → ℝ) (hX : 0 < X 3) :
    let A := R.vec f.1
    let B := R.vec f.2.1
    let C := R.vec f.2.2
    let D := outwardApex A B C (idealFaceOutwardNormal R f)
    klein X ∈ convexHull ℝ ({klein A,klein B,klein C,klein D} : Set (Fin 3 → ℝ)) →
    klein X ∉ convexHull ℝ (Set.range (klein ∘ R.vec)) →
    ∃ q ∈ idealUnitCore R, ∃ h : ℝ, ∃ s : Fin N.V → ℝ,
      (∀ i ∈ faceVerts f, 0 < s i) ∧ q = (∑ i ∈ faceVerts f, s i • R.vec i) ∧
      ∀ x ∈ idealUnitCore R, h ≤ -FixedSep.mink X x ∧ (-FixedSep.mink X x = h ↔ x = q) := by
  rcases f with ⟨i,j,k⟩
  intro A B C D hHull hOut
  have hD := (ideal_face_outward_apex hN R hR hf).2.1
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hEq⟩ :=
    (klein_hull_four_lifts A B C D X (R.future i) (R.future j) (R.future k) hD hX).mp hHull
  have hd' : 0 < d := by
    by_contra! hn
    have hz : d = 0 := le_antisymm hn hd
    have hmem := (klein_hull_four_lifts A B C A X (R.future i) (R.future j) (R.future k)
      (R.future i) hX).mpr ⟨a,b,c,0,ha,hb,hc,le_rfl,by simpa [hz] using hEq⟩
    apply hOut
    refine convexHull_mono ?_ hmem
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩,⟨i,rfl⟩]
  let u := a+d/2
  let v := b+d/2
  let w := c+d/2
  let h := Real.sqrt (2*(u*v+v*w+w*u))
  let q := h⁻¹ • (u • A+v • B+w • C)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have hh : 0 < h := by dsimp only [h]; positivity
  obtain ⟨hij,hjk,hki⟩ := face_adj hN hf
  obtain ⟨s,hs,hq⟩ := positive_face_contact_weights R hij.ne hjk.ne hki.ne hu hv hw hh
  obtain ⟨hmem,hmin⟩ := ideal_first_branch_lift_face_contact hN R hR hf ha hb hc hd'
  refine ⟨q,hmem,h,s,hs,hq,?_⟩
  rw [hEq]
  exact hmin

private theorem ideal_arc_open_face_foot {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) {a b c : Fin N.V} (harc : (b,c) ∈ N.linkArcs a)
    {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    let h := Real.sqrt (2*(u*v+v*w+w*u))
    h⁻¹ • (u • R.vec a+v • R.vec b+w • R.vec c) ∈ idealUnitCore R := by
  rcases (mem_linkArcs_iff hN).mp harc with hf | hf | hf
  · exact (ideal_unit_open_face_foot hN R hf hu hv hw).1
  · have h₁ : Real.sqrt (2*(w*u+u*v+v*w)) = Real.sqrt (2*(u*v+v*w+w*u)) := by congr 1; ring
    have h₂ : w • R.vec c+u • R.vec a+v • R.vec b = u • R.vec a+v • R.vec b+w • R.vec c := by abel
    simpa only [h₁,h₂] using (ideal_unit_open_face_foot hN R hf hw hu hv).1
  · have h₁ : Real.sqrt (2*(v*w+w*u+u*v)) = Real.sqrt (2*(u*v+v*w+w*u)) := by congr 1; ring
    have h₂ : v • R.vec b+w • R.vec c+u • R.vec a = u • R.vec a+v • R.vec b+w • R.vec c := by abel
    simpa only [h₁,h₂] using (ideal_unit_open_face_foot hN R hf hv hw hu).1

set_option maxHeartbeats 1000000 in
theorem ideal_second_closed_branch_contact {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : StrictlyConvex R) {i j k : Fin N.V}
    (harc : (j,k) ∈ N.linkArcs i) (hLi : N.linkCycleB i = true) (hLj : N.linkCycleB j = true)
    (hi : N.deg i = 4) (hj : N.deg j = 4)
    (X : Fin 4 → ℝ) (hX : 0 < X 3) :
    let A := R.vec i
    let B := R.vec j
    let C := R.vec k
    let D := outwardApex A B C (idealFaceOutwardNormal R (i,j,k))
    let E := reflectedApex A B D C
    klein X ∈ convexHull ℝ ({klein A,klein B,klein D,klein E} : Set (Fin 3 → ℝ)) →
    klein X ∉ convexHull ℝ (Set.range (klein ∘ R.vec)) →
    ∃ S : Finset (Fin N.V), (S = faceVerts (i,j,k) ∨ S = {i,j}) ∧
      ∃ q ∈ idealUnitCore R, ∃ h : ℝ, ∃ s : Fin N.V → ℝ,
        (∀ l ∈ S, 0 < s l) ∧ q = (∑ l ∈ S, s l • R.vec l) ∧
        ∀ x ∈ idealUnitCore R, h ≤ -FixedSep.mink X x ∧ (-FixedSep.mink X x = h ↔ x = q) := by
  classical
  intro A B C D E hm hOut
  obtain ⟨hij,hjk,hki⟩ := arc_face_edges hN harc
  have hab : i ≠ j := hij.ne
  have hAB : FixedSep.mink A B = -1 := R.equilateral _ _ hij
  have hAC : FixedSep.mink A C = -1 := R.equilateral _ _ hki.symm
  have hBC : FixedSep.mink B C = -1 := R.equilateral _ _ hjk
  obtain ⟨hn,han,hbn,hcn,_⟩ := ideal_arc_face_outward_normal hN R hR harc
  obtain ⟨hd0,had,hbd,hcd,_⟩ := outwardApex_gram A B C _ (R.null i) (R.null j) (R.null k)
    hAB hAC hBC han hbn hcn hn
  have hD : 0 < D 3 := future_of_negative_pairing (R.null i) hd0 (R.future i) (by rw [had]; norm_num)
  obtain ⟨he0,hae,_,_⟩ := reflectedApex_gram A B D C (R.null i) (R.null j) hd0 (R.null k)
    hAB had hbd hAC hBC ((mink_comm _ _).trans hcd)
  have hE : 0 < E 3 := future_of_negative_pairing (R.null i) he0 (R.future i) (by rw [hae]; norm_num)
  obtain ⟨a,b,d,e,ha,hb,hd,he,hEq⟩ :=
    (klein_hull_four_lifts A B D E X (R.future i) (R.future j) hD hE hX).mp hm
  have hpos : 0 < d+e := by
    by_contra! hn
    have hd' : d = 0 := by linarith
    have he' : e = 0 := by linarith
    have hmem := (klein_hull_four_lifts A B A B X (R.future i) (R.future j) (R.future i)
      (R.future j) hX).mpr ⟨a,b,0,0,ha,hb,le_rfl,le_rfl,by simpa [hd',he'] using hEq⟩
    apply hOut
    refine convexHull_mono ?_ hmem
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [⟨i,rfl⟩,⟨j,rfl⟩,⟨i,rfl⟩,⟨j,rfl⟩]
  by_cases hde : d ≤ e
  · let u := a+d+e
    let v := b+d+e
    let h := Real.sqrt (2*u*v)
    let q := h⁻¹ • (u • A+v • B)
    let s (l : Fin N.V) := h⁻¹ * (if l = i then u else v)
    have hu : 0 < u := by dsimp [u]; linarith
    have hv : 0 < v := by dsimp [v]; linarith
    have hh : 0 < h := by dsimp only [h]; positivity
    obtain ⟨hmem,hmin⟩ := ideal_second_branch_lift_arc_contact hN R hR harc hLi hLj hi hj
      ha hb hd hde hpos
    refine ⟨{i,j},Or.inr rfl,q,hmem,h,s,?_,?_,?_⟩
    · intro l hl
      simp only [Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · simp [s]; positivity
      · simp [s,hab.symm]; positivity
    · simp [q,s,A,B,Finset.sum_insert,hab,hab.symm,smul_add,smul_smul]
    · rw [hEq]
      exact hmin
  · let u := a+d/2+3*e/2
    let v := b+d/2+3*e/2
    let w := (d-e)/2
    let h := Real.sqrt (2*(u*v+v*w+w*u))
    let P := u • A+v • B+w • C
    let q := h⁻¹ • P
    let n := idealFaceOutwardNormal R (i,j,k)
    let t := Real.sqrt (3/2)*(d+e)
    have hlt : e < d := lt_of_not_ge hde
    have hu : 0 < u := by dsimp [u]; linarith
    have hv : 0 < v := by dsimp [v]; linarith
    have hw : 0 < w := by dsimp [w]; linarith
    have hh : 0 < h := by dsimp only [h]; positivity
    have hq : q ∈ idealUnitCore R := ideal_arc_open_face_foot hN R harc hu hv hw
    have hEq' : X = P+t • n := by
      rw [hEq]
      funext l
      simp only [E,reflectedApex,D,outwardApex,P,t,n,u,v,w,Pi.add_apply,Pi.sub_apply,
        Pi.smul_apply,smul_eq_mul]
      ring
    have hres : FixedSep.mink (t • n) q = 0 := by
      simp only [q,P,n,FixedSep.mink,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at han hbn hcn ⊢
      linear_combination (t*h⁻¹)*(u*han+v*hbn+w*hcn)
    have hnle (l : Fin N.V) : FixedSep.mink n (R.vec l) ≤ 0 := by
      by_cases hl : OffFace (i,j,k) l
      · exact ((ideal_arc_face_outward_normal hN R hR harc).2.2.2.2 l hl).le
      · simp only [OffFace,not_and_or,not_not] at hl
        rcases hl with rfl | rfl | rfl
        · exact ((mink_comm _ _).trans han).le
        · exact ((mink_comm _ _).trans hbn).le
        · exact ((mink_comm _ _).trans hcn).le
    have hs (x : Fin 4 → ℝ) (hx : x ∈ idealUnitCore R) : FixedSep.mink (t • n) x ≤ 0 := by
      rw [mink_comm,mink_smul_right,mink_comm x n]
      exact mul_nonpos_of_nonneg_of_nonpos (by dsimp [t]; positivity) (ideal_unit_core_support R n hnle x hx)
    have hXq : X = h • q+t • n := by
      rw [hEq']
      simp only [q,smul_smul,mul_inv_cancel₀ hh.ne',one_smul]
    obtain ⟨s,hsPos,hsq⟩ := positive_face_contact_weights R hij.ne hjk.ne hki.ne hu hv hw hh
    refine ⟨faceVerts (i,j,k),Or.inl rfl,q,hq,h,s,hsPos,hsq,?_⟩
    rw [hXq]
    exact support_height_contact _ q _ hh (fun _ hx => hx.1) hq hres hs

end IdealPrime.Nonprime
