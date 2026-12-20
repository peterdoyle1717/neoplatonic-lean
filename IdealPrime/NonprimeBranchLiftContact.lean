import IdealPrime.NonprimeUnitFaceFoot
import IdealPrime.NonprimeActualSecondContact

/-! Exact contact of every off-core lift in a one- or two-cell branch. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg

private theorem face_lift_contact {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    {u v w t : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (ht : 0 ≤ t) :
    let P := u • R.vec f.1 + v • R.vec f.2.1 + w • R.vec f.2.2
    let height := Real.sqrt (2*(u*v+v*w+w*u))
    let q := height⁻¹ • P
    let X := P + t • idealFaceOutwardNormal R f
    q ∈ idealUnitCore R ∧ ∀ x ∈ idealUnitCore R,
      height ≤ -FixedSep.mink X x ∧ (-FixedSep.mink X x = height ↔ x = q) := by
  intro P height q X
  let n := idealFaceOutwardNormal R f
  obtain ⟨_,hAn,hBn,hCn,hoff⟩ := ideal_face_outward_normal hN R hR hf
  have hn (i : Fin N.V) : FixedSep.mink n (R.vec i) ≤ 0 := by
    by_cases hi : OffFace f i
    · exact (hoff i hi).le
    · simp only [OffFace,not_and_or,not_not] at hi
      rcases hi with rfl | rfl | rfl
      · exact ((mink_comm _ _).trans hAn).le
      · exact ((mink_comm _ _).trans hBn).le
      · exact ((mink_comm _ _).trans hCn).le
  have hheight : 0 < height := Real.sqrt_pos.2 (by positivity)
  have hq : q ∈ idealUnitCore R := (ideal_unit_open_face_foot hN R hf hu hv hw).1
  have hres : FixedSep.mink (t • n) q = 0 := by
    simp only [q,P,FixedSep.mink,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hAn hBn hCn ⊢
    linear_combination (t*height⁻¹)*(u*hAn+v*hBn+w*hCn)
  have hs (x : Fin 4 → ℝ) (hx : x ∈ idealUnitCore R) :
      FixedSep.mink (t • n) x ≤ 0 := by
    rw [mink_comm,mink_smul_right,mink_comm x n]
    exact mul_nonpos_of_nonneg_of_nonpos ht (ideal_unit_core_support R n hn x hx)
  have hX : X = height • q + t • n := by
    simp only [X,q,n,smul_smul,mul_inv_cancel₀ hheight.ne',one_smul]
  rw [hX]
  exact ⟨hq,support_height_contact _ q _ hheight (fun _ hx => hx.1) hq hres hs⟩

theorem ideal_first_branch_lift_face_contact {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d) :
    let A := R.vec f.1
    let B := R.vec f.2.1
    let C := R.vec f.2.2
    let D := outwardApex A B C (idealFaceOutwardNormal R f)
    let X := a • A + b • B + c • C + d • D
    let u := a+d/2
    let v := b+d/2
    let w := c+d/2
    let height := Real.sqrt (2*(u*v+v*w+w*u))
    let q := height⁻¹ • (u • A+v • B+w • C)
    q ∈ idealUnitCore R ∧ ∀ x ∈ idealUnitCore R,
      height ≤ -FixedSep.mink X x ∧ (-FixedSep.mink X x = height ↔ x = q) := by
  intro A B C D X u v w height q
  let n := idealFaceOutwardNormal R f
  let k := Real.sqrt (3/2)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have ht : 0 ≤ k*d := by positivity
  have hX : X = u • A+v • B+w • C+(k*d) • n := by
    funext i
    simp only [X,D,u,v,w,k,outwardApex,n,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hX]
  exact face_lift_contact hN R hR hf hu hv hw ht

theorem ideal_second_branch_lift_face_contact {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    {a b d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hed : e < d) :
    let A := R.vec f.1
    let B := R.vec f.2.1
    let C := R.vec f.2.2
    let D := outwardApex A B C (idealFaceOutwardNormal R f)
    let E := reflectedApex A B D C
    let X := a • A + b • B + d • D + e • E
    let u := a+d/2+3*e/2
    let v := b+d/2+3*e/2
    let w := (d-e)/2
    let height := Real.sqrt (2*(u*v+v*w+w*u))
    let q := height⁻¹ • (u • A+v • B+w • C)
    q ∈ idealUnitCore R ∧ ∀ x ∈ idealUnitCore R,
      height ≤ -FixedSep.mink X x ∧ (-FixedSep.mink X x = height ↔ x = q) := by
  intro A B C D E X u v w height q
  let n := idealFaceOutwardNormal R f
  let k := Real.sqrt (3/2)
  have hd : 0 < d := lt_of_le_of_lt he hed
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hw : 0 < w := div_pos (sub_pos.mpr hed) (by norm_num)
  have ht : 0 ≤ k*(d+e) := by positivity
  have hX : X = u • A+v • B+w • C+(k*(d+e)) • n := by
    funext i
    simp only [X,D,E,u,v,w,k,outwardApex,reflectedApex,n,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul]
    ring
  rw [hX]
  exact face_lift_contact hN R hR hf hu hv hw ht

theorem ideal_second_branch_lift_edge_contact {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R) {i j l : Fin N.V}
    (hf : (i,j,l) ∈ N.faces) (hLi : N.linkCycleB i = true) (hLj : N.linkCycleB j = true)
    (hi : N.deg i = 4) (hj : N.deg j = 4)
    {a b d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hde : d ≤ e)
    (hpos : 0 < d+e) :
    let A := R.vec i
    let B := R.vec j
    let C := R.vec l
    let D := outwardApex A B C (idealFaceOutwardNormal R (i,j,l))
    let E := reflectedApex A B D C
    let X := a • A + b • B + d • D + e • E
    let u := a+d+e
    let v := b+d+e
    let height := Real.sqrt (2*u*v)
    let q := height⁻¹ • (u • A+v • B)
    q ∈ idealUnitCore R ∧ ∀ x ∈ idealUnitCore R,
      height ≤ -FixedSep.mink X x ∧ (-FixedSep.mink X x = height ↔ x = q) := by
  exact ideal_second_branch_lift_arc_contact hN R hR ((mem_linkArcs_iff hN).mpr (Or.inl hf))
    hLi hLj hi hj ha hb hd hde hpos

end IdealPrime.Nonprime
