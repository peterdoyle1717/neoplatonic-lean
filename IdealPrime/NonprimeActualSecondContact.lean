import IdealPrime.NonprimeActualEdgeWedge
import IdealPrime.NonprimeUnitEdgeFoot

/-! The reflected apex has unique horosphere contact on the actual open core edge. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg

theorem ideal_reflected_apex_unique_contact {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R) {b a c : Fin N.V}
    (hf : (b,a,c) ∈ N.faces)
    (hLa : N.linkCycleB a = true) (hLb : N.linkCycleB b = true)
    (ha : N.deg a = 4) (hb : N.deg b = 4) :
    let B := R.vec b
    let A := R.vec a
    let C := R.vec c
    let n := idealFaceOutwardNormal R (b,a,c)
    let D := outwardApex B A C n
    let E := reflectedApex B A D C
    let q := (Real.sqrt 2)⁻¹ • (B+A)
    q ∈ idealUnitCore R ∧ ∀ x ∈ idealUnitCore R,
      Real.sqrt 2 ≤ -FixedSep.mink E x ∧ (-FixedSep.mink E x = Real.sqrt 2 ↔ x = q) := by
  intro B A C n D E q
  have hac : (a,c) ∈ N.linkArcs b := (mem_linkArcs_iff hN).mpr (Or.inl hf)
  obtain ⟨d,hcd⟩ := exists_linkArcs_of_end hN hac
  obtain ⟨u,hdu⟩ := exists_linkArcs_of_end hN hcd
  have hua := (degree_four_link_close hN hLb hb hac hcd hdu).1
  obtain ⟨s,t,hs,hst,ht,hsupp⟩ := ideal_degree_four_face_edge_supports hN R hR hf hua hLa hLb ha hb
  obtain ⟨hba,hac',hcb⟩ := face_adj hN hf
  obtain ⟨_,hBn,hAn,_,_⟩ := ideal_face_outward_normal hN R hR hf
  have hq : q ∈ idealUnitCore R := by
    simpa only [mul_one,one_smul,q,B,A] using
      (ideal_unit_open_edge_foot R hba (s := 1) (t := 1) (by norm_num) (by norm_num)).1
  refine ⟨hq,?_⟩
  exact reflected_apex_contact (idealUnitCore R) B A C n s t
    (R.null b) (R.null a) (R.equilateral _ _ hba) (R.equilateral _ _ hcb.symm)
    (R.equilateral _ _ hac') hBn hAn hs hst ht (fun _ hx => hx.1) hq
    (fun x hx => (hsupp x hx).1) (fun x hx => (hsupp x hx).2)

end IdealPrime.Nonprime
