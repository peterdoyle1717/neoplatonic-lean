import IdealPrime.NonprimeCyclicEdgeContact

/-! Listed-face forms of the actual cusp frame and edge supports. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FiniteRadius FixedSep.ConvexTurn

theorem ideal_face_edge_cusp_frame {N : Net} (hN : N.ClosedOriented) (R : IdealRealization N)
    (hR : FixedSep.StrictlyConvex R) {b a c : Fin N.V} (hf : (b,a,c) ∈ N.faces) :
    let B := R.vec b
    let A := R.vec a
    let C := R.vec c
    let e₁ := (1/2 : ℝ) • (C-B-A)
    let e₂ := (1/2 : ℝ) • faceNormal B A C
    CuspFrame B A e₁ e₂ ∧ chart B e₁ e₂ C = 1 ∧
      (Real.sqrt 2)⁻¹ • (C-B-A) = Real.sqrt 2 • e₁ ∧
      idealFaceOutwardNormal R (b,a,c) = (-Real.sqrt 2) • e₂ := by
  exact ideal_arc_face_edge_cusp_frame hN R hR ((mem_linkArcs_iff hN).mpr (Or.inl hf))

theorem ideal_degree_four_face_edge_supports {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R) {b a c u : Fin N.V}
    (hf : (b,a,c) ∈ N.faces) (hua : (u,a) ∈ N.linkArcs b)
    (hLa : N.linkCycleB a = true) (hLb : N.linkCycleB b = true)
    (ha : N.deg a = 4) (hb : N.deg b = 4) :
    let B := R.vec b
    let A := R.vec a
    let C := R.vec c
    let m := (Real.sqrt 2)⁻¹ • (C-B-A)
    let n := idealFaceOutwardNormal R (b,a,c)
    ∃ s t : ℝ, 0 < s ∧ s^2+t^2 = 1 ∧ -(1/2 : ℝ) ≤ t ∧
      ∀ x ∈ idealUnitCore R, FixedSep.mink n x ≤ 0 ∧ FixedSep.mink ((-s) • m+(-t) • n) x ≤ 0 := by
  exact ideal_degree_four_arc_edge_supports hN R hR ((mem_linkArcs_iff hN).mpr (Or.inl hf))
    hua hLa hLb ha hb

end IdealPrime.Nonprime
