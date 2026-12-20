import FixedSep.Convex
import FixedSep.Tests

/-!
# Tests for the convexity packet

Controls for `FixedSep.Convex` (G1 spec `notes/g1-specs/2026-10-17-fixedsep-convex.md`, point 3).
-/

namespace FixedSep.ConvexTests

open FixedSep FixedSep.Tests Matrix

/-- Strictly convex implies convex, on the regular ideal octahedron: a second route to
`octaReal_convexRealization`. -/
theorem octaReal_convexRealization' : ConvexRealization octaReal :=
  convexRealization_of_strictlyConvex octa_isPrimeSixNet.1 octaReal_strictlyConvex

/-- The null hypothesis on `y` is needed: `x = (1,0,0,1)` is future null, `y = (1,1,0,1)` is
spacelike with `y₃ > 0` and `⟨x, y⟩ = 0`, and `y` is not the multiple of `x` that
`eq_smul_of_mink_eq_zero` would give. -/
theorem eq_smul_needs_null :
    let x : Fin 4 → ℝ := ![1, 0, 0, 1]
    let y : Fin 4 → ℝ := ![1, 1, 0, 1]
    mink x x = 0 ∧ mink y y ≠ 0 ∧ 0 < x 3 ∧ 0 < y 3 ∧ mink x y = 0 ∧
      y ≠ (y 3 / x 3) • x := by
  intro x y
  refine ⟨by simp [x, mink], by simp [y, mink], by simp [x], by simp [y], by simp [x, y, mink], ?_⟩
  intro h
  have h1 := congrFun h 1
  simp [x, y] at h1

/-- A spatial reflection reverses a face determinant of the regular ideal octahedron (computed
directly, not through `det4_mulVec`): improper maps reverse orientation. -/
theorem reflection_reverses_faceDet :
    det4 (Matrix.diagonal ![-1, 1, 1, 1] *ᵥ octaVec 0) (Matrix.diagonal ![-1, 1, 1, 1] *ᵥ octaVec 1)
        (Matrix.diagonal ![-1, 1, 1, 1] *ᵥ octaVec 2) (Matrix.diagonal ![-1, 1, 1, 1] *ᵥ octaVec 3)
      = -det4 (octaVec 0) (octaVec 1) (octaVec 2) (octaVec 3) := by
  simp only [det4_eq, Matrix.mulVec_diagonal]
  simp [octaVec]
  norm_num

/-! ## Negative control: fewer than four vertices -/

/-- The dihedron: two triangles on three vertices, every face through every vertex. -/
abbrev dihedron : Net := { V := 3, faces := [(0, 1, 2), (0, 2, 1)] }

theorem dihedron_not_closedOriented : ¬ dihedron.ClosedOriented :=
  (by decide : ¬ dihedron.closedOrientedB = true)

/-- The dihedron fails `closedOrientedB` only through `4 ≤ V`: every other conjunct holds. -/
theorem dihedron_closedOriented_conjuncts :
    ¬ (4 ≤ dihedron.V) ∧
    (dihedron.dedges.all fun e =>
      dihedron.dedges.count e == 1 && dihedron.dedges.contains (e.2, e.1)) = true ∧
    (dihedron.faces.all fun f => f.1 != f.2.1 && f.2.1 != f.2.2 && f.2.2 != f.1) = true ∧
    ((List.finRange dihedron.V).all fun v => dihedron.dedges.any fun e => e.1 == v) = true := by
  decide

theorem dihedron_adj_iff (a b : Fin 3) : dihedron.graph.Adj a b ↔ a ≠ b := by
  revert a b; decide

/-- Three future null vectors with pairwise product `-1`. -/
noncomputable def dihVec : Fin 3 → Fin 4 → ℝ := ![![1, 0, 0, 1], ![-1/2, 0, 0, 1/2], ![1/2, 1, 1, 3/2]]

noncomputable def dihReal : IdealRealization dihedron where
  vec := dihVec
  null := by intro v; fin_cases v <;> simp [mink, dihVec] <;> norm_num
  future := by intro v; fin_cases v <;> simp [dihVec]
  equilateral := by
    intro a b hab
    rw [dihedron_adj_iff] at hab
    fin_cases a <;> fin_cases b <;> simp_all [mink, dihVec] <;> norm_num

/-- With three vertices strict convexity is vacuous ... -/
theorem dihReal_strictlyConvex : StrictlyConvex dihReal := by
  intro f hf x hx
  exfalso
  simp only [dihedron, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> fin_cases x <;> simp [OffFace] at hx

/-- ... and the realization is not convex, so `convexRealization_of_strictlyConvex` needs its
hypothesis `ClosedOriented`. -/
theorem dihReal_not_convexRealization : ¬ ConvexRealization dihReal := by
  rintro ⟨-, -, f, hf, x, hx, -⟩
  simp only [dihedron, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> fin_cases x <;> simp [OffFace] at hx

end FixedSep.ConvexTests
