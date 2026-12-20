import FixedSep.Statement
import Lob.Nets

/-!
# Validation tests for the fixed-separation statement

Positive and negative controls for every predicate in `FixedSep.Statement` (G1 spec
`notes/g1-specs/2026-10-17-fixedsep-statement.md`, point 3). The `Bool` cores are checked by
`decide`; the `Prop` wrappers are definitionally the `Bool` equations.
-/

namespace FixedSep.Tests

open FixedSep

/-! ## Test nets -/

/-- `mkNet`, reducible, so that `Fin N.V` numerals elaborate for the test nets. -/
@[reducible] def mkNetR (V : Nat) (hV : 0 < V) (fs : List (Nat × Nat × Nat)) : Net where
  V := V
  faces := fs.map fun f =>
    (⟨f.1 % V, Nat.mod_lt _ hV⟩, ⟨f.2.1 % V, Nat.mod_lt _ hV⟩, ⟨f.2.2 % V, Nat.mod_lt _ hV⟩)

/-- The octahedron: vertices `0 = +x, 1 = +y, 2 = +z, 3 = −x, 4 = −y, 5 = −z`, every face
counterclockwise from outside. -/
abbrev octa : Net :=
  { V := 6, faces := [(0,1,2), (1,3,2), (3,4,2), (4,0,2), (1,0,5), (3,1,5), (4,3,5), (0,4,5)] }

/-- The octahedron with every face reversed. -/
abbrev octaMirror : Net :=
  { V := 6, faces := [(0,2,1), (1,2,3), (3,2,4), (4,2,0), (1,5,0), (3,5,1), (4,5,3), (0,5,4)] }

/-- The seven-vertex torus (faces `{i, i+1, i+3}` and `{i, i+3, i+2}` mod 7). -/
abbrev torus7 : Net :=
  mkNetR 7 (by decide) ((List.range 7).flatMap fun i => [(i, i+1, i+3), (i, i+3, i+2)])

/-- A tetrahedron and a disjoint seven-vertex torus: `V − E + F = 2`, but disconnected. -/
abbrev sphereTorus : Net :=
  mkNetR 11 (by decide)
    ([(0,1,2), (0,2,3), (0,3,1), (1,3,2)] ++
      (List.range 7).flatMap fun i =>
        [(4 + i, 4 + (i+1) % 7, 4 + (i+3) % 7), (4 + i, 4 + (i+3) % 7, 4 + (i+2) % 7)])

/-- Two octahedra glued at two antipodal vertices (`0` and `3`): connected, `V − E + F = 2`,
but the links of `0` and `3` are two 4-cycles each. -/
abbrev pinchedOcta : Net :=
  mkNetR 10 (by decide)
    [(0,1,2), (1,3,2), (3,4,2), (4,0,2), (1,0,5), (3,1,5), (4,3,5), (0,4,5),
     (0,6,7), (6,3,7), (3,8,7), (8,0,7), (6,0,9), (3,6,9), (8,3,9), (0,8,9)]

/-- The heptagonal bipyramid: a prime triangulated sphere with two vertices of degree 7. -/
abbrev bipyr7 : Net :=
  mkNetR 9 (by decide) ((List.range 7).flatMap fun i => [(i, (i+1) % 7, 7), ((i+1) % 7, i, 8)])

/-! ## The class of prime 6-nets -/

theorem octa_isPrimeSixNet : octa.IsPrimeSixNet :=
  ⟨(by decide : octa.closedOrientedB = true), (by decide : octa.sphereLikeB = true),
    (by decide : octa.isPrimeB = true), (by decide : octa.maxDeg ≤ 6)⟩

theorem net10_isPrimeSixNet : net10.IsPrimeSixNet :=
  ⟨(by decide : net10.closedOrientedB = true), (by decide : net10.sphereLikeB = true),
    (by decide : net10.isPrimeB = true), (by decide : net10.maxDeg ≤ 6)⟩

/-- The double octahedron is a sphere but not prime. -/
example : docta.sphereLikeB = true := by decide

theorem docta_not_isPrimeSixNet : ¬ docta.IsPrimeSixNet := fun h =>
  absurd h.2.2.1 (by decide : ¬ docta.isPrimeB = true)

example : torus7.closedOrientedB = true ∧ torus7.connectedB = true ∧ torus7.eulerB = false ∧
    torus7.sphereLikeB = false := by decide

example : sphereTorus.closedOrientedB = true ∧ sphereTorus.eulerB = true ∧
    sphereTorus.connectedB = false ∧ sphereTorus.sphereLikeB = false := by decide

example : pinchedOcta.closedOrientedB = true ∧ pinchedOcta.connectedB = true ∧
    pinchedOcta.eulerB = true ∧ pinchedOcta.linkCycleB 0 = false ∧
    pinchedOcta.linkCycleB 1 = true ∧ pinchedOcta.sphereLikeB = false := by decide

example : bipyr7.closedOrientedB = true ∧ bipyr7.sphereLikeB = true ∧ bipyr7.isPrimeB = true ∧
    bipyr7.maxDeg = 7 := by decide

/-- Each negative control fails only its intended conjunct: the torus and the disjoint union have
every link one cycle, and in the pinched octahedron only the two glued vertices fail. -/
example : (List.finRange torus7.V).all torus7.linkCycleB = true := by decide

example : (List.finRange sphereTorus.V).all sphereTorus.linkCycleB = true := by decide

example : pinchedOcta.linkCycleB 0 = false ∧ pinchedOcta.linkCycleB 3 = false ∧
    (List.finRange pinchedOcta.V).all
      (fun v => (v == 0) || (v == 3) || pinchedOcta.linkCycleB v) = true := by decide

theorem bipyr7_not_isPrimeSixNet : ¬ bipyr7.IsPrimeSixNet := fun h =>
  absurd h.2.2.2 (by decide : ¬ bipyr7.maxDeg ≤ 6)

/-! ## Cone separation -/

theorem octa_reach0 (v : Fin 6) : octa.graph.Reachable 0 v := by
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact (SimpleGraph.Adj.reachable (show octa.graph.Adj 0 1 by decide)).trans
      (SimpleGraph.Adj.reachable (show octa.graph.Adj 1 3 by decide))
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)

theorem octa_coneSeparated_one : octa.ConeSeparated 1 := fun u v huv _ _ =>
  ((octa_reach0 u).symm.trans (octa_reach0 v)).pos_dist_of_ne huv

theorem octa_not_coneSeparated_two : ¬ octa.ConeSeparated 2 := by
  intro h
  have h2 := h 0 1 (by decide) (by decide) (by decide)
  have hadj : octa.graph.Adj 0 1 := by decide
  have h1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
  simp at h1
  omega

/-! ## Realizations -/

theorem det4_eq (a b c d : Fin 4 → ℝ) : det4 a b c d =
    a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 1 * d 3 - c 3 * d 1)
      + b 3 * (c 1 * d 2 - c 2 * d 1))
    - a 1 * (b 0 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 0 * d 3 - c 3 * d 0)
      + b 3 * (c 0 * d 2 - c 2 * d 0))
    + a 2 * (b 0 * (c 1 * d 3 - c 3 * d 1) - b 1 * (c 0 * d 3 - c 3 * d 0)
      + b 3 * (c 0 * d 1 - c 1 * d 0))
    - a 3 * (b 0 * (c 1 * d 2 - c 2 * d 1) - b 1 * (c 0 * d 2 - c 2 * d 0)
      + b 2 * (c 0 * d 1 - c 1 * d 0)) := by
  simp [det4, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- `(p, 1)` for the six unit vectors `±e_i`. -/
def octaVec : Fin 6 → Fin 4 → ℝ :=
  ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1], ![-1, 0, 0, 1], ![0, -1, 0, 1], ![0, 0, -1, 1]]

theorem octa_adj_iff (a b : Fin 6) :
    octa.graph.Adj a b ↔ a ≠ b ∧ (a : ℕ) % 3 ≠ (b : ℕ) % 3 := by
  revert a b; decide

theorem octaMirror_adj_iff (a b : Fin 6) :
    octaMirror.graph.Adj a b ↔ a ≠ b ∧ (a : ℕ) % 3 ≠ (b : ℕ) % 3 := by
  revert a b; decide

theorem octaVec_null (v : Fin 6) : mink (octaVec v) (octaVec v) = 0 := by
  fin_cases v <;> simp [mink, octaVec]

theorem octaVec_future (v : Fin 6) : 0 < octaVec v 3 := by
  fin_cases v <;> simp [octaVec]

theorem octaVec_equilateral (a b : Fin 6) (h : a ≠ b ∧ (a : ℕ) % 3 ≠ (b : ℕ) % 3) :
    mink (octaVec a) (octaVec b) = -1 := by
  fin_cases a <;> fin_cases b <;> simp_all [mink, octaVec]

/-- The regular ideal octahedron, horoballs tangent along the edges. -/
def octaReal : IdealRealization octa where
  vec := octaVec
  null := octaVec_null
  future := octaVec_future
  equilateral a b h := octaVec_equilateral a b ((octa_adj_iff a b).1 h)

/-- The same vectors for the mirror octahedron. -/
def octaMirrorReal : IdealRealization octaMirror where
  vec := octaVec
  null := octaVec_null
  future := octaVec_future
  equilateral a b h := octaVec_equilateral a b ((octaMirror_adj_iff a b).1 h)

/-- The regular ideal octahedron is strictly convex for faces read counterclockwise from
outside. -/
theorem octaReal_strictlyConvex : StrictlyConvex octaReal := by
  intro f hf x hx
  simp only [octa, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases x <;> simp_all [OffFace, faceDet, det4_eq, octaReal, octaVec]

/-- Reversing every face reverses every sign: the mirror is not strictly convex with the same
vectors. -/
theorem octaMirrorReal_not_strictlyConvex : ¬ StrictlyConvex octaMirrorReal := by
  intro h
  have h1 := h (0, 2, 1) (by simp [octaMirror]) 3 (by unfold OffFace; decide)
  simp [faceDet, det4_eq, octaMirrorReal, octaVec] at h1
  norm_num at h1

/-- The regular ideal octahedron is a convex realization: distinct ideal points, every face plane
supporting, not flat. -/
theorem octaReal_convexRealization : ConvexRealization octaReal := by
  refine ⟨?_, fun f hf x hx => le_of_lt (octaReal_strictlyConvex f hf x hx), ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [mink, octaReal, octaVec] <;> norm_num
  · exact ⟨(0, 1, 2), by simp [octa], 3, by unfold OffFace; decide,
      octaReal_strictlyConvex _ (by simp [octa]) _ (by unfold OffFace; decide)⟩

/-! ## Lorentz transformations -/

theorem isProperLorentz_one : IsProperLorentz 1 := by
  refine ⟨fun x y => by simp, by simp, by simp⟩

/-- A spatial reflection preserves the form but is not proper. -/
theorem reflection_not_proper :
    ¬ IsProperLorentz (Matrix.diagonal ![-1, 1, 1, 1]) := by
  intro h
  have h2 := h.2.1
  simp [Matrix.det_diagonal, Fin.prod_univ_four] at h2
  norm_num at h2

/-- Time reversal composed with a spatial reflection: it preserves the form and has determinant
one, so it fails only the time-orientation clause. -/
theorem timeReversal_preserves :
    (∀ x y : Fin 4 → ℝ, mink ((Matrix.diagonal ![(-1 : ℝ), 1, 1, -1]).mulVec x)
      ((Matrix.diagonal ![(-1 : ℝ), 1, 1, -1]).mulVec y) = mink x y) ∧
    (Matrix.diagonal ![(-1 : ℝ), 1, 1, -1]).det = 1 := by
  refine ⟨fun x y => ?_, ?_⟩
  · simp [mink, Matrix.mulVec_diagonal]
  · simp [Matrix.det_diagonal, Fin.prod_univ_four]

theorem timeReversal_not_proper :
    ¬ IsProperLorentz (Matrix.diagonal ![-1, 1, 1, -1]) := by
  intro h
  have h3 := h.2.2
  simp at h3
  norm_num at h3

end FixedSep.Tests
