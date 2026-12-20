import FixedSep.Link
import FixedSep.Tests

/-!
# Validation tests for the link and degree packet

Positive and negative controls for `FixedSep/Link.lean` (G1 spec
`notes/g1-specs/2026-10-17-fixedsep-link.md`, point 3). Values by `decide`; the negative controls
each satisfy every hypothesis of the theorem they test but one, and fail its conclusion.
-/

namespace FixedSep.LinkTests

open FixedSep FixedSep.Tests

/-! ## Positive controls -/

example : (List.finRange 6).map octa.deg = [4, 4, 4, 4, 4, 4] := by decide

theorem octa_card_cone : (Finset.univ.filter fun v => octa.deg v ≠ 6).card = 6 := by decide

theorem octa_curvature_count : 2 * (Finset.univ.filter fun v => octa.deg v = 4).card +
    (Finset.univ.filter fun v => octa.deg v = 5).card = 12 :=
  curvature_count octa_isPrimeSixNet (by decide)

example : (List.finRange 6).all (fun v => (octa.linkArcs v).length == octa.deg v) = true := by
  decide

/-- The faces at vertex `0` of the octahedron in cyclic order `1 → 2 → 4 → 5 → 1`. -/
example : ((List.range 4).map fun k => (octa.linkIter 0 1 k, octa.linkIter 0 1 (k + 1))).Perm
    (octa.linkArcs 0) := by decide

example : (List.finRange 10).map net10.deg = [4, 4, 5, 5, 6, 6, 5, 5, 4, 4] := by decide

theorem net10_card_cone : (Finset.univ.filter fun v => net10.deg v ≠ 6).card = 8 := by decide

theorem net10_sum_six_sub_deg : ∑ v, (6 - (net10.deg v : ℤ)) = 12 :=
  sum_six_sub_deg (by decide : net10.closedOrientedB = true) (by decide)

/-- The tetrahedron. -/
abbrev tetra : Net := { V := 4, faces := [(0,1,2), (0,2,3), (0,3,1), (1,3,2)] }

example : tetra.closedOrientedB = true ∧ tetra.sphereLikeB = true ∧ tetra.isPrimeB = true ∧
    (List.finRange 4).map tetra.deg = [3, 3, 3, 3] := by decide

theorem tetra_V_eq_four : tetra.V = 4 :=
  V_eq_four_of_deg_eq_three (by decide : tetra.closedOrientedB = true) (by decide) (by decide)
    (by decide : tetra.isPrimeB = true) 0 (by decide)

/-! ## Negative controls -/

/-- `sum_six_sub_deg` needs Euler's formula: on the seven-vertex torus (closed oriented,
connected, every link one cycle) every degree is 6, so `Σ (6 − deg) = 0`. -/
example : torus7.closedOrientedB = true ∧ torus7.connectedB = true ∧
    (List.finRange 7).all torus7.linkCycleB = true ∧ torus7.eulerB = false ∧
    (List.finRange 7).map torus7.deg = List.replicate 7 6 := by decide

/-- A two-face pillow and a disjoint seven-vertex torus. -/
abbrev pillowTorus : Net :=
  mkNetR 10 (by decide)
    ([(0,1,2), (0,2,1)] ++
      (List.range 7).flatMap fun i =>
        [(3 + i, 3 + (i+1) % 7, 3 + (i+3) % 7), (3 + i, 3 + (i+3) % 7, 3 + (i+2) % 7)])

/-- `three_le_deg` needs connectivity: closed oriented, every link one cycle, Euler's formula,
disconnected, and a vertex of degree 2. -/
example : pillowTorus.closedOrientedB = true ∧ pillowTorus.eulerB = true ∧
    (List.finRange 10).all pillowTorus.linkCycleB = true ∧ pillowTorus.connectedB = false ∧
    pillowTorus.deg 0 = 2 := by decide

/-- Torus vertex `j` of the wedge: `0` stays, `1, …, 6` become `6, …, 11`. -/
abbrev wedgeLabel (j : Nat) : Nat := if j % 7 = 0 then 0 else 5 + j % 7

/-- A pillow, a tetrahedron and a seven-vertex torus wedged at vertex `0`. -/
abbrev wedge : Net :=
  mkNetR 12 (by decide)
    ([(0,1,2), (0,2,1), (0,3,4), (0,4,5), (0,5,3), (3,5,4)] ++
      ((List.range 7).flatMap fun i => [(i, i+1, i+3), (i, i+3, i+2)]).map fun f =>
        (wedgeLabel f.1, wedgeLabel f.2.1, wedgeLabel f.2.2))

/-- `three_le_deg` needs the link cycles: closed oriented, connected, Euler's formula, every link
but vertex `0`'s one cycle, and vertices of degree 2. -/
example : wedge.closedOrientedB = true ∧ wedge.connectedB = true ∧ wedge.eulerB = true ∧
    wedge.linkCycleB 0 = false ∧ (List.finRange 12).all (fun v => v == 0 || wedge.linkCycleB v) ∧
    (List.finRange 12).map wedge.deg = [11, 2, 2, 3, 3, 3, 6, 6, 6, 6, 6, 6] := by decide

/-- `linkIter_exact_period` needs `linkCycleB`: at vertex `0` of the pinched octahedra there are
8 arcs and the orbit of the first arc start returns after 4 steps. -/
example : (pinchedOcta.linkArcs 0).length = 8 ∧ (pinchedOcta.linkArcs 0).head? = some (1, 2) ∧
    pinchedOcta.linkIter 0 1 4 = 1 := by decide

/-- The triangular bipyramid. -/
abbrev bipyr3 : Net :=
  { V := 5, faces := [(3,0,1), (3,1,2), (3,2,0), (4,1,0), (4,2,1), (4,0,2)] }

/-- `V_eq_four_of_deg_eq_three` needs primality: a sphere with a vertex of degree 3 and five
vertices; `{0, 1, 2}` is a 3-cycle bounding no face. -/
example : bipyr3.closedOrientedB = true ∧ bipyr3.sphereLikeB = true ∧ bipyr3.isPrimeB = false ∧
    bipyr3.deg 3 = 3 := by decide

end FixedSep.LinkTests
