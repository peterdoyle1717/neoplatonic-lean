import Lob.Net

/-!
# Literal test nets

The double octahedron (V=9, NOT prime: junction triple pairwise adjacent,
no face) and the prime v10 net CCCACACACACACAAE. Face lists are the
coherently oriented 0-indexed data used by the numerical work
(neo session 2026-07-10; convexity_survey.py / atlas2 records.bends).
The `decide` tests below are the G1 validation invariants.
-/

def mkNet (V : Nat) (hV : 0 < V) (fs : List (Nat × Nat × Nat)) : Net where
  V := V
  faces := fs.map fun f =>
    (⟨f.1 % V, Nat.mod_lt _ hV⟩, ⟨f.2.1 % V, Nat.mod_lt _ hV⟩, ⟨f.2.2 % V, Nat.mod_lt _ hV⟩)

def docta : Net :=
  mkNet 9 (by decide)
    [(0,2,3), (0,3,4), (0,4,1), (5,2,1), (5,3,2), (5,4,3), (5,1,4),
     (0,1,8), (0,7,2), (8,7,0), (6,1,2), (8,1,6), (2,7,6), (6,7,8)]

def net10 : Net :=
  mkNet 10 (by decide)
    [(0,1,2), (0,2,3), (0,3,4), (0,4,1), (1,4,5), (1,5,2), (2,5,6),
     (2,6,3), (3,6,7), (3,7,4), (4,7,8), (4,8,5), (5,8,9), (5,9,6),
     (6,9,7), (7,9,8)]

/-- The Prop wrappers are definitionally the Bool equations, so the
`decide` tests below on the Bool cores certify the Props. -/
theorem closedOriented_iff (N : Net) :
    N.ClosedOriented ↔ N.closedOrientedB = true := Iff.rfl

theorem isPrime_iff (N : Net) : N.IsPrime ↔ N.isPrimeB = true := Iff.rfl

-- G1 validation invariants (session ground truth)
example : docta.faces.length = 14 := by decide
example : net10.faces.length = 16 := by decide
example : docta.edges.length = 21 := by decide
example : net10.edges.length = 24 := by decide
example : docta.closedOrientedB = true := by decide
example : net10.closedOrientedB = true := by decide
example : docta.maxDeg = 6 := by decide
example : net10.maxDeg = 6 := by decide
example : docta.isPrimeB = false := by decide
example : net10.isPrimeB = true := by decide
