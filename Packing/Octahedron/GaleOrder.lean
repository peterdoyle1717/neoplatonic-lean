import Packing.Octahedron.GaleParity
import Mathlib

/-!
# The finite Gale-order theorem (lemma C3a, strict part)

Port of the strict-order enumeration of `gale-selection-checker/checker.py`.
Labels are `Fin 6` in the `octFinEquiv` numbering (`A_0,B_0,A_1,B_1,A_2,B_2 ↦
0,5,1,3,2,4`).  For a rank assignment `rank : Fin 6 → ℕ`, a negative pair
`neg`, and a link vertex `k` with corners `octLinkFin k j`, the corner term is

```
ε(k, j) · y(pair k) · y(pair omitted) · sign(rank omitted - rank (opposite k)),
```

`y = -1` on the negative pair and `+1` otherwise, `omitted = octLinkFin k (j+2)`.
The link sum is the sum over the four corners, and the orientation is the
common sign of the six link sums when all agree, else `0`.  The canonical
key is `(L_i, U_i) = (min, max)` of the two ranks of pair `i`.

The theorem: for every one of the 720 strict rank assignments and every
negative pair, a nonzero common sign forces the coordinatewise strict order
of the certificate's cell direction (`certificate.txt`):

```
(neg 0, -1): (1,0,2)   (neg 0, +1): (2,0,1)
(neg 1, -1): (2,1,0)   (neg 1, +1): (0,1,2)
(neg 2, -1): (0,2,1)   (neg 2, +1): (1,2,0)
```

After sorting the midpoints the physical cell is `neg = 1`, sign `+1`,
direction `(0,1,2)` (the paper's pair 2 in 1-based labels; see
`GaleMidpoint.lean`, `sorted_cell`).  The cell `neg = 2`, sign `+1` recorded
in `strict_cell_neg2_pos` is the paper's pair-3 cell with direction
`(1,2,0)`; an earlier version of this comment called it physical, a
0-based/1-based slip (erratum recorded 2026-09-03).  Everything is a kernel
computation by `decide`.
-/

namespace Packing.Octahedron

open OctVertex

/-- The label of the opposite vertex. -/
def oppFin (k : Fin 6) : Fin 6 := octFinEquiv (opposite (octFinEquiv.symm k))

/-- `y_i` sign: `-1` on the negative pair. -/
def ySign (neg i : Fin 3) : ℤ := if i = neg then -1 else 1

/-- Integer sign. -/
def signInt (z : ℤ) : ℤ := if 0 < z then 1 else if z < 0 then -1 else 0

/-- The corner term of the complementary-minor sign. -/
def linkTerm (rank : Fin 6 → ℕ) (neg : Fin 3) (k : Fin 6) (j : Fin 4) : ℤ :=
  parityEps k j * ySign neg (pairFin k) * ySign neg (pairFin (octLinkFin k (j + 2))) *
    signInt ((rank (octLinkFin k (j + 2)) : ℤ) - rank (oppFin k))

/-- The link sum over the four corners. -/
def linkSum (rank : Fin 6 → ℕ) (neg : Fin 3) (k : Fin 6) : ℤ :=
  linkTerm rank neg k 0 + linkTerm rank neg k 1 + linkTerm rank neg k 2 + linkTerm rank neg k 3

/-- The common orientation of the six links, `0` when they disagree. -/
def commonSign (rank : Fin 6 → ℕ) (neg : Fin 3) : ℤ :=
  if (List.finRange 6).all (fun k => decide (0 < linkSum rank neg k)) then 1
  else if (List.finRange 6).all (fun k => decide (linkSum rank neg k < 0)) then -1
  else 0

/-- The labels of `A_i = (i, false)` and `B_i = (i, true)`. -/
def labelA (i : Fin 3) : Fin 6 := octFinEquiv (OctVertex.A i)
def labelB (i : Fin 3) : Fin 6 := octFinEquiv (OctVertex.B i)

theorem labelA_eq (i : Fin 3) : labelA i = octFinEquiv (i, false) := rfl
theorem labelB_eq (i : Fin 3) : labelB i = octFinEquiv (i, true) := rfl

/-- Lower and upper endpoint ranks of pair `i`. -/
def lowerKey (rank : Fin 6 → ℕ) (i : Fin 3) : ℕ := min (rank (labelA i)) (rank (labelB i))
def upperKey (rank : Fin 6 → ℕ) (i : Fin 3) : ℕ := max (rank (labelA i)) (rank (labelB i))

/-- Strict coordinatewise order `a ≺ b ≺ c` of the three intervals. -/
def strictDir (rank : Fin 6 → ℕ) (a b c : Fin 3) : Prop :=
  lowerKey rank a < lowerKey rank b ∧ lowerKey rank b < lowerKey rank c ∧
    upperKey rank a < upperKey rank b ∧ upperKey rank b < upperKey rank c

instance (rank : Fin 6 → ℕ) (a b c : Fin 3) : Decidable (strictDir rank a b c) := by
  unfold strictDir; infer_instance

/-- The certificate's coordinate direction of each cell `(negative pair, sign)`. -/
def cellDir (neg : Fin 3) (s : ℤ) : Fin 3 × Fin 3 × Fin 3 :=
  if s = 1 then (![(2, 0, 1), (0, 1, 2), (1, 2, 0)] : Fin 3 → Fin 3 × Fin 3 × Fin 3) neg
  else (![(1, 0, 2), (2, 1, 0), (0, 2, 1)] : Fin 3 → Fin 3 × Fin 3 × Fin 3) neg

/-- The rank function of a listed permutation of `0..5`. -/
def rankOfList (l : List ℕ) : Fin 6 → ℕ := fun k => l.getD k 0

/-- All insertions of `a` into `l` (structural recursion, kernel-reducible). -/
def insertions (a : ℕ) : List ℕ → List (List ℕ)
  | [] => [[a]]
  | b :: t => (a :: b :: t) :: (insertions a t).map (fun l => b :: l)

/-- All permutations of a list, by successive insertion. -/
def perms : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: t => (perms t).flatMap (insertions a)

/-- The 720 strict rank assignments. -/
def strictLists : List (List ℕ) := perms [0, 1, 2, 3, 4, 5]

theorem strictLists_length : strictLists.length = 720 := by
  set_option maxRecDepth 100000 in decide

/-- The finite Gale-order theorem, strict part: a nonzero common orientation
forces the certificate's coordinatewise strict order. -/
theorem strict_cells :
    ∀ l ∈ strictLists, ∀ neg : Fin 3,
      commonSign (rankOfList l) neg ≠ 0 →
        let d := cellDir neg (commonSign (rankOfList l) neg)
        strictDir (rankOfList l) d.1 d.2.1 d.2.2 := by
  set_option maxRecDepth 100000 in decide

/-- The cell `neg = 2`, sign `+1` (the paper's pair-3 cell, not the sorted
physical cell): `L_1 < L_2 < L_0` and `U_1 < U_2 < U_0`. -/
theorem strict_cell_neg2_pos :
    ∀ l ∈ strictLists, commonSign (rankOfList l) 2 = 1 → strictDir (rankOfList l) 1 2 0 := by
  set_option maxRecDepth 100000 in decide

end Packing.Octahedron
