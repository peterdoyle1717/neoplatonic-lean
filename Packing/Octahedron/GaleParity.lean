import Packing.Octahedron.Combinatorics
import Mathlib

/-!
# Complementary-minor parities and the two-zero parity lemma (finite core)

The checker `gale-selection-checker/checker.py` assigns to each link corner
the permutation `(v, prev, corner, next, opposite v, omitted)` of the six
labels, whose sign is the complementary-minor parity; the global Gale duality
factor `c = -1` is absorbed, so `ε = -sign`.  The certificate's parity classes
are

`ε(0,1) = -1, ε(0,2) = +1, ε(1,0) = +1, ε(1,2) = -1, ε(2,0) = -1, ε(2,1) = +1`

indexed by `(pair of link vertex, pair of omitted corner)`.  Both facts are
finite computations discharged by `decide`.

The finite core of the two-zero parity lemma (lemma-spec C3a2): for a
nonzero pair `u` and the first kernel vector with values `+1` on the smaller
tied pair, `-1` on the larger tied pair and `0` on pair `u`, the product
`ε(v, omitted) · f(omitted)` takes one value over the four corners of each
link at a vertex of pair `u`.  Hence the four complementary minors
`-ε f_m c` at such a link share the sign of `c`.
-/

namespace Packing.Octahedron

open OctVertex

/-- Number of inversions of a list of labels. -/
def inversions : List (Fin 6) → ℕ
  | [] => 0
  | a :: t => (t.filter (fun b => b < a)).length + inversions t

/-- Sign of a permutation given as a list. -/
def permSign (l : List (Fin 6)) : ℤ := if inversions l % 2 = 0 then 1 else -1

/-- The checker's corner permutation `(v, prev, corner, next, opposite v, omitted)`. -/
def cornerPerm (k : Fin 6) (j : Fin 4) : List (Fin 6) :=
  [k, octLinkFin k (j - 1), octLinkFin k j, octLinkFin k (j + 1),
    octFinEquiv (opposite (octFinEquiv.symm k)), octLinkFin k (j + 2)]

/-- The parity with the global factor `c = -1` absorbed. -/
def parityEps (k : Fin 6) (j : Fin 4) : ℤ := - permSign (cornerPerm k j)

/-- The certificate's parity table, indexed by `(link pair, omitted pair)`. -/
def epsTable : Fin 3 → Fin 3 → ℤ :=
  ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]]

/-- The pair of a label. -/
def pairFin (k : Fin 6) : Fin 3 := (octFinEquiv.symm k).1

/-- The 24 parity rows agree with the certificate table. -/
theorem parityEps_eq_table (k : Fin 6) (j : Fin 4) :
    parityEps k j = epsTable (pairFin k) (pairFin (octLinkFin k (j + 2))) := by
  revert k j
  decide

/-- The first kernel vector of the two-zero basis: `+1` on the smaller tied
pair, `-1` on the larger tied pair, `0` on the nonzero pair `u`. -/
def tiedSign (u : Fin 3) : Fin 3 → ℤ :=
  ![![0, 1, -1], ![1, 0, -1], ![1, -1, 0]] u

/-- The finite core of C3a2: at a link vertex of the nonzero pair `u`, the
product `ε · f(omitted)` is the same for all four corners. -/
theorem parity_times_sign_const (u : Fin 3) (k : Fin 6) (hk : pairFin k = u) (j j' : Fin 4) :
    parityEps k j * tiedSign u (pairFin (octLinkFin k (j + 2))) =
      parityEps k j' * tiedSign u (pairFin (octLinkFin k (j' + 2))) := by
  revert u k j j'
  decide

/-- The value of that constant: `-1` when `u ∈ {0, 2}` and `+1` when `u = 1`,
for every vertex of pair `u` and every corner.  Since each complementary
minor is `-ε f_m c`, all four minors at such a link then carry the sign of
`c` when `u ∈ {0,2}` and of `-c` when `u = 1`, uniformly in the corner. -/
theorem parity_times_sign_value (u : Fin 3) (k : Fin 6) (hk : pairFin k = u) (j : Fin 4) :
    parityEps k j * tiedSign u (pairFin (octLinkFin k (j + 2))) =
      (if u = 1 then 1 else -1) := by
  revert u k j
  decide

end Packing.Octahedron
