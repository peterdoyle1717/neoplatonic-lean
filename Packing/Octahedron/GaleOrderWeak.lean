import Packing.Octahedron.GaleOrder
import Mathlib

/-!
# The finite Gale-order theorem (lemma C3a, weak part)

The 4,683 weak orders of the six endpoints are the surjective rank maps
`Fin 6 → {0, …, k-1}`, `k = 1..6` (the checker's `ordered_partitions_of_six`);
coincident endpoints contribute the minor sign `signInt 0 = 0`.  In every
weak cell with nonzero common sign the certificate's coordinate order holds
with `<` replaced by `≤`.

Formal scope: the total count and the direction implication.  The per-cell
counts of the certificate (311 admitted labeled assignments, 61 canonical
orders per cell) are executable validation in the packet checker, not Lean
theorems.  Also included: the coverage of the strict enumeration, every
element of `strictLists` is a permutation of `[0,…,5]` and the list has no
duplicates.  All proofs are kernel `decide` (`decide +kernel`); no native
evaluation is used.
-/

namespace Packing.Octahedron

/-- All lists of length `n` with entries below `k` (structural). -/
def wordsBelow (k : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (wordsBelow k n).flatMap (fun l => (List.range k).map (fun a => a :: l))

/-- Surjectivity onto `0..k-1`. -/
def usesAll (k : ℕ) (l : List ℕ) : Bool := (List.range k).all (fun a => l.contains a)

/-- The weak orders: surjective rank maps onto `{0..k-1}`, `k = 1..6`. -/
def weakLists : List (List ℕ) :=
  (List.range 6).flatMap (fun k => (wordsBelow (k + 1) 6).filter (usesAll (k + 1)))

theorem weakLists_length : weakLists.length = 4683 := by
  set_option maxRecDepth 100000 in decide +kernel

/-- Weak coordinatewise order `a ⪯ b ⪯ c`. -/
def weakDir (rank : Fin 6 → ℕ) (a b c : Fin 3) : Prop :=
  lowerKey rank a ≤ lowerKey rank b ∧ lowerKey rank b ≤ lowerKey rank c ∧
    upperKey rank a ≤ upperKey rank b ∧ upperKey rank b ≤ upperKey rank c

instance (rank : Fin 6 → ℕ) (a b c : Fin 3) : Decidable (weakDir rank a b c) := by
  unfold weakDir; infer_instance

set_option maxHeartbeats 1000000 in
/-- Weak part of the finite Gale-order theorem: a nonzero common orientation
forces the certificate's coordinate order with `≤`. -/
theorem weak_cells :
    ∀ l ∈ weakLists, ∀ neg : Fin 3,
      commonSign (rankOfList l) neg ≠ 0 →
        let d := cellDir neg (commonSign (rankOfList l) neg)
        weakDir (rankOfList l) d.1 d.2.1 d.2.2 := by
  set_option maxRecDepth 100000 in decide +kernel

/-- Coverage of the strict enumeration: every listed rank order is a
permutation of `[0, …, 5]`. -/
theorem strictLists_perm : ∀ l ∈ strictLists, l.Perm [0, 1, 2, 3, 4, 5] := by
  set_option maxRecDepth 100000 in decide +kernel

/-- The strict enumeration has no duplicates. -/
theorem strictLists_nodup : strictLists.Nodup := by
  set_option maxRecDepth 100000 in decide +kernel

end Packing.Octahedron
