import Lob.Net
import Mathlib

/-!
# Octahedral combinatorics

The six vertices of the octahedron `K_{2,2,2}` are `OctVertex := Fin 3 × Bool`:
the `Fin 3` coordinate is the opposite pair, the `Bool` selects the side
(`false` is `A_i`, `true` is `B_i`).  Two distinct vertices are adjacent
exactly when their pair coordinates differ.

The traditional labels `(A0,B0,A1,B1,A2,B2) = (1,6,2,4,3,5)` are frozen by
`octFinEquiv`, whose zero-based values are `(0,5,1,3,2,4)`.  The supplied
oriented faces are `(123),(134),(145),(152),(256),(263),(364),(465)` and are
never inspected, checked, or flipped downstream: the face winding is input.
The six cyclic links are literal data transported from the same labels.

Every incidence fact in this file is a finite computation discharged by
`decide`; no native evaluation is used anywhere in the packet.
-/

namespace Packing.Octahedron

/-- Octahedral vertices: opposite-pair index and side. -/
abbrev OctVertex := Fin 3 × Bool

namespace OctVertex

/-- The `A` vertex of pair `i`. -/
def A (i : Fin 3) : OctVertex := (i, false)

/-- The `B` vertex of pair `i`. -/
def B (i : Fin 3) : OctVertex := (i, true)

/-- The opposite-pair index of a vertex. -/
def pair (v : OctVertex) : Fin 3 := v.1

/-- The opposite vertex. -/
def opposite (v : OctVertex) : OctVertex := (v.1, !v.2)

/-- Distinct vertices are adjacent exactly when their pairs differ. -/
def Adjacent (v w : OctVertex) : Prop := v.1 ≠ w.1

instance : DecidableRel Adjacent := fun v w => inferInstanceAs (Decidable (v.1 ≠ w.1))

@[simp] theorem pair_A (i : Fin 3) : pair (A i) = i := rfl
@[simp] theorem pair_B (i : Fin 3) : pair (B i) = i := rfl
@[simp] theorem opposite_A (i : Fin 3) : opposite (A i) = B i := rfl
@[simp] theorem opposite_B (i : Fin 3) : opposite (B i) = A i := rfl
@[simp] theorem opposite_opposite (v : OctVertex) : opposite (opposite v) = v := by
  cases v with
  | mk i b => cases b <;> rfl

theorem pair_opposite (v : OctVertex) : pair (opposite v) = pair v := rfl

theorem not_adjacent_opposite (v : OctVertex) : ¬ Adjacent v (opposite v) := by
  intro h
  exact h rfl

theorem adjacent_comm (v w : OctVertex) : Adjacent v w ↔ Adjacent w v := by
  unfold Adjacent
  exact ne_comm

end OctVertex

open OctVertex

/-- The frozen labelling `(A0,B0,A1,B1,A2,B2) ↦ (0,5,1,3,2,4)`. -/
def octFinEquiv : OctVertex ≃ Fin 6 where
  toFun v := bif v.2 then ![(5 : Fin 6), 3, 4] v.1 else ![(0 : Fin 6), 1, 2] v.1
  invFun k := ![((0 : Fin 3), false), (1, false), (2, false), (1, true), (2, true), (0, true)] k
  left_inv := by decide
  right_inv := by decide

@[simp] theorem octFinEquiv_A0 : octFinEquiv (A 0) = 0 := rfl
@[simp] theorem octFinEquiv_A1 : octFinEquiv (A 1) = 1 := rfl
@[simp] theorem octFinEquiv_A2 : octFinEquiv (A 2) = 2 := rfl
@[simp] theorem octFinEquiv_B0 : octFinEquiv (B 0) = 5 := rfl
@[simp] theorem octFinEquiv_B1 : octFinEquiv (B 1) = 3 := rfl
@[simp] theorem octFinEquiv_B2 : octFinEquiv (B 2) = 4 := rfl

/-- The eight supplied oriented faces, zero-based from the traditional
labels `(123),(134),(145),(152),(256),(263),(364),(465)`. -/
def octFaces : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 1), (1, 4, 5), (1, 5, 2), (2, 5, 3), (3, 5, 4)]

/-- The octahedral net with its supplied winding. -/
def octNet : Net := ⟨6, octFaces⟩

theorem octNet_V : octNet.V = 6 := rfl

theorem octNet_closedOriented : octNet.ClosedOriented := by
  unfold Net.ClosedOriented
  decide

theorem octNet_isPrime : octNet.IsPrime := by
  unfold Net.IsPrime
  decide

/-- Adjacency in the literal net agrees with the pair criterion, through the
frozen equivalence. -/
theorem octNet_adjB_iff (v w : OctVertex) :
    octNet.adjB (octFinEquiv v) (octFinEquiv w) = true ↔ Adjacent v w := by
  revert v w
  decide

theorem octNet_adjB_eq (v w : OctVertex) :
    octNet.adjB (octFinEquiv v) (octFinEquiv w) = decide (Adjacent v w) := by
  revert v w
  decide

/-- Every supplied face has one vertex from each opposite pair. -/
theorem octFaces_one_per_pair :
    ∀ f ∈ octFaces,
      (octFinEquiv.symm f.1).1 ≠ (octFinEquiv.symm f.2.1).1 ∧
      (octFinEquiv.symm f.2.1).1 ≠ (octFinEquiv.symm f.2.2).1 ∧
      (octFinEquiv.symm f.1).1 ≠ (octFinEquiv.symm f.2.2).1 := by
  intro f hf
  simp only [octFaces, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The twelve undirected edges of the octahedron, as pairs of vertices. -/
theorem octNet_edges_length : octNet.edges.length = 12 := by decide

theorem octNet_deg (k : Fin 6) : octNet.deg k = 4 := by
  revert k
  decide

/-- The six cyclic links in zero-based traditional labels.  Row `k` lists the
neighbours of vertex `k` in the cyclic order induced by the supplied faces:
`1:(2,3,4,5)`, `6:(2,5,4,3)`, `2:(3,1,5,6)`, `4:(1,3,6,5)`, `3:(1,2,6,4)`,
`5:(1,4,6,2)`. -/
def octLinkFin : Fin 6 → Fin 4 → Fin 6 :=
  ![![1, 2, 3, 4], ![2, 0, 4, 5], ![0, 1, 5, 3], ![0, 2, 5, 4], ![0, 3, 5, 1], ![1, 4, 3, 2]]

/-- The cyclic link of a vertex, transported to `OctVertex`. -/
def octLink (v : OctVertex) (j : Fin 4) : OctVertex :=
  octFinEquiv.symm (octLinkFin (octFinEquiv v) j)

/-- The literal links of the specification:
`A0:(A1,A2,B1,B2)`, `B0:(A1,B2,B1,A2)`, `A1:(A2,A0,B2,B0)`,
`B1:(A0,A2,B0,B2)`, `A2:(A0,A1,B0,B1)`, `B2:(A0,B1,B0,A1)`. -/
theorem octLink_A0 : octLink (A 0) = ![A 1, A 2, B 1, B 2] := by decide
theorem octLink_B0 : octLink (B 0) = ![A 1, B 2, B 1, A 2] := by decide
theorem octLink_A1 : octLink (A 1) = ![A 2, A 0, B 2, B 0] := by decide
theorem octLink_B1 : octLink (B 1) = ![A 0, A 2, B 0, B 2] := by decide
theorem octLink_A2 : octLink (A 2) = ![A 0, A 1, B 0, B 1] := by decide
theorem octLink_B2 : octLink (B 2) = ![A 0, B 1, B 0, A 1] := by decide

/-- A face occurrence up to cyclic rotation. -/
def IsRotationOfFace (f : Fin 6 × Fin 6 × Fin 6) : Prop :=
  f ∈ octFaces ∨ (f.2.1, f.2.2, f.1) ∈ octFaces ∨ (f.2.2, f.1, f.2.1) ∈ octFaces

instance (f : Fin 6 × Fin 6 × Fin 6) : Decidable (IsRotationOfFace f) := by
  unfold IsRotationOfFace
  infer_instance

/-- Consecutive link corners with the link vertex form a supplied face in the
supplied winding.  This is the statement that the links are derived from the
faces rather than chosen. -/
theorem octLinkFin_face (k : Fin 6) (j : Fin 4) :
    IsRotationOfFace (k, octLinkFin k j, octLinkFin k (j + 1)) := by
  revert k j
  decide

/-- Every link corner is adjacent to the link vertex. -/
theorem octLink_adjacent (v : OctVertex) (j : Fin 4) : Adjacent v (octLink v j) := by
  revert v j
  decide

/-- Corners two steps apart in a link are opposite vertices. -/
theorem octLink_opposite (v : OctVertex) (j : Fin 4) :
    octLink v (j + 2) = opposite (octLink v j) := by
  revert v j
  decide

/-- The link corners are pairwise distinct. -/
theorem octLink_injective (v : OctVertex) : Function.Injective (octLink v) := by
  revert v
  decide

/-- The link of `v` lists exactly the four neighbours of `v`. -/
theorem mem_octLink_iff (v w : OctVertex) :
    (∃ j, octLink v j = w) ↔ Adjacent v w := by
  revert v w
  decide

/-- The four faces around `v`, indexed by link corner: the face
`(v, link v j, link v (j+1))` in supplied winding, as an `OctVertex` triple. -/
def octLinkFace (v : OctVertex) (j : Fin 4) : OctVertex × OctVertex × OctVertex :=
  (v, octLink v j, octLink v (j + 1))

end Packing.Octahedron
