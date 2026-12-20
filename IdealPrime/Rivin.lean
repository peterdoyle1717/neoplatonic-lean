import FixedSep.Statement

/-!
# Rivin's existence theorem for the equilateral metric of a prime 6-net (hypothesis)

Peter's top-level thread, 2026-11-04 (`neoconvex/top-level/lean-prover/BRIEF.md`): the two proofs
that every prime 6-net has a strictly convex ideal realization rest on Rivin's theorem (1994): a
complete finite-area hyperbolic metric on a punctured sphere is the boundary of a convex ideal
polyhedron, possibly a doubled polygon. It enters as the explicit hypothesis `RivinExistence`,
never an axiom, restricted to the equilateral metrics of prime 6-nets.

**The net's metric.** The equilateral metric of `N` glues one ideal triangle per face with zero
shears. Its universal cover develops onto the Farey tessellation, and a Farey labelling `lab` names
the vertex of `N` at each Farey point. Farey points are primitive vectors of `ℤ²` read up to sign;
the triples `(A, B, -A-B)` with `det2 A B = 1` are the counterclockwise Farey triangles, and each
carries a face of `N` read counterclockwise. With the Ford horocycles, the canonical ones (lambda
length 1 on every net edge), the lambda length between Farey points `X`, `Y` is `|det2 X Y|`, and
the corner at `X` of the triangle `(X, Y, Z)` has horocyclic length
`det2 Y Z / (det2 X Y * det2 Z X)`. Deck transformations are the label-preserving elements of
`SL(2, ℤ)`.

**The polyhedron.** `vec v` is a future null vector: the ideal point of `v` with a horosphere. `T`
triangulates the faces of `P` by diagonals and is a closed oriented sphere on the vertices of `N`.
Each face of `T` is lifted to a counterclockwise triangle of Farey points with its labels; the
lifts of two faces sharing an edge agree along it up to a deck transformation; `-mink` is the
squared lambda length on every edge of `T`; the corners at each vertex add up to its degree in
`N`, its horocycle's length. Then `T`'s faces form an ideal triangulation of `N`'s surface, and
`P`'s boundary, cut along `T`, is the same decorated surface.

Conventions: a face `(a, b, c)` is read counterclockwise from outside, so that the other vertices
satisfy `0 ≤ det4 (vec a) (vec b) (vec c) (vec x)` (`FixedSep.StrictlyConvex`); the Minkowski form
is `FixedSep.mink`, signature `(+,+,+,−)`, time coordinate `3`. A doubled polygon has every vertex
on one plane, normal `n`; a face of `T` lies on one of its two sides, and where the two sides meet
along an edge, that edge is a side of the polygon.
-/

namespace IdealPrime

open FixedSep Matrix

/-- Integer vectors in the plane; the Farey points are the primitive ones, read up to sign. -/
abbrev Z2 := Fin 2 → ℤ

/-- The determinant of the `2 × 2` matrix with rows `X`, `Y`. -/
def det2 (X Y : Z2) : ℤ := X 0 * Y 1 - X 1 * Y 0

/-- `X` is primitive: a Farey point. -/
def Primitive (X : Z2) : Prop := Int.gcd (X 0) (X 1) = 1

/-- Equality up to sign: the same Farey point. -/
def PEq (X Y : Z2) : Prop := X = Y ∨ X = -Y

/-- Cyclic rotation of a triple: `(a, b, c) ↦ (b, c, a)`. -/
def rot3 {α : Type*} (t : α × α × α) : α × α × α := (t.2.1, t.2.2, t.1)

/-- `(a, b, c)` is a face of `N` read from one of its corners. -/
def IsFaceRot (N : Net) (a b c : Fin N.V) : Prop :=
  (a, b, c) ∈ N.faces ∨ (b, c, a) ∈ N.faces ∨ (c, a, b) ∈ N.faces

/-- A Farey labelling of `N`: the developing map of the universal cover of `N`'s equilateral
surface onto the Farey tessellation. Every counterclockwise Farey triangle `(A, B, -A-B)`,
`det2 A B = 1`, carries a face of `N` read counterclockwise, and labels are read up to sign. -/
structure FareyLabelling (N : Net) (lab : Z2 → Fin N.V) : Prop where
  neg : ∀ X, lab (-X) = lab X
  tri : ∀ A B : Z2, det2 A B = 1 → IsFaceRot N (lab A) (lab B) (lab (-A - B))

/-- A deck transformation: an element of `SL(2, ℤ)` that preserves the labels. -/
def IsDeck {N : Net} (lab : Z2 → Fin N.V) (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  g.det = 1 ∧ ∀ X, Primitive X → lab (g *ᵥ X) = lab X

/-- `L` lifts the triangle `t`: three Farey points with the labels of `t`, counterclockwise, with
all three determinants positive. -/
def IsLift {N : Net} (lab : Z2 → Fin N.V) (t : Fin N.V × Fin N.V × Fin N.V) (L : Z2 × Z2 × Z2) :
    Prop :=
  Primitive L.1 ∧ Primitive L.2.1 ∧ Primitive L.2.2 ∧
  lab L.1 = t.1 ∧ lab L.2.1 = t.2.1 ∧ lab L.2.2 = t.2.2 ∧
  0 < det2 L.1 L.2.1 ∧ 0 < det2 L.2.1 L.2.2 ∧ 0 < det2 L.2.2 L.1

/-- The horocyclic length of the corner at `X` of the lifted triangle `(X, Y, Z)`. -/
def cornerLen (X Y Z : Z2) : ℚ := (det2 Y Z : ℚ) / ((det2 X Y : ℚ) * (det2 Z X : ℚ))

/-- The total length of the corners of `T`'s faces at `v`: the length of `v`'s horocycle. -/
def cuspLen {V : ℕ} (T : List (Fin V × Fin V × Fin V))
    (lift : Fin V × Fin V × Fin V → Z2 × Z2 × Z2) (v : Fin V) : ℚ :=
  (T.map fun t => ((List.range 3).map fun i =>
    if (rot3^[i] t).1 = v then
      cornerLen (rot3^[i] (lift t)).1 (rot3^[i] (lift t)).2.1 (rot3^[i] (lift t)).2.2
    else 0).sum).sum

/-- A convex polyhedron: every face of `T` supports, and the points are not coplanar. -/
def PolyhedronFaces {V : ℕ} (T : List (Fin V × Fin V × Fin V)) (vec : Fin V → Fin 4 → ℝ) :
    Prop :=
  (∀ t ∈ T, ∀ x, x ≠ t.1 → x ≠ t.2.1 → x ≠ t.2.2 →
    0 ≤ det4 (vec t.1) (vec t.2.1) (vec t.2.2) (vec x)) ∧
  ∃ t ∈ T, ∃ x, 0 < det4 (vec t.1) (vec t.2.1) (vec t.2.2) (vec x)

/-- A doubled polygon: every point lies on the plane normal to `n`, and where faces `(a, b, c)`
and `(b, a, d)` of `T` have `c`, `d` on the same side of `ab` (so lie on the two sides of the
polygon), every point lies on that side of `ab`: `ab` is a side of the polygon. -/
def DoubledPolygonFaces {V : ℕ} (T : List (Fin V × Fin V × Fin V)) (vec : Fin V → Fin 4 → ℝ) :
    Prop :=
  ∃ n : Fin 4 → ℝ, n ≠ 0 ∧ (∀ v, mink n (vec v) = 0) ∧
    ∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ i j : ℕ,
      (rot3^[j] t₂).1 = (rot3^[i] t₁).2.1 → (rot3^[j] t₂).2.1 = (rot3^[i] t₁).1 →
      0 < det4 (vec (rot3^[i] t₁).1) (vec (rot3^[i] t₁).2.1) (vec (rot3^[i] t₁).2.2) n *
          det4 (vec (rot3^[i] t₁).1) (vec (rot3^[i] t₁).2.1) (vec (rot3^[j] t₂).2.2) n →
      ∀ x, 0 ≤ det4 (vec (rot3^[i] t₁).1) (vec (rot3^[i] t₁).2.1) (vec (rot3^[i] t₁).2.2) n *
          det4 (vec (rot3^[i] t₁).1) (vec (rot3^[i] t₁).2.1) (vec x) n

/-- The data Rivin's theorem gives for `N`: a convex ideal polyhedron or doubled polygon `P` with
decorated vertices `vec`, a triangulation `T` of its faces, and the lifts of `T`'s faces to `N`'s
universal cover that identify `P`'s decorated boundary with `N`'s equilateral surface. -/
structure RivinWitness (N : Net) where
  lab : Z2 → Fin N.V
  farey : FareyLabelling N lab
  vec : Fin N.V → Fin 4 → ℝ
  null : ∀ v, mink (vec v) (vec v) = 0
  future : ∀ v, 0 < vec v 3
  distinct : ∀ a b, a ≠ b → mink (vec a) (vec b) ≠ 0
  T : List (Fin N.V × Fin N.V × Fin N.V)
  closed : (Net.mk N.V T).ClosedOriented
  sphere : (Net.mk N.V T).SphereLike
  lift : Fin N.V × Fin N.V × Fin N.V → Z2 × Z2 × Z2
  isLift : ∀ t ∈ T, IsLift lab t (lift t)
  lambda : ∀ t ∈ T, ∀ i : ℕ,
    -mink (vec (rot3^[i] t).1) (vec (rot3^[i] t).2.1) =
      ((det2 (rot3^[i] (lift t)).1 (rot3^[i] (lift t)).2.1 : ℤ) : ℝ) ^ 2
  glue : ∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ i j : ℕ,
    (rot3^[j] t₂).1 = (rot3^[i] t₁).2.1 → (rot3^[j] t₂).2.1 = (rot3^[i] t₁).1 →
    ∃ g, IsDeck lab g ∧ PEq (g *ᵥ (rot3^[j] (lift t₂)).1) (rot3^[i] (lift t₁)).2.1 ∧
      PEq (g *ᵥ (rot3^[j] (lift t₂)).2.1) (rot3^[i] (lift t₁)).1
  cusp : ∀ v, cuspLen T lift v = N.deg v
  shape : PolyhedronFaces T vec ∨ DoubledPolygonFaces T vec

/-- Rivin's theorem holds for the equilateral metric of `N`. -/
def RivinData (N : Net) : Prop := Nonempty (RivinWitness N)

/-- **Rivin's existence theorem** (Rivin 1994), for the equilateral metrics of prime 6-nets: the
one input of both proofs that is not proved here. An explicit hypothesis, never an axiom. -/
def RivinExistence : Prop := ∀ N : Net, N.IsPrimeSixNet → RivinData N

/-- The ideal prime theorem, the conclusion of both proofs. -/
def IdealPrimeTarget : Prop := ∀ N : Net, N.IsPrimeSixNet → ∃ R : IdealRealization N, StrictlyConvex R

end IdealPrime
