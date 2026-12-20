import FixedSep.Statement
import Lob.CP

/-!
# The finite-radius conjecture: statement

The conjecture for prime 6-nets (the writeup, version 10, page 1):

> Fix radii `r` on a prime 6-net. For every `t > 0` at which every defect of the hyperbolic SP
> metric of radii `t r` is positive, that metric has exactly one neoconvex realization.

It is stated at each metric with every defect positive (the metrics of radii `t r` are among
them): `conjecture_existence`, `conjecture_uniqueness`, and their conjunction `conjecture_sp`
(`sp_of_parts`, proved). `Checkpoint.lean` separately states a local near-ideal
branch with its decorated limit, global continuation, and the Euclidean endpoint.
Identifying an arbitrary continued path's ideal endpoint remains open; that global
endpoint is not stated as a separate target here. Nothing is assumed: every
unproved statement is a `def … : Prop`.

Conventions (G1 spec `notes/g1-specs/2026-11-26-finite-radius-statement.md`):
* Nets are `Net` (`Lob/Net.lean`). A face `(a, b, c)` is read counterclockwise from outside. This
  is a convention of the data; it is never checked or corrected.
* `H³` is the hyperboloid `mink x x = -1`, `0 < x 3` (`Lob/CP.lean`), with distance
  `cosh d = - mink x y`. A realization of the hyperbolic SP metric of radii `r` is
  `FiniteCP.EdgeTangent` with those radii: adjacent vertices at distance `r a + r b`.
* The inner side of the face `(a, b, c)` of a placement `X` is where
  `FixedSep.det4 (X a) (X b) (X c) · > 0`, as in `FixedSep.StrictlyConvex`.
-/

namespace FiniteRadius

/-! ## The hyperbolic SP metric -/

/-- The angle at `v` of the face `(v, a, b)` of the hyperbolic SP metric, the hyperbolic triangle
with sides `rv + ra`, `rv + rb`, `ra + rb`, by the half-angle formula
`sin² (α / 2) = sinh ra sinh rb / (sinh (rv + ra) sinh (rv + rb))`
(as `Packing.Octahedron.faceAngle`). -/
noncomputable def spAngle (rv ra rb : ℝ) : ℝ :=
  2 * Real.arcsin (Real.sqrt (Real.sinh ra * Real.sinh rb /
    (Real.sinh (rv + ra) * Real.sinh (rv + rb))))

/-- The defect at `v`: `2π` minus the angles at `v` of the faces at `v`. -/
noncomputable def defect (N : Net) (r : Fin N.V → ℝ) (v : Fin N.V) : ℝ :=
  2 * Real.pi - ((N.linkArcs v).map fun e => spAngle (r v) (r e.1) (r e.2)).sum

/-- VGP: every defect positive. -/
def VGP (N : Net) (r : Fin N.V → ℝ) : Prop := ∀ v, 0 < defect N r v

/-- A convex metric: every defect `≥ 0`. -/
def ConvexMetric (N : Net) (r : Fin N.V → ℝ) : Prop := ∀ v, 0 ≤ defect N r v

/-! ## Realizations -/

/-- A realization in `H³` of the hyperbolic SP metric of radii `r`: a point of the hyperboloid at
each vertex, positive radii, adjacent vertices at distance `r a + r b`. -/
def IsRealization (N : Net) (r : Fin N.V → ℝ) (X : Fin N.V → Fin 4 → ℝ) : Prop :=
  FiniteCP.EdgeTangent (N := N) ⟨X, r⟩

/-- `Y` is the image of `X` under an orientation-preserving isometry of `H³`. -/
def Congruent (N : Net) (X Y : Fin N.V → Fin 4 → ℝ) : Prop :=
  ∃ A, FixedSep.IsProperLorentz A ∧ ∀ v, Y v = Matrix.mulVec A (X v)

/-! ## Embedding -/

/-- The Klein-model point of `x`, `(x 0, x 1, x 2) / x 3`. Geodesic triangles of `H³` go to
Euclidean triangles. -/
noncomputable def klein (x : Fin 4 → ℝ) : Fin 3 → ℝ := fun i => x (Fin.castSucc i) / x 3

/-- The vertices of a face. -/
def faceVerts {N : Net} (f : Fin N.V × Fin N.V × Fin N.V) : Finset (Fin N.V) :=
  {f.1, f.2.1, f.2.2}

/-- The convex hull of the Klein points of a set of vertices. -/
noncomputable def hull {N : Net} (X : Fin N.V → Fin 4 → ℝ) (s : Finset (Fin N.V)) :
    Set (Fin 3 → ℝ) :=
  convexHull ℝ ((fun v => klein (X v)) '' (s : Set (Fin N.V)))

/-- Embedded: the map from the sphere onto the union of the faces, affine on each face in the
Klein model, is one to one. Equivalently, each face is a nondegenerate triangle, and two faces
meet only in the convex hull of their common vertices. -/
def Embedded (N : Net) (X : Fin N.V → Fin 4 → ℝ) : Prop :=
  (∀ f ∈ N.faces, AffineIndependent ℝ ![klein (X f.1), klein (X f.2.1), klein (X f.2.2)]) ∧
  ∀ f ∈ N.faces, ∀ g ∈ N.faces,
    hull X (faceVerts f) ∩ hull X (faceVerts g) ⊆ hull X (faceVerts f ∩ faceVerts g)

/-! ## Bends -/

/-- The normal of the plane through `x, y, z`, with `mink (faceNormal x y z) w = det4 x y z w`
(`mink_faceNormal`), so it points to the inner side of the face `(x, y, z)`. -/
noncomputable def faceNormal (x y z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun j => (if j = 3 then -1 else 1) * FixedSep.det4 x y z (Pi.single j 1)

/-- The bend of the edge `va`, `π` minus its interior dihedral angle. Its faces are `(v, a, b)`
and `(a, v, d)`, with `b = linkNext v a` and `d = linkNext a v`. The bend is the angle between
their inner normals, positive when `d` is on the inner side of `(v, a, b)` (a convex edge) and
negative when it is on the outer side (a reflex edge). It is symmetric in `v` and `a`. -/
noncomputable def bend (N : Net) (X : Fin N.V → Fin 4 → ℝ) (v a : Fin N.V) : ℝ :=
  let b := N.linkNext v a
  let d := N.linkNext a v
  let nf := faceNormal (X v) (X a) (X b)
  let ng := faceNormal (X a) (X v) (X d)
  let θ := Real.arccos (mink nf ng / Real.sqrt (mink nf nf * mink ng ng))
  if 0 ≤ FixedSep.det4 (X v) (X a) (X b) (X d) then θ else -θ

/-- The bend sum at `v`: the sum of the bends of the edges at `v`. -/
noncomputable def bendSum (N : Net) (X : Fin N.V → Fin 4 → ℝ) (v : Fin N.V) : ℝ :=
  ((N.linkArcs v).map fun e => bend N X v e.1).sum

/-- Undented: every bend sum `≥ 0`. -/
def Undented (N : Net) (X : Fin N.V → Fin 4 → ℝ) : Prop := ∀ v, 0 ≤ bendSum N X v

/-! ## Pancakes and neoconvexity -/

/-- Every vertex on one plane of `H³`. -/
def Planar (N : Net) (X : Fin N.V → Fin 4 → ℝ) : Prop :=
  ∃ n : Fin 4 → ℝ, n ≠ 0 ∧ ∀ v, mink n (X v) = 0

/-- Every point of the union of the faces that is on no edge lies on exactly two faces. -/
def DoublyCovered (N : Net) (X : Fin N.V → Fin 4 → ℝ) : Prop :=
  ∀ p, (∃ f ∈ N.faces, p ∈ hull X (faceVerts f)) →
    (∀ e ∈ N.edges, p ∉ hull X ({e.1, e.2} : Finset (Fin N.V))) →
    {f | f ∈ N.faces ∧ p ∈ hull X (faceVerts f)}.ncard = 2

/-- A limit of embedded realizations of hyperbolic SP metrics. -/
def LimitOfEmbedded (N : Net) (X : Fin N.V → Fin 4 → ℝ) : Prop :=
  ∃ (Xs : ℕ → Fin N.V → Fin 4 → ℝ) (rs : ℕ → Fin N.V → ℝ),
    (∀ k, IsRealization N (rs k) (Xs k) ∧ Embedded N (Xs k)) ∧
    Filter.Tendsto Xs Filter.atTop (nhds X)

/-- A pancake: a doubly covered polygon in a plane of `H³` that is a limit of embedded
realizations. -/
def Pancake (N : Net) (X : Fin N.V → Fin 4 → ℝ) : Prop :=
  Planar N X ∧ DoublyCovered N X ∧ LimitOfEmbedded N X

/-- A neoconvex realization of the hyperbolic SP metric of radii `r`: a realization of a convex
metric that is embedded with every vertex undented, or a pancake. -/
def Neoconvex (N : Net) (r : Fin N.V → ℝ) (X : Fin N.V → Fin 4 → ℝ) : Prop :=
  IsRealization N r X ∧ ConvexMetric N r ∧ ((Embedded N X ∧ Undented N X) ∨ Pancake N X)

/-! ## The targets -/

/-- The conjecture on one net: every hyperbolic SP metric on it with every defect positive has a
neoconvex realization, and every neoconvex realization of it is congruent to that one. -/
def conjecture_for (N : Net) : Prop :=
  ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) → VGP N r →
    ∃ X, Neoconvex N r X ∧ ∀ Y, Neoconvex N r Y → Congruent N X Y

/-- Existence (target): on a prime 6-net, every hyperbolic SP metric with every defect positive
has a neoconvex realization. -/
def conjecture_existence : Prop :=
  ∀ N : Net, N.IsPrimeSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) → VGP N r →
    ∃ X, Neoconvex N r X

/-- Uniqueness (target): on a prime 6-net, two neoconvex realizations of a hyperbolic SP metric
with every defect positive are congruent. -/
def conjecture_uniqueness : Prop :=
  ∀ N : Net, N.IsPrimeSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) → VGP N r →
    ∀ X Y, Neoconvex N r X → Neoconvex N r Y → Congruent N X Y

/-- **The conjecture** (target): existence and uniqueness on every prime 6-net. -/
def conjecture_sp : Prop := ∀ N : Net, N.IsPrimeSixNet → conjecture_for N

theorem sp_of_parts (hE : conjecture_existence) (hU : conjecture_uniqueness) :
    conjecture_sp := by
  intro N hN r hr hv
  obtain ⟨X, hX⟩ := hE N hN r hr hv
  exact ⟨X, hX, fun Y hY => hU N hN r hr hv X Y hX hY⟩

/-! ## Near the ideal end, and convex realizations -/

/-- Strictly convex: every other vertex strictly on the inner side of every face. -/
def StrictlyConvex (N : Net) (X : Fin N.V → Fin 4 → ℝ) : Prop :=
  ∀ f ∈ N.faces, ∀ x, FixedSep.OffFace f x →
    0 < FixedSep.det4 (X f.1) (X f.2.1) (X f.2.2) (X x)

/-- Convex: distinct vertices, every other vertex weakly on the inner side of every face, and not
all on one plane. -/
def ConvexPlacement (N : Net) (X : Fin N.V → Fin 4 → ℝ) : Prop :=
  Function.Injective X ∧
  (∀ f ∈ N.faces, ∀ x, FixedSep.OffFace f x →
    0 ≤ FixedSep.det4 (X f.1) (X f.2.1) (X f.2.2) (X x)) ∧
  ∃ f ∈ N.faces, ∃ x, FixedSep.OffFace f x ∧
    0 < FixedSep.det4 (X f.1) (X f.2.1) (X f.2.2) (X x)

/-- Near the ideal end (target): for every `r` and all large `t`, the hyperbolic SP metric of radii
`t r` has a strictly convex realization. -/
def conjecture_nearIdeal : Prop :=
  ∀ N : Net, N.IsPrimeSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) →
    ∃ T, ∀ t, T < t → ∃ X, IsRealization N (fun v => t * r v) X ∧ StrictlyConvex N X

/-- Uniqueness among convex realizations (target; Alexandrov's theorem): two convex realizations
of the same metric are congruent. -/
def conjecture_convexUniqueness : Prop :=
  ∀ N : Net, N.IsPrimeSixNet → ∀ r : Fin N.V → ℝ, ∀ X Y,
    IsRealization N r X → IsRealization N r Y → ConvexPlacement N X → ConvexPlacement N Y →
      Congruent N X Y

/-! ## The octahedron and two bipyramids -/

/-- The bipyramid over an `n`-gon: equator `0, …, n - 1`, poles `n` and `n + 1`, faces
`(i, i + 1, n)` and `(i + 1, i, n + 1)`, counterclockwise from outside when `n` is above the
equator. `bipyramid 4` is the octahedron. -/
def bipyramid (n : Nat) : Net :=
  mkNet (n + 2) (Nat.succ_pos _) ((List.range n).flatMap fun i =>
    [(i, (i + 1) % n, n), ((i + 1) % n, i, n + 1)])

/-- The octahedron and the pentagonal and hexagonal bipyramids (target). -/
def conjecture_smallNets : Prop :=
  conjecture_for (bipyramid 4) ∧ conjecture_for (bipyramid 5) ∧ conjecture_for (bipyramid 6)

/-! ## Checks -/

theorem mink_faceNormal (x y z w : Fin 4 → ℝ) :
    mink (faceNormal x y z) w = FixedSep.det4 x y z w := by
  simp (config := {decide := true}) [mink, faceNormal, FixedSep.det4, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Pi.single_apply, Fin.succAbove]
  ring

example : (bipyramid 4).IsPrimeSixNet := by
  unfold Net.IsPrimeSixNet Net.ClosedOriented Net.SphereLike Net.IsPrime; decide

example : (bipyramid 5).IsPrimeSixNet := by
  unfold Net.IsPrimeSixNet Net.ClosedOriented Net.SphereLike Net.IsPrime; decide

example : (bipyramid 6).IsPrimeSixNet := by
  unfold Net.IsPrimeSixNet Net.ClosedOriented Net.SphereLike Net.IsPrime; decide

end FiniteRadius
