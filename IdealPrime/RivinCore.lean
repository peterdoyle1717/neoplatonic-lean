import IdealPrime.Rivin

/-!
# Rivin's existence theorem: realizable coordinates (the second goal's core)

The second goal of the brief (`neoconvex/top-level/lean-prover/BRIEF.md`, "Second goal: no
hypothesis") is `RivinExistence` with no hypothesis. The route is Springborn's (arXiv 1707.06848),
existence only, specialized to the net's surface, where every ideal arc joins two Farey points
(G1 spec `notes/g1-specs/2026-11-06-idealprime-rivin-core.md`). It splits in two.

**Realizable coordinates** (Springborn, Definition 6.1, case (r2b)). Choose a vertex `vinf` and
shrink each Ford horocycle at `v` by `u v`: the lambda length of a lifted edge `(X, Y)` becomes
`|det2 X Y| * exp ((u a + u b) / 2)` (`elen`). Realizable coordinates are a triangulation `T` of the
net's surface by ideal triangles with Farey vertices, as in `RivinWitness`, and a decoration `u`
such that every edge at `vinf` has length `1`, the faces off `vinf` are Euclidean triangles with these side lengths whose
angles add up to `2π` at a vertex not adjacent to `vinf` and to at most `π` at one adjacent to it,
and the two angles opposite an edge between two faces off `vinf` add up to at most `π` (Delaunay).
Placing `vinf` at `∞` in the upper half-space, the faces off `vinf` develop to a Delaunay
triangulation of a convex polygon; the ideal points at its vertices and `∞` span the polyhedron,
with horospheres of diameter `1` at the vertices touching the plane at height `1`.

* `RealizableExistence`, the variational core: Springborn's Proposition 9.2 (existence) with
  Theorem 7.18(i), a constrained minimum of his function `Ē` gives realizable coordinates. As
  printed, his bounds constraint (61) has the wrong sign; the correct one is `u v ≥ -δ(v, vinf)`
  (G1 audit 2026-11-06, with a counterexample to the printed version).
* `RealizableAssembly`: Springborn's Proposition 6.3(i), sketched there; realizable coordinates
  give `RivinData`.
-/

namespace IdealPrime

open FixedSep Matrix

variable {V : ℕ}

/-- The length of edge `i` of the lifted face `t` (from `(rot3^[i] t).1` to `(rot3^[i] t).2.1`)
for the decoration `u`: the lambda length `|det2 X Y| * exp ((u a + u b) / 2)`. -/
noncomputable def elen (u : Fin V → ℝ) (lift : Fin V × Fin V × Fin V → Z2 × Z2 × Z2)
    (t : Fin V × Fin V × Fin V) (i : ℕ) : ℝ :=
  |((det2 (rot3^[i] (lift t)).1 (rot3^[i] (lift t)).2.1 : ℤ) : ℝ)| *
    Real.exp ((u (rot3^[i] t).1 + u (rot3^[i] t).2.1) / 2)

/-- The angle at corner `i` of `t` (at `(rot3^[i] t).1`, between edges `i` and `i + 2`, opposite
edge `i + 1`) of the Euclidean triangle with side lengths `elen`. -/
noncomputable def cornerAng (u : Fin V → ℝ) (lift : Fin V × Fin V × Fin V → Z2 × Z2 × Z2)
    (t : Fin V × Fin V × Fin V) (i : ℕ) : ℝ :=
  Real.arccos ((elen u lift t i ^ 2 + elen u lift t (i + 2) ^ 2 - elen u lift t (i + 1) ^ 2) /
    (2 * elen u lift t i * elen u lift t (i + 2)))

/-- The face `t` does not contain `vinf`. -/
def OffInf (vinf : Fin V) (t : Fin V × Fin V × Fin V) : Prop :=
  t.1 ≠ vinf ∧ t.2.1 ≠ vinf ∧ t.2.2 ≠ vinf

instance (vinf : Fin V) (t : Fin V × Fin V × Fin V) : Decidable (OffInf vinf t) := by
  unfold OffInf; infer_instance

/-- `v` is joined to `vinf` by an edge of `T`. -/
def AdjInf (T : List (Fin V × Fin V × Fin V)) (vinf v : Fin V) : Prop :=
  ∃ t ∈ T, ∃ i : ℕ, (rot3^[i] t).1 = v ∧ (rot3^[i] t).2.1 = vinf

/-- The total angle at `v` of the faces of `T` off `vinf`. -/
noncomputable def angSum (T : List (Fin V × Fin V × Fin V)) (u : Fin V → ℝ)
    (lift : Fin V × Fin V × Fin V → Z2 × Z2 × Z2) (vinf v : Fin V) : ℝ :=
  (T.map fun t => if OffInf vinf t then ((List.range 3).map fun i =>
    if (rot3^[i] t).1 = v then cornerAng u lift t i else 0).sum else 0).sum

/-- Realizable coordinates for the equilateral surface of `N` with distinguished vertex `vinf`
(Springborn, Definition 6.1, case (r2b)): the combinatorial fields of `RivinWitness`, a decoration
`u`, length `1` on the edges at `vinf`, Euclidean triangles off `vinf` with angle sums `2π` inside
and at most `π` on the boundary, and the Delaunay condition on edges between faces off `vinf`. -/
structure Realizable (N : Net) where
  lab : Z2 → Fin N.V
  farey : FareyLabelling N lab
  T : List (Fin N.V × Fin N.V × Fin N.V)
  closed : (Net.mk N.V T).ClosedOriented
  sphere : (Net.mk N.V T).SphereLike
  lift : Fin N.V × Fin N.V × Fin N.V → Z2 × Z2 × Z2
  isLift : ∀ t ∈ T, IsLift lab t (lift t)
  glue : ∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ i j : ℕ,
    (rot3^[j] t₂).1 = (rot3^[i] t₁).2.1 → (rot3^[j] t₂).2.1 = (rot3^[i] t₁).1 →
    ∃ g, IsDeck lab g ∧ PEq (g *ᵥ (rot3^[j] (lift t₂)).1) (rot3^[i] (lift t₁)).2.1 ∧
      PEq (g *ᵥ (rot3^[j] (lift t₂)).2.1) (rot3^[i] (lift t₁)).1
  cusp : ∀ v, cuspLen T lift v = N.deg v
  vinf : Fin N.V
  u : Fin N.V → ℝ
  unitInf : ∀ t ∈ T, ∀ i : ℕ, ((rot3^[i] t).1 = vinf ∨ (rot3^[i] t).2.1 = vinf) →
    elen u lift t i = 1
  tri : ∀ t ∈ T, OffInf vinf t → ∀ i : ℕ,
    elen u lift t (i + 1) < elen u lift t i + elen u lift t (i + 2)
  flat : ∀ v, v ≠ vinf → ¬ AdjInf T vinf v → angSum T u lift vinf v = 2 * Real.pi
  convex : ∀ v, AdjInf T vinf v → angSum T u lift vinf v ≤ Real.pi
  delaunay : ∀ t₁ ∈ T, ∀ t₂ ∈ T, OffInf vinf t₁ → OffInf vinf t₂ → ∀ i j : ℕ,
    (rot3^[j] t₂).1 = (rot3^[i] t₁).2.1 → (rot3^[j] t₂).2.1 = (rot3^[i] t₁).1 →
    cornerAng u lift t₁ (i + 2) + cornerAng u lift t₂ (j + 2) ≤ Real.pi

/-- **The variational core** (target): every prime 6-net has realizable coordinates (Springborn,
Proposition 9.2, existence, with Theorem 7.18(i)). -/
def RealizableExistence : Prop := ∀ N : Net, N.IsPrimeSixNet → Nonempty (Realizable N)

/-- **The assembly** (target): realizable coordinates give Rivin's data (Springborn,
Proposition 6.3(i)). -/
def RealizableAssembly : Prop := ∀ N : Net, N.IsPrimeSixNet → Realizable N → RivinData N

/-- The two targets give `RivinExistence`. -/
theorem rivinExistence_of_core (hE : RealizableExistence) (hA : RealizableAssembly) :
    RivinExistence := fun N hN => let ⟨R⟩ := hE N hN; hA N hN R

end IdealPrime
