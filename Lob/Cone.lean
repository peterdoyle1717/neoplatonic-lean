import Lob.Net

/-!
# Coning, the constraint system, bends, and the L1 target

Cone a net from `v0`: one tetrahedron per face not containing `v0`.
Angle assignment: `x i j` = angle `j` of the `i`-th coned face (in
`coned` list order). NORMATIVE CONVENTION (G1 fix 4; the one that bit
the numerics when shifted): angle `(f, j)` lies on the surface edge
OPPOSITE `faceVertex f j`, and by the opposite-pair rule of ideal
tetrahedra it equals the tet's angle on the cone edge
`(v0, faceVertex f j)`. All sums route through `contributesB`.
-/

namespace Net

variable (N : Net) (v0 : Fin N.V)

def coned : List (Fin N.V × Fin N.V × Fin N.V) :=
  N.faces.filter fun f => !(f.1 == v0 || f.2.1 == v0 || f.2.2 == v0)

/-- Surface edge opposite corner `j` of coned face `f`. -/
def oppEdge (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) : Fin N.V × Fin N.V :=
  N.edgeOf (N.faceVertex f (j + 1), N.faceVertex f (j + 2))

/-- Cone edge carrying the same tet angle as corner `j` (opposite-pair rule). -/
def coneEdgeForAngle (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    Fin N.V × Fin N.V :=
  N.edgeOf (v0, N.faceVertex f j)

/-- Does angle `(f, j)` contribute to the angle sum at undirected edge `e`?
For edges through `v0`: via the cone-edge pairing; otherwise: via the
opposite surface edge. The two cases are disjoint since coned faces
avoid `v0`. -/
def contributesB (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3)
    (e : Fin N.V × Fin N.V) : Bool :=
  if e.1 = v0 ∨ e.2 = v0 then N.coneEdgeForAngle v0 f j == e
  else N.oppEdge f j == e

/-- Total angle at undirected edge `e` under assignment `x`. -/
noncomputable def angleSum (x : Nat → Fin 3 → ℝ) (e : Fin N.V × Fin N.V) : ℝ :=
  ((List.range (N.coned v0).length).map fun i =>
    ((List.finRange 3).map fun j =>
      if N.contributesB v0 ((N.coned v0).getD i (v0, v0, v0)) j e
      then x i j else 0).sum).sum

/-- The joint program's constraints: per-face angle sums pi, 2*pi of
angle around each interior cone edge (`w` neither `v0` nor adjacent to
it — G1 fix 6), positivity. Surface sums are free. -/
def Feasible (x : Nat → Fin 3 → ℝ) : Prop :=
  (∀ i < (N.coned v0).length, x i 0 + x i 1 + x i 2 = Real.pi) ∧
  (∀ w : Fin N.V, w ≠ v0 → N.adjB v0 w = false →
    N.angleSum v0 x (N.edgeOf (v0, w)) = 2 * Real.pi) ∧
  (∀ i < (N.coned v0).length, ∀ j : Fin 3, 0 < x i j)

/-- Bend read off at an undirected edge. Meaningful on `N.edges`
(surface edges); interior cone edges are not in `N.edges`. -/
noncomputable def bend (x : Nat → Fin 3 → ℝ) (e : Fin N.V × Fin N.V) : ℝ :=
  Real.pi - N.angleSum v0 x e

noncomputable def vertexBendSum (x : Nat → Fin 3 → ℝ) (v : Fin N.V) : ℝ :=
  ((N.edges.filter fun e => e.1 == v || e.2 == v).map (N.bend v0 x)).sum

end Net

/-- L1 target (TARGETS.md): at every feasible point the read-off bends
sum to 2*pi at every vertex. Machine-checked numerically 2026-07-10
(random feasible point, v10 net, sums = 2*pi to 1e-15); informal
three-case counting proof in neo/bendq_sandbox/reports/
IDEAL_VARIATIONAL_CLAIM.md (Addendum). Stated here as a target, not
assumed anywhere.

The Euler face-count hypothesis `faces.length = 2*V - 4` is REQUIRED:
`ClosedOriented` alone allows tori, and on the 3x3 grid torus (V=9,
F=18) a random feasible point gives bend sum -2*pi at v0 (all other
vertices +2*pi) — measured 2026-07-10, matching the counting formula
pi*(2V - 2 - F) for the v0 case. -/
def conjecture_sliceIdentity : Prop :=
  ∀ (N : Net) (v0 : Fin N.V) (x : Nat → Fin 3 → ℝ),
    N.ClosedOriented → N.faces.length = 2 * N.V - 4 → N.Feasible v0 x →
    ∀ v : Fin N.V, N.vertexBendSum v0 x v = 2 * Real.pi
