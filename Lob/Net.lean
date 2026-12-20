import Mathlib

/-!
# Nets: oriented triangulated closed surfaces as literal data

L0 statement layer (G1 spec notes/g1-specs/2026-07-10-L0-definitions.md,
codex-audited). Predicates are Bool-valued with Prop wrappers so literal
test nets are `decide`-checkable. `ClosedOriented` encodes a closed
oriented 2-pseudomanifold — NOT sphere-ness or link-connectivity
(G1 fix 1); a `SphereLike` predicate is added only when a proof needs it.
-/

structure Net where
  V : Nat
  faces : List (Fin V × Fin V × Fin V)

namespace Net

variable (N : Net)

/-- Vertex `j` of face `f`. The normative indexing helper (G1 fix 4):
everything downstream routes through this. -/
def faceVertex (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) : Fin N.V :=
  if j = 0 then f.1 else if j = 1 then f.2.1 else f.2.2

/-- The three directed edges of each face, in face order. -/
def dedges : List (Fin N.V × Fin N.V) :=
  N.faces.flatMap fun f => [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]

/-- Closed oriented 2-pseudomanifold, Bool core: at least 4 vertices;
every directed edge occurs exactly once AND its reverse occurs
(G1 fix 2 — explicit reverse-pair condition); faces have 3 distinct
vertices; every vertex meets some face. -/
def closedOrientedB : Bool :=
  decide (4 ≤ N.V) &&
  (N.dedges.all fun e => N.dedges.count e == 1 && N.dedges.contains (e.2, e.1)) &&
  (N.faces.all fun f => f.1 != f.2.1 && f.2.1 != f.2.2 && f.2.2 != f.1) &&
  ((List.finRange N.V).all fun v => N.dedges.any fun e => e.1 == v)

def ClosedOriented : Prop := N.closedOrientedB = true

/-- Normalized (min,max) undirected edge. -/
def edgeOf (e : Fin N.V × Fin N.V) : Fin N.V × Fin N.V :=
  if e.1 ≤ e.2 then e else (e.2, e.1)

def edges : List (Fin N.V × Fin N.V) := (N.dedges.map N.edgeOf).dedup

def adjB (a b : Fin N.V) : Bool :=
  N.dedges.contains (a, b) || N.dedges.contains (b, a)

def deg (v : Fin N.V) : Nat :=
  (N.edges.filter fun e => e.1 == v || e.2 == v).length

def maxDeg : Nat := ((List.finRange N.V).map N.deg).foldr max 0

/-- Primality, Bool core: every 3 pairwise-adjacent vertices span a face.
Equals "no separating triangle" only under a (future) `SphereLike`
hypothesis (G1 fix 3). The double octahedron must FAIL this: its
junction triple is pairwise adjacent but spans no face. -/
def isPrimeB : Bool :=
  (List.finRange N.V).all fun a =>
  (List.finRange N.V).all fun b =>
  (List.finRange N.V).all fun c =>
    !(a != b && b != c && a != c && N.adjB a b && N.adjB b c && N.adjB a c) ||
    (N.faces.any fun f =>
      let s := [f.1, f.2.1, f.2.2]
      s.contains a && s.contains b && s.contains c)

def IsPrime : Prop := N.isPrimeB = true

end Net
