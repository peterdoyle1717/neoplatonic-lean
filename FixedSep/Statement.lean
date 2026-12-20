import Mathlib
import Lob.Net

/-!
# The fixed-separation theorem: statement

Peter (top-level thread, 2026-10-17 10:20 EDT), on the theorem proved preformally in
`neoconvex/top-level/2026-10-17-fixed-separation-proof.pdf`:

> There is an absolute s₀ such that every prime 6-net whose cone points are pairwise at least
> s₀ apart, in the flat metric with unit equilateral faces, has a strictly convex decorated
> equilateral ideal realization, the only convex one. … 1. let's formalize the statement and
> proof in lean.

This file states that theorem as the named target `FixedSep.conjecture_fixedSeparation`. Nothing is
assumed: every unproved statement is a `def … : Prop`.

Conventions (G1 spec `notes/g1-specs/2026-10-17-fixedsep-statement.md`):
* Nets are `Net` from `Lob.Net` (audited L0). A face `(a, b, c)` is read counterclockwise from
  outside. This is a convention of the data; it is never checked or corrected.
* Separation is measured in graph distance (lattice steps). Flat distance ≤ graph distance
  ≤ 4·(flat distance) + 4, so the existential statement is the same in either metric; that
  comparison is a proof obligation, not part of the statement.
* Minkowski form on `Fin 4 → ℝ`: signature `(+,+,+,−)`, time coordinate `3` (the formula of
  `lorentzForm` in `Packing/Octahedron/LinkBridge.lean`).
* A decorated ideal realization gives each vertex a future null vector: an ideal point together
  with a horosphere. Equilateral: inner product `-1` on every edge (a common negative value
  rescales to `-1`).
* Strict convexity: `det [V_a; V_b; V_c; V_x] > 0` (rows) for every face `(a, b, c)` and every
  vertex `x` off it.
-/

namespace Net

variable (N : Net)

/-! ## Prime 6-nets -/

/-- The edge graph: `a ~ b` iff `a ≠ b` and `(a, b)` or `(b, a)` is a directed edge of a face. -/
def graph : SimpleGraph (Fin N.V) :=
  SimpleGraph.fromRel fun a b => N.dedges.contains (a, b) = true

instance (N : Net) : DecidableRel N.graph.Adj := fun a b =>
  decidable_of_iff _ (SimpleGraph.fromRel_adj _ a b).symm

/-- The face `f` read from `v`: `some (a, b)` when `f` is a rotation of `(v, a, b)`. -/
def rotAt (v : Fin N.V) (f : Fin N.V × Fin N.V × Fin N.V) : Option (Fin N.V × Fin N.V) :=
  if f.1 = v then some (f.2.1, f.2.2)
  else if f.2.1 = v then some (f.2.2, f.1)
  else if f.2.2 = v then some (f.1, f.2.1)
  else none

/-- The directed link of `v`: one arc `a → b` for each face `(v, a, b)`. -/
def linkArcs (v : Fin N.V) : List (Fin N.V × Fin N.V) := N.faces.filterMap (N.rotAt v)

/-- The successor of `a` in the link of `v` (`a` itself if there is none). -/
def linkNext (v a : Fin N.V) : Fin N.V :=
  match (N.linkArcs v).find? (fun e => e.1 == a) with
  | some e => e.2
  | none => a

/-- The `k`-fold successor in the link of `v`. -/
def linkIter (v a : Fin N.V) : Nat → Fin N.V
  | 0 => a
  | k + 1 => N.linkNext v (linkIter v a k)

/-- The link of `v` is one cycle: the successor orbit of the first link vertex has exact period
the number of faces at `v`. -/
def linkCycleB (v : Fin N.V) : Bool :=
  match N.linkArcs v with
  | [] => false
  | e :: _ =>
    let n := (N.linkArcs v).length
    (List.range n).all (fun k => k == 0 || N.linkIter v e.1 k != e.1) &&
      N.linkIter v e.1 n == e.1

/-- The vertices within `k` steps of `v₀`. -/
def reach (v₀ : Fin N.V) : Nat → List (Fin N.V)
  | 0 => [v₀]
  | k + 1 =>
    let R := reach v₀ k
    R ++ (List.finRange N.V).filter (fun w => !R.contains w && R.any (fun u => N.adjB u w))

/-- Every vertex is within `V` steps of vertex `0`. -/
def connectedB : Bool :=
  if h : 0 < N.V then
    (List.finRange N.V).all (fun w => (N.reach ⟨0, h⟩ N.V).contains w)
  else true

/-- Euler's formula for the sphere, `V − E + F = 2`. -/
def eulerB : Bool := N.V + N.faces.length == N.edges.length + 2

def sphereLikeB : Bool :=
  N.connectedB && (List.finRange N.V).all N.linkCycleB && N.eulerB

/-- A triangulated sphere: connected, every vertex link one cycle, and `V − E + F = 2`.
(Used together with `ClosedOriented`.) -/
def SphereLike : Prop := N.sphereLikeB = true

/-- A prime 6-net: a closed oriented triangulated sphere in which every 3-cycle bounds a face and
every degree is at most 6. -/
def IsPrimeSixNet : Prop := N.ClosedOriented ∧ N.SphereLike ∧ N.IsPrime ∧ N.maxDeg ≤ 6

/-- The cone points (vertices of degree other than 6) are pairwise at least `S` steps apart. -/
def ConeSeparated (S : ℕ) : Prop :=
  ∀ u v : Fin N.V, u ≠ v → N.deg u ≠ 6 → N.deg v ≠ 6 → S ≤ N.graph.dist u v

end Net

namespace FixedSep

open Matrix

/-! ## Decorated ideal realizations -/

/-- The Minkowski form, signature `(+,+,+,−)`, time coordinate `3`. -/
def mink (x y : Fin 4 → ℝ) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2 - x 3 * y 3

/-- The determinant of the `4 × 4` matrix with rows `a, b, c, d`. -/
noncomputable def det4 (a b c d : Fin 4 → ℝ) : ℝ := (Matrix.of ![a, b, c, d]).det

/-- A decorated equilateral ideal realization of `N`: a future null vector at each vertex, with
inner product `-1` along every edge. -/
structure IdealRealization (N : Net) where
  vec : Fin N.V → Fin 4 → ℝ
  null : ∀ v, mink (vec v) (vec v) = 0
  future : ∀ v, 0 < vec v 3
  equilateral : ∀ a b, N.graph.Adj a b → mink (vec a) (vec b) = -1

variable {N : Net}

/-- `x` is not a vertex of the face `f`. -/
def OffFace (f : Fin N.V × Fin N.V × Fin N.V) (x : Fin N.V) : Prop :=
  x ≠ f.1 ∧ x ≠ f.2.1 ∧ x ≠ f.2.2

/-- The determinant of a face `f` with a fourth vertex `x`. -/
noncomputable def faceDet (R : IdealRealization N) (f : Fin N.V × Fin N.V × Fin N.V)
    (x : Fin N.V) : ℝ :=
  det4 (R.vec f.1) (R.vec f.2.1) (R.vec f.2.2) (R.vec x)

/-- Strict convexity with exactly the net's faces: every other vertex lies strictly on the inner
side of every face. -/
def StrictlyConvex (R : IdealRealization N) : Prop :=
  ∀ f ∈ N.faces, ∀ x, OffFace f x → 0 < faceDet R f x

/-- A convex realization: distinct ideal points, every face plane supporting, and not flat. -/
def ConvexRealization (R : IdealRealization N) : Prop :=
  (∀ a b, a ≠ b → mink (R.vec a) (R.vec b) ≠ 0) ∧
  (∀ f ∈ N.faces, ∀ x, OffFace f x → 0 ≤ faceDet R f x) ∧
  (∃ f ∈ N.faces, ∃ x, OffFace f x ∧ 0 < faceDet R f x)

/-- A proper orthochronous Lorentz transformation. -/
def IsProperLorentz (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∀ x y, mink (A *ᵥ x) (A *ᵥ y) = mink x y) ∧ A.det = 1 ∧ 0 < A 3 3

/-- Two realizations differ by a proper orthochronous Lorentz transformation. -/
def LorentzEquiv (R R' : IdealRealization N) : Prop :=
  ∃ A, IsProperLorentz A ∧ ∀ v, R'.vec v = A *ᵥ R.vec v

/-- First-order motions of the vectors keeping them null and the edge products `-1`. -/
def DecoratedKernel (R : IdealRealization N) : Set (Fin N.V → Fin 4 → ℝ) :=
  {W | (∀ v, mink (R.vec v) (W v) = 0) ∧
    ∀ a b, N.graph.Adj a b → mink (R.vec a) (W b) + mink (W a) (R.vec b) = 0}

/-- An element of the Lorentz Lie algebra `so(3,1)`. -/
def IsLorentzInfinitesimal (X : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ x y, mink (X *ᵥ x) y + mink x (X *ᵥ y) = 0

/-- Nondegeneracy: the decorated kernel is exactly `so(3,1)`. -/
def Nondegenerate (R : IdealRealization N) : Prop :=
  ∀ W ∈ DecoratedKernel R, ∃ X, IsLorentzInfinitesimal X ∧ ∀ v, W v = X *ᵥ R.vec v

/-! ## The targets -/

/-- Peter's conclusion for one net: a strictly convex decorated equilateral ideal realization,
the only convex one. -/
def IdealExistence (N : Net) : Prop :=
  ∃ R : IdealRealization N, StrictlyConvex R ∧
    ∀ R' : IdealRealization N, ConvexRealization R' → LorentzEquiv R R'

/-- The same, with the nondegeneracy of item 4 of the fixed-base theorem. -/
def IdealExistenceNondeg (N : Net) : Prop :=
  ∃ R : IdealRealization N, StrictlyConvex R ∧ Nondegenerate R ∧
    ∀ R' : IdealRealization N, ConvexRealization R' → LorentzEquiv R R'

/-- **The fixed-separation theorem** (target): there is an absolute `S` such that every prime
6-net whose cone points are pairwise at least `S` steps apart has a strictly convex decorated
equilateral ideal realization, the only convex one. -/
def conjecture_fixedSeparation : Prop :=
  ∃ S : ℕ, ∀ N : Net, N.IsPrimeSixNet → N.ConeSeparated S → IdealExistence N

/-- The fixed-separation theorem with nondegeneracy (target). -/
def conjecture_fixedSeparationNondeg : Prop :=
  ∃ S : ℕ, ∀ N : Net, N.IsPrimeSixNet → N.ConeSeparated S → IdealExistenceNondeg N

/-- Peter's goal `s₀ = 1` (target): every prime 6-net. -/
def conjecture_allPrimeSixNets : Prop := ∀ N : Net, N.IsPrimeSixNet → IdealExistence N

theorem idealExistence_of_nondeg {N : Net} (h : IdealExistenceNondeg N) : IdealExistence N := by
  obtain ⟨R, h1, _, h3⟩ := h
  exact ⟨R, h1, h3⟩

theorem fixedSeparation_of_nondeg (h : conjecture_fixedSeparationNondeg) : conjecture_fixedSeparation := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, fun N hN hsep => idealExistence_of_nondeg (hS N hN hsep)⟩

theorem fixedSeparation_of_all (h : conjecture_allPrimeSixNets) : conjecture_fixedSeparation :=
  ⟨0, fun N hN _ => h N hN⟩

end FixedSep
