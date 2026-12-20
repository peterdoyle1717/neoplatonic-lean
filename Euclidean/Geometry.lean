import FiniteRadius.Weak

/-! Euclidean polyhedra in literal coordinates. All lengths use the Euclidean dot
product, not the norm on a Pi type. Face winding is input data. G1: 2026-12-08. -/

namespace Euclidean

def dot (x y : Fin 3 → ℝ) : ℝ := ∑ i, x i * y i

def sqDist (x y : Fin 3 → ℝ) : ℝ := dot (x - y) (x - y)

noncomputable def length (x y : Fin 3 → ℝ) : ℝ := Real.sqrt (sqDist x y)

/-- Labeled Euclidean congruence, allowing all ambient isometries: equality of
all pairwise Euclidean squared distances. -/
def Congruent (N : Net) (X Y : Fin N.V → Fin 3 → ℝ) : Prop :=
  ∀ a b, sqDist (X a) (X b) = sqDist (Y a) (Y b)

noncomputable def hull {N : Net} (X : Fin N.V → Fin 3 → ℝ) (s : Finset (Fin N.V)) :
    Set (Fin 3 → ℝ) := convexHull ℝ (X '' (s : Set (Fin N.V)))

def Nondegenerate (N : Net) (X : Fin N.V → Fin 3 → ℝ) : Prop :=
  ∀ f ∈ N.faces, AffineIndependent ℝ ![X f.1, X f.2.1, X f.2.2]

def Embedded (N : Net) (X : Fin N.V → Fin 3 → ℝ) : Prop :=
  Nondegenerate N X ∧ ∀ f ∈ N.faces, ∀ g ∈ N.faces,
    hull X (FiniteRadius.faceVerts f) ∩ hull X (FiniteRadius.faceVerts g) ⊆
      hull X (FiniteRadius.faceVerts f ∩ FiniteRadius.faceVerts g)

def cross (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- The outer normal of the face with the supplied winding. -/
def normal (x y z : Fin 3 → ℝ) : Fin 3 → ℝ := cross (y - x) (z - x)

def innerSide (x y z w : Fin 3 → ℝ) : ℝ := -dot (normal x y z) (w - x)

noncomputable def bend (N : Net) (X : Fin N.V → Fin 3 → ℝ) (v a : Fin N.V) : ℝ :=
  let b := N.linkNext v a
  let d := N.linkNext a v
  let nf := normal (X v) (X a) (X b)
  let ng := normal (X a) (X v) (X d)
  let θ := Real.arccos (dot nf ng / Real.sqrt (dot nf nf * dot ng ng))
  if 0 ≤ innerSide (X v) (X a) (X b) (X d) then θ else -θ

noncomputable def bendSum (N : Net) (X : Fin N.V → Fin 3 → ℝ) (v : Fin N.V) : ℝ :=
  ((N.linkArcs v).map fun e => bend N X v e.1).sum

def Undented (N : Net) (X : Fin N.V → Fin 3 → ℝ) : Prop := ∀ v, 0 ≤ bendSum N X v

def Planar (N : Net) (X : Fin N.V → Fin 3 → ℝ) : Prop :=
  ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∃ c : ℝ, ∀ v, dot n (X v) = c

def DoublyCovered (N : Net) (X : Fin N.V → Fin 3 → ℝ) : Prop :=
  ∀ p, (∃ f ∈ N.faces, p ∈ hull X (FiniteRadius.faceVerts f)) →
    (∀ e ∈ N.edges, p ∉ hull X ({e.1, e.2} : Finset (Fin N.V))) →
    {f | f ∈ N.faces ∧ p ∈ hull X (FiniteRadius.faceVerts f)}.ncard = 2

/-- Arbitrary edge lengths; symmetry is required on normalized edges. -/
def ValidMetric (N : Net) (l : Fin N.V → Fin N.V → ℝ) : Prop :=
  (∀ e ∈ N.edges, 0 < l e.1 e.2 ∧ l e.1 e.2 = l e.2 e.1) ∧
  ∀ f ∈ N.faces,
    l f.1 f.2.1 < l f.1 f.2.2 + l f.2.1 f.2.2 ∧
    l f.1 f.2.2 < l f.1 f.2.1 + l f.2.1 f.2.2 ∧
    l f.2.1 f.2.2 < l f.1 f.2.1 + l f.1 f.2.2

noncomputable def metricAngle (l : ι → ι → ℝ) (v a b : ι) : ℝ :=
  Real.arccos ((l v a ^ 2 + l v b ^ 2 - l a b ^ 2) / (2 * l v a * l v b))

noncomputable def metricDefect (N : Net) (l : Fin N.V → Fin N.V → ℝ)
    (v : Fin N.V) : ℝ :=
  2 * Real.pi - ((N.linkArcs v).map fun e => metricAngle l v e.1 e.2).sum

def RealizesMetric (N : Net) (l : Fin N.V → Fin N.V → ℝ)
    (X : Fin N.V → Fin 3 → ℝ) : Prop :=
  ∀ e ∈ N.edges, length (X e.1) (X e.2) = l e.1 e.2

def IsSPMetric (N : Net) (l : Fin N.V → Fin N.V → ℝ) : Prop :=
  ∃ r : Fin N.V → ℝ, (∀ v, 0 < r v) ∧ ∀ e ∈ N.edges, l e.1 e.2 = r e.1 + r e.2

noncomputable def geometricDefect (N : Net) (X : Fin N.V → Fin 3 → ℝ)
    (v : Fin N.V) : ℝ := metricDefect N (fun a b => length (X a) (X b)) v

/-- The embedded positive-defect class, used for the non-SP counterexamples. -/
def StrictlyNeoconvex (N : Net) (X : Fin N.V → Fin 3 → ℝ) : Prop :=
  Embedded N X ∧ Undented N X ∧ ∀ v, 0 < geometricDefect N X v

/-- First variation of every squared edge length is zero. -/
def InfinitesimalFlex (N : Net) (p q : Fin N.V → Fin 3 → ℝ) : Prop :=
  ∀ e ∈ N.edges, dot (p e.1 - p e.2) (q e.1 - q e.2) = 0

theorem sqDist_nonneg (x y : Fin 3 → ℝ) : 0 ≤ sqDist x y := by
  unfold sqDist dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem length_sq (x y : Fin 3 → ℝ) : length x y ^ 2 = sqDist x y :=
  Real.sq_sqrt (sqDist_nonneg x y)

theorem sqDist_symm (x y : Fin 3 → ℝ) : sqDist x y = sqDist y x := by
  simp [sqDist, dot, Fin.sum_univ_succ]
  ring

theorem length_symm (x y : Fin 3 → ℝ) : length x y = length y x := by
  unfold length
  rw [sqDist_symm]

/-- The Euclidean inner-side convention agrees with the old hyperbolic determinant. -/
theorem innerSide_eq_det4 (x y z w : Fin 3 → ℝ) :
    innerSide x y z w = FixedSep.det4 ![x 0, x 1, x 2, 1]
      ![y 0, y 1, y 2, 1] ![z 0, z 1, z 2, 1] ![w 0, w 1, w 2, 1] := by
  simp [innerSide, normal, cross, dot, FixedSep.det4, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The algebra behind snapping; no geometric membership assertion is involved. -/
theorem snapping_difference {N : Net} (p q : Fin N.V → Fin 3 → ℝ) (c : ℝ) (a b : Fin N.V) :
    sqDist (c • p a + q a) (c • p b + q b) -
      sqDist (c • p a - q a) (c • p b - q b) =
        4 * c * dot (p a - p b) (q a - q b) := by
  simp [sqDist, dot, Fin.sum_univ_succ]
  ring

theorem snapping_edges {N : Net} {p q : Fin N.V → Fin 3 → ℝ}
    (h : InfinitesimalFlex N p q) (c : ℝ) :
    ∀ e ∈ N.edges, sqDist (c • p e.1 + q e.1) (c • p e.2 + q e.2) =
      sqDist (c • p e.1 - q e.1) (c • p e.2 - q e.2) := by
  intro e he
  have hd := snapping_difference p q c e.1 e.2
  rw [h e he] at hd
  linarith

end Euclidean
