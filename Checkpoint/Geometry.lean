import FiniteRadius.Limits
import Lob.Cone

namespace Checkpoint.Geometry

/-- Unit directions in the positive span of a finite set of vertex directions. -/
def sphericalSpan {N : Net} (D : Fin N.V → Fin 3 → ℝ) (S : Finset (Fin N.V)) :
    Set (Fin 3 → ℝ) :=
  {p | Euclidean.dot p p = 1 ∧ ∃ c : Fin N.V → ℝ,
    (∀ w, 0 ≤ c w) ∧ (∀ w, w ∉ S → c w = 0) ∧ p = ∑ w, c w • D w}

/-- Geodesic link arcs meet exactly on their common labeled endpoints.
Independence excludes collapsed or antipodal adjacent directions. -/
def SimpleLink (N : Net) (P : Fin N.V → Fin 3 → ℝ) (v : Fin N.V) : Prop :=
  let D := fun w => P w - P v
  (∀ e ∈ N.linkArcs v, LinearIndependent ℝ ![D e.1, D e.2]) ∧
  ∀ e ∈ N.linkArcs v, ∀ f ∈ N.linkArcs v,
    sphericalSpan D {e.1,e.2} ∩ sphericalSpan D {f.1,f.2} ⊆
      sphericalSpan D ({e.1,e.2} ∩ {f.1,f.2})

/-- A strict supporting hemisphere for the link. The signed turning condition
is supplied separately so that the designated inner side is retained. -/
def StrictSupport (N : Net) (P : Fin N.V → Fin 3 → ℝ) (v : Fin N.V) : Prop :=
  ∃ n : Fin 3 → ℝ, ∀ w, N.adjB v w = true → 0 < Euclidean.dot n (P w - P v)

def NarrowEuclidean (N : Net) (P : Fin N.V → Fin 3 → ℝ) : Prop :=
  ∀ v, SimpleLink N P v ∧ StrictSupport N P v ∧ 0 < Euclidean.bendSum N P v

def NarrowHyperbolic (N : Net) (X : Fin N.V → Fin 4 → ℝ) : Prop :=
  ∀ v, SimpleLink N (fun w => FiniteRadius.klein (X w)) v ∧
    StrictSupport N (fun w => FiniteRadius.klein (X w)) v ∧
    0 < FiniteRadius.bendSum N X v

/-- Transverse component from an oriented axis to a third point. -/
noncomputable def axisPerp (a b c : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (c-a) - (Euclidean.dot (c-a) (b-a) / Euclidean.dot (b-a) (b-a)) • (b-a)

noncomputable def axisAngle (a b c d : Fin 3 → ℝ) : ℝ :=
  let u := axisPerp a b c
  let v := axisPerp a b d
  Real.arccos (Euclidean.dot u v /
    Real.sqrt (Euclidean.dot u u * Euclidean.dot v v))

/-- Positive coned cells and one full turn at each interior cone edge.
The combinatorial disk/ball property is a separate finite check for the hub net. -/
def PositiveHubCone (N : Net) (X : Fin N.V → Fin 4 → ℝ) (h : Fin N.V) : Prop :=
  (∀ f ∈ N.coned h,
    0 < FixedSep.det4 (X f.1) (X f.2.1) (X f.2.2) (X h)) ∧
  ∀ w, w ≠ h → N.adjB h w = false →
    (((N.coned h).filterMap (N.rotAt w)).map fun e =>
      axisAngle (FiniteRadius.klein (X h)) (FiniteRadius.klein (X w))
        (FiniteRadius.klein (X e.1)) (FiniteRadius.klein (X e.2))).sum = 2 * Real.pi

noncomputable def coneHull (N : Net) (X : Fin N.V → Fin 4 → ℝ)
    (h : Fin N.V) (f : Fin N.V × Fin N.V × Fin N.V) : Set (Fin 3 → ℝ) :=
  FiniteRadius.hull X {h,f.1,f.2.1,f.2.2}

/-- Signed multiplicity of the finite fan at a point off all cell boundaries.
This is an explicit cone count, not an assumed topological-degree theorem. -/
noncomputable def coneCount (N : Net) (X : Fin N.V → Fin 4 → ℝ)
    (h : Fin N.V) (p : Fin 3 → ℝ) : ℤ := by
  classical
  exact ((N.coned h).map fun f =>
    if p ∈ interior (coneHull N X h f) then
      if 0 < FixedSep.det4 (X f.1) (X f.2.1) (X f.2.2) (X h) then 1 else -1
    else 0).sum

def GenericConePoint (N : Net) (X : Fin N.V → Fin 4 → ℝ)
    (h : Fin N.V) (p : Fin 3 → ℝ) : Prop :=
  ∀ f ∈ N.coned h, p ∉ frontier (coneHull N X h f)

end Checkpoint.Geometry
