import Checkpoint.Geometry
import Checkpoint.Examples
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Targets for the November turning certificates and October sphere selectors.
The certificate-to-model bridges remain open. Supplied face winding is unchanged. -/
namespace Checkpoint.Turning


/-- Ordinary hyperbolic infinitesimal rigidity, with the radii held fixed. -/
def FixedRadiusRigid (N : Net) (X : Fin N.V → Fin 4 → ℝ) : Prop :=
  ∀ d : Fin N.V → Fin 4 → ℝ,
    (∀ v, FixedSep.mink (X v) (d v) = 0) →
    (∀ e ∈ N.edges, FixedSep.mink (d e.1) (X e.2) + FixedSep.mink (X e.1) (d e.2) = 0) →
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, FixedSep.IsLorentzInfinitesimal A ∧
      ∀ v, d v = Matrix.mulVec A (X v)

noncomputable def turnings (N : Net)
    (X : (Fin N.V → ℝ) → Fin N.V → Fin 4 → ℝ) (r : Fin N.V → ℝ) : Fin N.V → ℝ :=
  fun v => FiniteRadius.bendSum N (X r) v

noncomputable def turningMatrix (N : Net)
    (X : (Fin N.V → ℝ) → Fin N.V → Fin 4 → ℝ) (r : Fin N.V → ℝ) :
    Matrix (Fin N.V) (Fin N.V) ℝ :=
  fun i j => fderiv ℝ (turnings N X) r (Pi.single j 1) i

/-- A full-radius local sheet around the entire certified segment, with opposite
endpoint determinant signs and a nonzero turning kernel at an interior scale.
Rigidity, link simplicity and strict local support hold at that same realization.
No global embedding or immersed filling is asserted. -/
def RankLossOnRay (N : Net) (R : Fin N.V → ℝ) (a b : ℝ) : Prop :=
  N.IsPrimeSixNet ∧ 0 < a ∧ a < b ∧
  ∃ U : Set (Fin N.V → ℝ), IsOpen U ∧ IsConnected U ∧
    (∀ t ∈ Set.Icc a b, (fun v => t * R v) ∈ U) ∧
    ∃ X : (Fin N.V → ℝ) → Fin N.V → Fin 4 → ℝ,
      ContDiffOn ℝ 1 X U ∧
      (∀ r ∈ U, FiniteRadius.IsRealization N r (X r) ∧ FiniteRadius.VGP N r ∧
        Geometry.NarrowHyperbolic N (X r) ∧ FixedRadiusRigid N (X r) ∧
        DifferentiableAt ℝ (turnings N X) r) ∧
      (turningMatrix N X (fun v => a * R v)).det < 0 ∧
      0 < (turningMatrix N X (fun v => b * R v)).det ∧
      ∃ t ∈ Set.Ioo a b, ∃ dr : Fin N.V → ℝ,
        dr ≠ 0 ∧ fderiv ℝ (turnings N X) (fun v => t * R v) dr = 0

def conjecture_rankLoss22 : Prop :=
  RankLossOnRay Examples.turning22 Examples.turning22Radii
    (10006815672551106/10000000000000000) (1000682730998723/1000000000000000)

def conjecture_rankLoss26 : Prop :=
  RankLossOnRay Examples.turning26 Examples.turning26Radii
    (10003306196811739/10000000000000000) (1000331927943443/1000000000000000)

/-- A conditional projection: rigidity and rank loss refer to the very same
placement at an interior point of the supplied radius segment. -/
theorem rankLoss_at_rigid_point {N : Net} {R : Fin N.V → ℝ} {a b : ℝ}
    (h : RankLossOnRay N R a b) :
    ∃ t ∈ Set.Ioo a b, ∃ X : (Fin N.V → ℝ) → Fin N.V → Fin 4 → ℝ,
      FiniteRadius.IsRealization N (fun v => t * R v) (X (fun v => t * R v)) ∧
      FiniteRadius.VGP N (fun v => t * R v) ∧
      Geometry.NarrowHyperbolic N (X (fun v => t * R v)) ∧
      FixedRadiusRigid N (X (fun v => t * R v)) ∧
      DifferentiableAt ℝ (turnings N X) (fun v => t * R v) ∧
      ∃ dr : Fin N.V → ℝ, dr ≠ 0 ∧
        fderiv ℝ (turnings N X) (fun v => t * R v) dr = 0 := by
  obtain ⟨_, _, _, U, _, _, hU, X, _, hX, _, _, t, ht, dr, hdr, hk⟩ := h
  have hr := hX (fun v => t * R v) (hU t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  exact ⟨t, ht, X, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, dr, hdr, hk⟩

end Checkpoint.Turning

namespace Checkpoint.Spheres

abbrev Face (N : Net) := Fin N.V × Fin N.V × Fin N.V

def CornerNeighbor (N : Net) (f : Face N) (w : Fin N.V) : Prop :=
  w ∉ FiniteRadius.faceVerts f ∧ ∃ v ∈ FiniteRadius.faceVerts f, N.adjB w v = true

noncomputable def incenter (N : Net) (P : Fin N.V → Fin 3 → ℝ)
    (r : Fin N.V → ℝ) (f : Face N) : Fin 3 → ℝ :=
  (1 / (2 * (r f.1 + r f.2.1 + r f.2.2))) •
    ((r f.2.1 + r f.2.2) • P f.1 + (r f.2.2 + r f.1) • P f.2.1 +
      (r f.1 + r f.2.1) • P f.2.2)

noncomputable def inradius (N : Net) (r : Fin N.V → ℝ) (f : Face N) : ℝ :=
  Real.sqrt (r f.1 * r f.2.1 * r f.2.2 / (r f.1 + r f.2.1 + r f.2.2))

noncomputable def unit (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / Real.sqrt (Euclidean.dot u u)) • u

noncomputable def normal (N : Net) (P : Fin N.V → Fin 3 → ℝ) (f : Face N) : Fin 3 → ℝ :=
  unit (Euclidean.normal (P f.1) (P f.2.1) (P f.2.2))

noncomputable def powerG (N : Net) (P : Fin N.V → Fin 3 → ℝ)
    (r : Fin N.V → ℝ) (f : Face N) (w : Fin N.V) : ℝ :=
  Euclidean.sqDist (P w) (incenter N P r f) - (inradius N r f)^2 - (r w)^2

noncomputable def powerB (N : Net) (P : Fin N.V → Fin 3 → ℝ)
    (r : Fin N.V → ℝ) (f : Face N) (w : Fin N.V) : ℝ :=
  2 * Euclidean.dot (normal N P f) (P w - incenter N P r f)

/-- Squared center distance minus the sum of the two squared radii.
Positive power means weighted clearance, not disjoint balls. -/
noncomputable def power (N : Net) (P : Fin N.V → Fin 3 → ℝ)
    (r : Fin N.V → ℝ) (f : Face N) (t : ℝ) (w : Fin N.V) : ℝ :=
  Euclidean.sqDist (P w) (incenter N P r f + t • normal N P f) -
    ((inradius N r f)^2 + t^2) - (r w)^2

/-- Exactly the tested open-above case: finite lower endpoint plus one. -/
noncomputable def neighborOffset (N : Net) (P : Fin N.V → Fin 3 → ℝ)
    (r : Fin N.V → ℝ) (f : Face N) : ℝ :=
  sSup ((fun w => powerG N P r f w / powerB N P r f w) ''
    {w | CornerNeighbor N f w}) + 1

def NeighborFailure (N : Net) (P : Fin N.V → Fin 3 → ℝ)
    (r : Fin N.V → ℝ) (f : Face N) : Prop :=
  f ∈ N.faces ∧ (∃ w, CornerNeighbor N f w) ∧
  (∀ w, CornerNeighbor N f w → powerB N P r f w < 0) ∧
  (∀ w, CornerNeighbor N f w → 0 < power N P r f (neighborOffset N P r f) w) ∧
  ∃ w, w ∉ FiniteRadius.faceVerts f ∧ ¬ CornerNeighbor N f w ∧
    power N P r f (neighborOffset N P r f) w < 0

/-- Inversion at the contact point on the first supplied edge; a negative
inversion power adds pi, as in the archived angular rule. -/
noncomputable def phase (N : Net) (P : Fin N.V → Fin 3 → ℝ)
    (r : Fin N.V → ℝ) (f : Face N) (w : Fin N.V) : ℝ :=
  let T := P f.1 + r f.1 • unit (P f.2.1 - P f.1)
  let u := unit (incenter N P r f - T)
  let C := T + (1 / inradius N r f) • u
  let px := Euclidean.sqDist (P w) T - (r w)^2
  let h := T + (2 / px) • (P w - T) - C
  let q := Complex.arg ⟨Euclidean.dot h u, Euclidean.dot h (normal N P f)⟩ +
    (if px < 0 then Real.pi else 0)
  if q < 0 then q + 2 * Real.pi else q

def ArcContains (s W p : ℝ) : Prop :=
  ∃ k : ℤ, s ≤ p + 2 * Real.pi * k ∧ p + 2 * Real.pi * k ≤ s + W

def MinimalNeighborArc (N : Net) (P : Fin N.V → Fin 3 → ℝ)
    (r : Fin N.V → ℝ) (f : Face N) (s W : ℝ) : Prop :=
  0 ≤ s ∧ s < 2 * Real.pi ∧ 0 ≤ W ∧ W < Real.pi ∧
  (∀ w, CornerNeighbor N f w → ArcContains s W (phase N P r f w)) ∧
  ∀ s' W' : ℝ, 0 ≤ W' → W' < W →
    ¬ ∀ w, CornerNeighbor N f w → ArcContains s' W' (phase N P r f w)

noncomputable def angularOffset (N : Net) (r : Fin N.V → ℝ) (f : Face N) (s W : ℝ) : ℝ :=
  inradius N r f * (Real.sin s + Real.sin (s+W)) / (Real.cos s + Real.cos (s+W))

def AngularFailure (N : Net) (P : Fin N.V → Fin 3 → ℝ)
    (r : Fin N.V → ℝ) (f : Face N) : Prop :=
  f ∈ N.faces ∧ (∃ w, CornerNeighbor N f w) ∧
  (∀ w, w ∉ FiniteRadius.faceVerts f →
    Euclidean.sqDist (P w) (P f.1 + r f.1 • unit (P f.2.1-P f.1)) - (r w)^2 ≠ 0) ∧
  ∃ s W, MinimalNeighborArc N P r f s W ∧
    Real.cos s + Real.cos (s+W) ≠ 0 ∧
    (∀ w, CornerNeighbor N f w → 0 < power N P r f (angularOffset N r f s W) w) ∧
    (5 : ℕ) < N.V ∧ ∃ w : Fin N.V, w.val = 5 ∧
      w ∉ FiniteRadius.faceVerts f ∧ ¬ CornerNeighbor N f w ∧
      power N P r f (angularOffset N r f s W) w < 0

/-- The class actually checked by the two certificates; no global embedding is
added. Every face has a genuine finite pencil sphere with strict foreign power. -/
def Admitted (N : Net) (P : Fin N.V → Fin 3 → ℝ) (r : Fin N.V → ℝ) : Prop :=
  Euclidean.IsRealization N r P ∧ Euclidean.VGP N r ∧ Euclidean.Nondegenerate N P ∧
  (∀ v, Geometry.SimpleLink N P v ∧ 0 < Euclidean.bendSum N P v) ∧
  ∀ f ∈ N.faces, ∃ t : ℝ, ∀ w, w ∉ FiniteRadius.faceVerts f → 0 < power N P r f t w

def conjecture_neighbor12 : Prop :=
  Examples.sphere12.IsPrimeSixNet ∧ ∃ P, Admitted Examples.sphere12 P Examples.sphere12Radii ∧
    NeighborFailure Examples.sphere12 P Examples.sphere12Radii (⟨1, by decide⟩,⟨8, by decide⟩,⟨3, by decide⟩)

def conjecture_selectors18 : Prop :=
  Examples.sphere18.IsPrimeSixNet ∧ ∃ P, Admitted Examples.sphere18 P Examples.sphere18Radii ∧
    (∀ f ∈ ([(⟨7, by decide⟩,⟨11, by decide⟩,⟨12, by decide⟩),(⟨8, by decide⟩,⟨12, by decide⟩,⟨13, by decide⟩),(⟨12, by decide⟩,⟨16, by decide⟩,⟨13, by decide⟩),(⟨11, by decide⟩,⟨14, by decide⟩,⟨15, by decide⟩),(⟨13, by decide⟩,⟨16, by decide⟩,⟨17, by decide⟩),(⟨15, by decide⟩,⟨17, by decide⟩,⟨16, by decide⟩)] :
      List (Face Examples.sphere18)), NeighborFailure Examples.sphere18 P Examples.sphere18Radii f) ∧
    (∀ f ∈ ([(⟨3, by decide⟩,⟨7, by decide⟩,⟨8, by decide⟩),(⟨7, by decide⟩,⟨11, by decide⟩,⟨12, by decide⟩),(⟨7, by decide⟩,⟨12, by decide⟩,⟨8, by decide⟩),(⟨8, by decide⟩,⟨12, by decide⟩,⟨13, by decide⟩)] : List (Face Examples.sphere18)),
      AngularFailure Examples.sphere18 P Examples.sphere18Radii f)

end Checkpoint.Spheres
