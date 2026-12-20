import Packing.Octahedron.CoveringAnchor
import Mathlib

/-!
# The regular set is open

`det P ≠ 0` and `det galeM ≠ 0` are open conditions on the joint parameters (the Gale matrix's
entries are `C¹` in `(x, A)` where `det P ≠ 0`), so the regular part of the Schur zero locus is an
open subset `regularOpens e` of the locus at every point of which `RegularZero` holds.  This
discharges the `regular` hypothesis of the covering statements for any open region inside it.
-/

namespace Packing.Octahedron

open Topology Filter Matrix

noncomputable section

section regularOpen

variable (e : BlockSplit)

/-- The frame entries are `C¹` where `det P ≠ 0`. -/
theorem contDiffAt_frameVec_entryJ (p₀ : JointParams) (hP : (blockP e p₀.1 p₀.2).det ≠ 0)
    (j : Fin 2) (v : OctVertex) :
    ContDiffAt ℝ 1 (fun p : JointParams => frameVec e p.1 p.2 j v) p₀ := by
  simp only [frameVec]
  rcases e.symm v with a | b
  · simp only [Sum.elim_inl, Pi.neg_apply, mulVec, dotProduct, Matrix.mul_apply]
    apply ContDiffAt.neg
    apply contDiffAt_finset_sum'
    intro c _
    apply ContDiffAt.mul _ contDiffAt_const
    apply contDiffAt_finset_sum'
    intro b _
    exact (contDiffAt_blockPinv_entryJ e p₀ hP a b).mul (contDiffAt_blockQ_entryJ e b c p₀)
  · simp only [Sum.elim_inr]
    exact contDiffAt_const

/-- The Gale matrix entries are `C¹` where `det P ≠ 0`. -/
theorem contDiffAt_galeM_entryJ (p₀ : JointParams) (hP : (blockP e p₀.1 p₀.2).det ≠ 0)
    (j i : Fin 3) : ContDiffAt ℝ 1 (fun p : JointParams => galeM e p.1 p.2 j i) p₀ := by
  simp only [galeM, galeTangentMatrix, schurFrameMatrix, galeProd]
  have h := fun (k : Fin 2) (v : OctVertex) => contDiffAt_frameVec_entryJ e p₀ hP k v
  fin_cases j
  · exact (h 0 (i, true)).mul (h 0 (i, false))
  · exact (((h 0 (i, true)).mul (h 1 (i, false))).add ((h 1 (i, true)).mul (h 0 (i, false)))).div_const 2
  · exact (h 1 (i, true)).mul (h 1 (i, false))

/-- `det galeM` is continuous where `det P ≠ 0`, so `det galeM ≠ 0` persists. -/
theorem eventually_det_galeM_ne (p₀ : JointParams) (hP : (blockP e p₀.1 p₀.2).det ≠ 0)
    (hM : (galeM e p₀.1 p₀.2).det ≠ 0) :
    ∀ᶠ p : JointParams in 𝓝 p₀, (galeM e p.1 p.2).det ≠ 0 :=
  (contDiffAt_det_of_entries (fun p : JointParams => galeM e p.1 p.2) p₀
    (fun j i => contDiffAt_galeM_entryJ e p₀ hP j i)).continuousAt.eventually_ne hM

/-- The regular set of joint parameters. -/
def regularSet : Set JointParams :=
  {p | (blockP e p.1 p.2).det ≠ 0 ∧ (galeM e p.1 p.2).det ≠ 0}

theorem isOpen_regularSet : IsOpen (regularSet e) := by
  rw [isOpen_iff_eventually]
  rintro p₀ ⟨hP, hM⟩
  filter_upwards [eventually_det_blockP_ne e p₀ hP, eventually_det_galeM_ne e p₀ hP hM] with p h1 h2
  exact ⟨h1, h2⟩

/-- The regular part of the Schur zero locus, as an open subset of the locus. -/
def regularOpens : TopologicalSpace.Opens (schurZeroLocus e) :=
  ⟨Subtype.val ⁻¹' regularSet e, (isOpen_regularSet e).preimage continuous_subtype_val⟩

theorem mem_regularOpens_iff (p : schurZeroLocus e) :
    p ∈ regularOpens e ↔ (blockP e p.1.1 p.1.2).det ≠ 0 ∧ (galeM e p.1.1 p.1.2).det ≠ 0 :=
  Iff.rfl

/-- Every point of the regular part is a regular zero. -/
theorem regularOpens_regular (p : regularOpens e) : RegularZero e p.1.1 :=
  ⟨p.1.2, p.2.1, p.2.2⟩

/-- Any open region inside the regular part has only regular points. -/
theorem regular_of_le_regularOpens (Ω : TopologicalSpace.Opens (schurZeroLocus e))
    (hΩ : Ω ≤ regularOpens e) (p : Ω) : RegularZero e p.1.1 :=
  ⟨p.1.2, (hΩ p.2).1, (hΩ p.2).2⟩

/-- A regular zero makes the regular part nonempty. -/
theorem nonempty_regularOpens (x : OctVertex → ℝ) (A : OppositeParams)
    (hP : (blockP e x A).det ≠ 0) (hM : (galeM e x A).det ≠ 0) (h0 : schurVec e x A = 0) :
    Nonempty (regularOpens e) :=
  ⟨⟨⟨(x, A), h0⟩, hP, hM⟩⟩

end regularOpen

end

end Packing.Octahedron
