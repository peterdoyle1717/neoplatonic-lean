import FixedSep.Disc

/-!
# Validation tests for potential theory on a disc

Lean controls 1–5 of the G1 spec `notes/g1-specs/2026-10-18-fixedsep-disc.md`, §3, for `FixedSep/Disc.lean`:
uniqueness applied to `re`, constants, the harmonic extension of `‖z‖²` (not `‖w‖²`), the unnormalized kernel
integral `2π`, and C0.4's contraction constant. The numerical checks, with the continuous exact oscillation control of
G1 fix 1, are `notes/g1-specs/checks/disc_spec_check_v2.py`.
-/

set_option autoImplicit false

open Complex Metric Real Set Filter Topology InnerProductSpace

namespace FixedSep.DiscTests

open FixedSep

/-- Control 1: the solution with data `re` is `re` (uniqueness applied to a harmonic function). -/
theorem dirichletDisc_re {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    dirichletDisc 0 1 (fun z => z.re) w = w.re := by
  have hu : HarmonicContOnCl (fun z : ℂ => z.re) (ball 0 1) :=
    ⟨fun x _ => (analyticAt_id (𝕜 := ℂ) (z := x)).harmonicAt_re, continuous_re.continuousOn⟩
  exact (eqOn_dirichletDisc hu (fun _ _ => rfl) hw).symm

/-- Control 2: constants are reproduced (mass one). -/
theorem poissonInt_const {c w : ℂ} {R a : ℝ} (hw : w ∈ ball c R) : poissonInt c R (fun _ => a) w = a :=
  poissonInt_eq_of_harmonicContOnCl harmonicContOnCl_const hw (fun _ _ => rfl)

/-- Control 3: the data `‖z‖²` equal `1` on the unit circle, so the solution is the constant `1`, not `‖w‖²`. -/
theorem dirichletDisc_normSq_zero : dirichletDisc 0 1 (fun z : ℂ => ‖z‖ ^ 2) 0 = 1 := by
  have hug : EqOn (fun _ : ℂ => (1 : ℝ)) (fun z : ℂ => ‖z‖ ^ 2) (sphere 0 1) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    simp [hz]
  exact (eqOn_dirichletDisc harmonicContOnCl_const hug (mem_closedBall_self zero_le_one)).symm

theorem dirichletDisc_normSq_zero_ne : dirichletDisc 0 1 (fun z : ℂ => ‖z‖ ^ 2) 0 ≠ ‖(0 : ℂ)‖ ^ 2 := by
  rw [dirichletDisc_normSq_zero]
  simp

/-- Control 4: without the normalization the kernel integrates to `2π`, not `1`. -/
theorem integral_poissonKernel_zero :
    ∫ θ in (0 : ℝ)..(2 * π), poissonKernel 0 0 (circleMap 0 1 θ) = 2 * π := by
  have h : ∀ θ : ℝ, poissonKernel 0 0 (circleMap 0 1 θ) = 1 := fun θ => by
    simp [poissonKernel_def, norm_circleMap_zero]
  simp only [h, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- Control 5: C0.4's contraction constant is below one. -/
theorem contraction_lt_one {r R : ℝ} (hr : 0 < r) (hrR : r < R) : 2 * r / (R + r) < 1 := by
  rw [div_lt_one (by linarith)]
  linarith

end FixedSep.DiscTests
