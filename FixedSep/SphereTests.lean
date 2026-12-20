import FixedSep.Sphere
import FixedSep.Tests

/-!
# Validation tests for the uniformizer target

Lean controls 1–5 of the G1 spec `notes/g1-specs/2026-10-18-fixedsep-sphere.md`, §3, for `FixedSep/Sphere.lean`: the
residue clause holds for a simple pole of residue one and fails for residue two and for a double pole;
`finrank ℝ ℂ + 1 = card (Fin 3)`, the dimension count of the stereographic step; `UniformizerTarget` gives the
octahedron's flat surface a homeomorphism to the sphere (an implication; the satisfiability evidence is the
tetrahedron of the checker, and `uniformizerTarget` of C0.6). The numerical checks are
`notes/g1-specs/checks/sphere_spec_check_v2.py`, with the argument-principle count and the independent controls for
the pole and the finite part (§7, fixes 2 and 3).
-/

set_option autoImplicit false

open scoped Topology
open Filter

namespace FixedSep.SphereTests

open FixedSep FixedSep.Tests

/-- Control 1: a simple pole of residue one meets the residue clause. -/
theorem tendsto_residue_one : Tendsto (fun ζ : ℂ => ζ * ζ⁻¹) (𝓝[≠] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  exact (mul_inv_cancel₀ hζ).symm

/-- Control 2: residue two fails the residue clause. -/
theorem not_tendsto_residue_two : ¬ Tendsto (fun ζ : ℂ => ζ * (2 * ζ⁻¹)) (𝓝[≠] 0) (𝓝 1) := by
  intro h
  have h2 : Tendsto (fun ζ : ℂ => ζ * (2 * ζ⁻¹)) (𝓝[≠] 0) (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [mul_left_comm, mul_inv_cancel₀ hζ, mul_one]
  have := tendsto_nhds_unique h h2
  norm_num at this

/-- Control 3: a double pole fails the residue clause. -/
theorem not_tendsto_double_pole : ¬ Tendsto (fun ζ : ℂ => ζ * ζ⁻¹ ^ 2) (𝓝[≠] 0) (𝓝 1) := by
  intro h
  have h1 : Tendsto (fun ζ : ℂ => ζ⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    field_simp
  have h2 : Tendsto (fun ζ : ℂ => ζ) (𝓝[≠] 0) (𝓝 1) := by
    have := h1.inv₀ one_ne_zero
    simpa using this
  have h0 : Tendsto (fun ζ : ℂ => ζ) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have := tendsto_nhds_unique h2 h0
  norm_num at this

/-- Control 4: the dimension count of the stereographic step. -/
theorem finrank_add_one : Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3) := by
  simp [Complex.finrank_real_complex]

/-- Control 5: the target gives the octahedron's flat surface a homeomorphism to the sphere. -/
theorem octa_sphere_of_uniformizer (hU : UniformizerTarget) :
    Nonempty (octa.FlatPt ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  flatSphere_of_uniformizer hU octa octa_isPrimeSixNet

end FixedSep.SphereTests
