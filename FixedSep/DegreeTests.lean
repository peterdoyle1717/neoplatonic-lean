import FixedSep.Degree
import FixedSep.Conjugate

/-!
# Validation tests for degree one

Lean controls 1–5 of §3 of the G1 spec
`notes/g1-specs/2026-10-18-fixedsep-degree.md` (APPROVE WITH FIXES; the fixes in its §7),
for `FixedSep/LocalDegree.lean` and `FixedSep/Degree.lean`: `z ↦ z²` is in the second alternative of
`injOn_or_two_preimages`; a constant meets neither alternative, so "not locally constant" is needed; `ζ⁻¹` is not
analytic at `0`, so `IsSimplePole` forces a pole; `2 f` is not a simple pole of residue one when `f` is;
`IsSimplePole` holds for some `f` at every vertex of every prime 6-net. The numerical checks are
`notes/g1-specs/checks/degree_spec_check_v2.py`, with the argument-principle count, the negative model for
`PreconnectedSpace` and the controls of the failure modes (§7, fixes 1–3).
-/

section DegreeTests

set_option autoImplicit false

open Complex Metric Set Filter Topology
open scoped Real

namespace FixedSep.DegreeTests

open FixedSep Net

/-! ## 1. The two alternatives of `injOn_or_two_preimages` -/

/-- `z ↦ z ^ 2` is injective on no neighbourhood of `0`, so it is in the second alternative. -/
theorem sq_not_injOn : ∀ U ∈ 𝓝 (0 : ℂ), ¬ InjOn (fun z : ℂ => z ^ 2) U := by
  intro U hU hinj
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have h1 : ((ε / 2 : ℝ) : ℂ) ∈ U := hball (by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith)
  have h2 : -((ε / 2 : ℝ) : ℂ) ∈ U := hball (by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith)
  have he := hinj h1 h2 (by simp only [neg_sq])
  have : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination he / 2
  rw [Complex.ofReal_eq_zero] at this
  linarith

theorem sq_two_preimages :
    ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ w in 𝓝[≠] ((fun z : ℂ => z ^ 2) 0),
      ∃ z₁ ∈ U, ∃ z₂ ∈ U, z₁ ≠ z₂ ∧ z₁ ^ 2 = w ∧ z₂ ^ 2 = w := by
  have han : AnalyticAt ℂ (fun z : ℂ => z ^ 2) 0 := analyticAt_id.pow 2
  have hnc : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), (fun z : ℂ => z ^ 2) z = (fun z : ℂ => z ^ 2) 0 := by
    intro h
    obtain ⟨U, hU, hc⟩ := h.exists_mem
    exact sq_not_injOn U hU fun x hx y hy _ => by
      have hx' := hc x hx
      have hy' := hc y hy
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_eq_zero_iff] at hx' hy'
      rw [hx', hy']
  rcases injOn_or_two_preimages han hnc with ⟨U, hU, hinj⟩ | h
  · exact absurd hinj (sq_not_injOn U hU)
  · exact h

/-- The hypothesis that `F` is not constant near `z₀` is needed: a constant has neither
alternative. -/
theorem const_neither (c : ℂ) :
    ¬ ((∃ U ∈ 𝓝 (0 : ℂ), InjOn (fun _ : ℂ => c) U) ∨
      ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ w in 𝓝[≠] ((fun _ : ℂ => c) 0),
        ∃ z₁ ∈ U, ∃ z₂ ∈ U, z₁ ≠ z₂ ∧ (fun _ : ℂ => c) z₁ = w ∧ (fun _ : ℂ => c) z₂ = w) := by
  rintro (⟨U, hU, hinj⟩ | h)
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    have h1 : ((ε / 2 : ℝ) : ℂ) ∈ U := hball (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith)
    have he := hinj h1 (hball (mem_ball_self hε)) rfl
    rw [Complex.ofReal_eq_zero] at he
    linarith
  · have hfr := (h univ univ_mem).and self_mem_nhdsWithin
    obtain ⟨w, ⟨_, _, _, _, _, hw, _⟩, hwc⟩ := hfr.exists
    exact hwc hw.symm

/-! ## 2. `IsSimplePole` -/

variable {N : Net} [hF : Fact N.IsTriSurface]

/-- `1/ζ` is not analytic at `0`. -/
theorem not_analyticAt_inv : ¬ AnalyticAt ℂ (fun ζ : ℂ => ζ⁻¹) 0 := by
  intro h
  have ht : Tendsto (fun ζ : ℂ => ζ * ζ⁻¹) (𝓝[≠] 0) (𝓝 (0 * (0 : ℂ)⁻¹)) :=
    ((continuous_id.tendsto 0).mul h.continuousAt).mono_left nhdsWithin_le_nhds
  have ht' : Tendsto (fun ζ : ℂ => ζ * ζ⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ (hζ : ζ ≠ 0)
    rw [mul_inv_cancel₀ hζ]
  have e := tendsto_nhds_unique ht' ht
  rw [zero_mul] at e
  exact one_ne_zero e

/-- `IsSimplePole` fixes the residue: twice a function with a simple pole of residue `1` does not
have one. -/
theorem isSimplePole_two_mul {v : Fin N.V} {f : N.FlatPt → ℂ} (hS : IsSimplePole v f) :
    ¬ IsSimplePole v (fun x => 2 * f x) := by
  intro h2
  apply not_analyticAt_inv
  refine (h2.2.sub ((analyticAt_const (v := (2 : ℂ))).mul hS.2)).congr (Eventually.of_forall fun ζ => ?_)
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

/-- The hypotheses of `exists_isUniformizer` hold for some function on every prime 6-net, at every
vertex (C0.4 and C0.5). -/
theorem exists_isSimplePole (hP : N.IsPrimeSixNet) (v : Fin N.V) :
    ∃ f : N.FlatPt → ℂ, IsSimplePole v f := by
  haveI := pathConnectedSpace_flatPt hP
  obtain ⟨-, hC, -, hE, -⟩ := isPrimeSixNet_parts hP
  have hR : 0 < (√3 / 2) ^ N.coneExp v := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨U, μ, hμ, hU, hsing⟩ := exists_dipole (v := v) (r := (√3 / 2) ^ N.coneExp v / 4)
    (R := (√3 / 2) ^ N.coneExp v / 2) (by positivity) (by linarith) (by linarith)
  obtain ⟨Z, -, hZ, hZv⟩ := exists_conjugate hC hE hU hsing
  refine ⟨fun x => Z x / μ, fun w x hx hxp => (hZ w x hx hxp).div analyticAt_const hμ, ?_⟩
  refine (hZv.div analyticAt_const hμ).congr (Eventually.of_forall fun ζ => ?_)
  rw [Pi.div_apply, sub_div, mul_div_cancel_left₀ _ hμ]

end FixedSep.DegreeTests

end DegreeTests
