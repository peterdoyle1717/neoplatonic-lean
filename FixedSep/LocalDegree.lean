import Mathlib

/-!
# The local normal form of a nonconstant analytic function (blueprint node C0.6, plane part)

G1 spec `notes/g1-specs/2026-10-18-fixedsep-degree.md` (APPROVE WITH FIXES; the fixes in its §7).

* `exists_injOn_of_hasStrictDerivAt`: a nonzero strict derivative makes a function injective near the point.
* `exists_pow_normalForm`: an analytic `F` that is not constant near `z₀` is `F z₀ + h ^ n` near `z₀`, with `n ≥ 1`
  and `h (z₀) = 0`, `h′(z₀) ≠ 0`; the root is the local branch `(z − z₀) c (g / g z₀) ^ (1/n)`, `c ^ n = g z₀`,
  principal powers near `1`.
* `injOn_or_two_preimages`: such an `F` is injective near `z₀`, or every value near `F z₀` other than `F z₀` has two
  preimages in every neighbourhood of `z₀`.
-/

section DegreeLocal

set_option autoImplicit false

open Complex Metric Set Filter Topology
open scoped Real

namespace FixedSep

/-- A nonzero strict derivative makes a function injective near the point (inverse function
theorem). -/
theorem exists_injOn_of_hasStrictDerivAt {h : ℂ → ℂ} {c z₀ : ℂ} (hh : HasStrictDerivAt h c z₀)
    (hc : c ≠ 0) : ∃ U ∈ 𝓝 z₀, InjOn h U := by
  refine ⟨_, HasStrictDerivAt.eventually_left_inverse (f := h) (f' := c) (a := z₀) (hf := hh)
    (hf' := hc), fun x hx y hy hxy => ?_⟩
  simp only [mem_setOf_eq] at hx hy
  rw [← hx, ← hy, hxy]

/-- **Local normal form.** An analytic function that is not constant near `z₀` is
`F z₀ + h ^ n` near `z₀`, with `n ≥ 1` and `h` vanishing at `z₀` with a nonzero strict derivative
there. -/
theorem exists_pow_normalForm {F : ℂ → ℂ} {z₀ : ℂ} (hF : AnalyticAt ℂ F z₀)
    (hnc : ¬ ∀ᶠ z in 𝓝 z₀, F z = F z₀) :
    ∃ (n : ℕ) (h : ℂ → ℂ) (c : ℂ), 0 < n ∧ c ≠ 0 ∧ HasStrictDerivAt h c z₀ ∧ h z₀ = 0 ∧
      ∀ᶠ z in 𝓝 z₀, F z = F z₀ + h z ^ n := by
  have hF' : AnalyticAt ℂ (fun z => F z - F z₀) z₀ := hF.sub analyticAt_const
  have hne : ¬ ∀ᶠ z in 𝓝 z₀, F z - F z₀ = 0 := fun h => hnc (h.mono fun z hz => sub_eq_zero.1 hz)
  obtain ⟨n, g, hg, hg0, hfg⟩ := hF'.exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 := hfg.self_of_nhds
      simp only [sub_self, pow_zero, one_smul] at h0
      exact absurd h0.symm hg0
    · exact hn
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (g z₀) hn
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hc
    exact hg0 hc.symm
  set k : ℂ → ℂ := fun z => (g z / g z₀) ^ ((n : ℂ)⁻¹) with hk
  have hkan : AnalyticAt ℂ k z₀ := by
    refine (hg.div analyticAt_const hg0).cpow analyticAt_const ?_
    show g z₀ / g z₀ ∈ slitPlane
    rw [div_self hg0]
    exact one_mem_slitPlane
  have hk0 : k z₀ = 1 := by simp only [hk, div_self hg0, one_cpow]
  set h : ℂ → ℂ := fun z => (z - z₀) * c * k z with hhdef
  have hhan : AnalyticAt ℂ h z₀ :=
    ((analyticAt_id.sub analyticAt_const).mul analyticAt_const).mul hkan
  have hd : HasDerivAt h (1 * c * k z₀ + (z₀ - z₀) * c * deriv k z₀) z₀ :=
    (((hasDerivAt_id' z₀).sub_const z₀).mul_const c).mul hkan.differentiableAt.hasDerivAt
  have hs := hhan.hasStrictDerivAt
  rw [hd.deriv, hk0, sub_self] at hs
  refine ⟨n, h, c, hn, hc0, by simpa using hs, by simp [hhdef], ?_⟩
  filter_upwards [hfg] with z hz
  rw [eq_add_of_sub_eq' hz, smul_eq_mul]
  simp only [hhdef, hk, mul_pow, cpow_nat_inv_pow _ hn.ne', hc]
  field_simp

/-- **Local injectivity or a double value.** Near a point where an analytic function is not
constant, either it is injective, or every nearby value other than `F z₀` is taken twice in any
given neighbourhood of `z₀`. -/
theorem injOn_or_two_preimages {F : ℂ → ℂ} {z₀ : ℂ} (hF : AnalyticAt ℂ F z₀)
    (hnc : ¬ ∀ᶠ z in 𝓝 z₀, F z = F z₀) :
    (∃ U ∈ 𝓝 z₀, InjOn F U) ∨
      ∀ U ∈ 𝓝 z₀, ∀ᶠ w in 𝓝[≠] (F z₀), ∃ z₁ ∈ U, ∃ z₂ ∈ U, z₁ ≠ z₂ ∧ F z₁ = w ∧ F z₂ = w := by
  obtain ⟨n, h, c, hn, hc, hh, hh0, hFh⟩ := exists_pow_normalForm hF hnc
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · right
    intro U hU
    have hU' : h '' (U ∩ {z | F z = F z₀ + h z ^ n}) ∈ 𝓝 (0 : ℂ) := by
      rw [← hh0, ← hh.map_nhds_eq hc]
      exact image_mem_map (inter_mem hU hFh)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU'
    have hεn : 0 < ε ^ n := pow_pos hε n
    have hom := Complex.isPrimitiveRoot_exp n hn.ne'
    set om := exp (2 * π * I / n) with homdef
    have hom1 : om ≠ 1 := hom.ne_one h1
    have homn : ‖om‖ = 1 := hom.norm'_eq_one hn.ne'
    have hompow : om ^ n = 1 := hom.pow_eq_one
    filter_upwards [inter_mem_nhdsWithin ({F z₀}ᶜ : Set ℂ) (Metric.ball_mem_nhds (F z₀) hεn)]
      with w hw
    obtain ⟨hw0, hwb⟩ := hw
    have hw0' : w - F z₀ ≠ 0 := sub_ne_zero.2 hw0
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (w - F z₀) hn
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hr
      exact hw0' hr.symm
    have hrε : ‖r‖ < ε := by
      have hlt : ‖r‖ ^ n < ε ^ n := by
        rw [← norm_pow, hr, ← dist_eq_norm]
        exact hwb
      exact lt_of_pow_lt_pow_left₀ n hε.le hlt
    have hr1 : r ∈ ball (0 : ℂ) ε := mem_ball_zero_iff.2 hrε
    have hr2 : om * r ∈ ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff, norm_mul, homn, one_mul]
      exact hrε
    obtain ⟨z₁, ⟨hz₁U, hz₁F⟩, hz₁⟩ := hball hr1
    obtain ⟨z₂, ⟨hz₂U, hz₂F⟩, hz₂⟩ := hball hr2
    refine ⟨z₁, hz₁U, z₂, hz₂U, fun he => ?_, ?_, ?_⟩
    · rw [he, hz₂] at hz₁
      have : (om - 1) * r = 0 := by linear_combination hz₁
      rcases mul_eq_zero.1 this with h' | h'
      · exact hom1 (sub_eq_zero.1 h')
      · exact hr0 h'
    · have e1 : F z₁ = F z₀ + h z₁ ^ n := hz₁F
      rw [e1, hz₁, hr]
      ring
    · have e2 : F z₂ = F z₀ + h z₂ ^ n := hz₂F
      rw [e2, hz₂, mul_pow, hompow, one_mul, hr]
      ring
  · left
    obtain rfl : n = 1 := by omega
    obtain ⟨U, hU, hinj⟩ := exists_injOn_of_hasStrictDerivAt hh hc
    refine ⟨U ∩ {z | F z = F z₀ + h z ^ 1}, inter_mem hU hFh,
      fun x hx y hy hxy => hinj hx.1 hy.1 ?_⟩
    have hx2 : F x = F z₀ + h x ^ 1 := hx.2
    have hy2 : F y = F z₀ + h y ^ 1 := hy.2
    rw [pow_one] at hx2 hy2
    linear_combination -hx2 + hy2 + hxy

end FixedSep

end DegreeLocal
