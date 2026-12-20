import FixedSep.Area

/-!
# Validation tests for the area theorem

Lean controls 1–4 of §3 of the G1 spec
`notes/g1-specs/2026-10-18-fixedsep-area.md` (APPROVE WITH FIXES; the fixes in its §7),
for `FixedSep/Area.lean`: Joukowski's `w + 1/w` is injective on `|w| > 1` with area sum exactly `1` (the hypothesis is
satisfiable and the bound sharp); `w + 2/w` is not injective there and the conclusion fails for it (injectivity cannot
be dropped); `w + 2/w` is injective on `|w| > 2` (the hypothesis needs all of `|w| > 1`); and the algebra behind these.
The numerical checks are `notes/g1-specs/checks/area_spec_check_v2.py`, with the controls for `R ≥ 2`, for the
containment without injectivity, and for `F(0) ≠ 0` (§7, fixes 1–3).
-/

section AreaTests

set_option autoImplicit false

open Complex Metric Set Filter Topology
open scoped Real

namespace FixedSep.AreaTests

open FixedSep.Area

/-- `w + c/w = w' + c/w'` with `w ≠ w'` forces `w w' = c`. -/
theorem mul_eq_of_add_inv {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a + c * a⁻¹ = b + c * b⁻¹) :
    a = b ∨ a * b = c := by
  have e : (a - b) * (a * b - c) = 0 := by
    have h' : a * b * (a + c * a⁻¹) = a * b * (b + c * b⁻¹) := by rw [h]
    have e1 : a * b * (a + c * a⁻¹) = a ^ 2 * b + c * b := by field_simp
    have e2 : a * b * (b + c * b⁻¹) = a * b ^ 2 + c * a := by field_simp
    rw [e1, e2] at h'
    linear_combination h'
  rcases mul_eq_zero.1 e with e | e
  · exact Or.inl (sub_eq_zero.1 e)
  · exact Or.inr (sub_eq_zero.1 e)

/-! ## 1. The bound is attained: the Joukowski map `w + 1/w` -/

theorem joukowski_injOn : InjOn (fun w : ℂ => w + (fun u : ℂ => u) w⁻¹) {w | 1 < ‖w‖} := by
  intro a ha b hb h
  have ha' : 1 < ‖a‖ := ha
  have hb' : 1 < ‖b‖ := hb
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha'
  have hb0 : b ≠ 0 := by rintro rfl; norm_num at hb'
  rcases mul_eq_of_add_inv (c := 1) ha0 hb0 (by simpa using h) with e | e
  · exact e
  · exfalso
    have h1 : ‖a * b‖ = 1 := by rw [e, norm_one]
    rw [norm_mul] at h1
    nlinarith

/-- The area theorem for `w + 1/w` gives `∑ n |b n|² ≤ 1`, and the sum is at least `1`. -/
theorem joukowski_sum :
    ∑' n : ℕ, (n : ℝ) * ‖iteratedDeriv n (fun u : ℂ => u) 0 / n.factorial‖ ^ 2 = 1 := by
  obtain ⟨hs, hle⟩ := area_theorem (F := fun u : ℂ => u)
    (differentiable_id : Differentiable ℂ (fun u : ℂ => u)).differentiableOn joukowski_injOn
  have h1 := hs.le_tsum 1 (fun j _ => by positivity)
  have h2 : ((1 : ℕ) : ℝ) * ‖iteratedDeriv 1 (fun u : ℂ => u) 0 / (Nat.factorial 1 : ℕ)‖ ^ 2 = 1 := by
    simp [iteratedDeriv_one]
  linarith

/-! ## 2. Injectivity is needed: `w + 2/w` -/

/-- `w + 2/w` takes the value `43/15` at `6/5` and at `5/3`, both outside the unit circle. -/
theorem not_injOn_two : ¬ InjOn (fun w : ℂ => w + (fun u : ℂ => 2 * u) w⁻¹) {w | 1 < ‖w‖} := by
  intro h
  have h1 : ((6 / 5 : ℝ) : ℂ) ∈ {w : ℂ | 1 < ‖w‖} := by
    show 1 < ‖((6 / 5 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
  have h2 : ((5 / 3 : ℝ) : ℂ) ∈ {w : ℂ | 1 < ‖w‖} := by
    show 1 < ‖((5 / 3 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
  have := h h1 h2 (by push_cast; norm_num)
  have := congrArg Complex.re this
  norm_num at this

/-- For `F u = 2u` the conclusion of the area theorem fails: the term `n = 1` alone is `4`. -/
theorem not_area_two :
    ¬ ((Summable fun n : ℕ => (n : ℝ) * ‖iteratedDeriv n (fun u : ℂ => 2 * u) 0 / n.factorial‖ ^ 2) ∧
      ∑' n : ℕ, (n : ℝ) * ‖iteratedDeriv n (fun u : ℂ => 2 * u) 0 / n.factorial‖ ^ 2 ≤ 1) := by
  rintro ⟨hs, hle⟩
  have h1 := hs.le_tsum 1 (fun j _ => by positivity)
  have h2 : ((1 : ℕ) : ℝ) * ‖iteratedDeriv 1 (fun u : ℂ => 2 * u) 0 / (Nat.factorial 1 : ℕ)‖ ^ 2 = 4 := by
    have hd : deriv (fun u : ℂ => 2 * u) 0 = 2 := by
      simpa using ((hasDerivAt_id (0:ℂ)).const_mul (2:ℂ)).deriv
    simp [iteratedDeriv_one, hd]; norm_num
  linarith

/-! ## 3. The domain `|w| > 1` cannot be shrunk: `w + 2/w` is injective on `|w| > 2` -/

theorem injOn_two_gt_two : InjOn (fun w : ℂ => w + (fun u : ℂ => 2 * u) w⁻¹) {w | 2 < ‖w‖} := by
  intro a ha b hb h
  have ha' : 2 < ‖a‖ := ha
  have hb' : 2 < ‖b‖ := hb
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha'
  have hb0 : b ≠ 0 := by rintro rfl; norm_num at hb'
  rcases mul_eq_of_add_inv (c := 2) ha0 hb0 (by simpa using h) with e | e
  · exact e
  · exfalso
    have h1 : ‖a * b‖ = 2 := by rw [e]; norm_num
    rw [norm_mul] at h1
    nlinarith

end FixedSep.AreaTests

end AreaTests
