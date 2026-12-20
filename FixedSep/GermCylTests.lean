import FixedSep.Germ
import FixedSep.Cyl
import FixedSep.BieberTests

/-!
# Validation tests for the germ at a point, the hub and long cylinders

Lean controls 1–4 of §3 of the G1 spec
`notes/g1-specs/2026-10-18-fixedsep-germcyl.md` (APPROVE WITH FIXES; the fixes in its §7),
for `FixedSep/Germ.lean` and `FixedSep/Cyl.lean`: the Koebe function attains `‖β‖ = 2/r` and `z + 3z²` exceeds it;
`σ⁻¹ + σ` attains the hub bound at `n = 1` and the non-injective `σ⁻¹ + 2σ` exceeds it; `q(z) = exp(2πiz/ℓ)` satisfies
the hypotheses of `long_cylinder` and its conclusion with `ε = 1`, `Λ = 0`; `exp(4πiz/ℓ)`, periodic but not injective
modulo `ℓ`, violates the conclusion when `H ≥ 4ℓ`. The audit's further controls are in `FixedSep/GermCylFix.lean`; the
numerical checks are `notes/g1-specs/checks/germcyl_spec_check_v2.py`.
-/

section GermCylTests

set_option autoImplicit false

open Complex Metric Set Filter Topology
open scoped Real

namespace FixedSep.GermCylTests

open FixedSep.Bieber FixedSep.BieberTests FixedSep.Germ FixedSep.Cyl

/-! ## 1. (U3): the Koebe function attains `‖β‖ = 2/r`; `z + 3z²` exceeds it -/

theorem koebeFn_germCoeff : germCoeff koebeFn 0 = 2 := by
  rw [germCoeff, koebeFn_iteratedDeriv_two, koebeFn_deriv_zero]
  norm_num

/-- `norm_germCoeff_le` applies to the Koebe function on the unit disc ... -/
theorem koebeFn_germCoeff_le : ‖germCoeff koebeFn 0‖ ≤ 2 / 1 :=
  norm_germCoeff_le one_pos koebeFn_differentiableOn koebeFn_injOn

/-- ... with equality. -/
theorem koebeFn_germCoeff_eq : ‖germCoeff koebeFn 0‖ = 2 / 1 := by
  rw [koebeFn_germCoeff]
  norm_num

/-- Without injectivity the bound fails: `z + 3z²` (not injective, `quad_not_injOn`) has `β = 3`. -/
theorem quad_germCoeff_fails : 2 / 1 < ‖germCoeff (fun z : ℂ => z + 3 * z * z) 0‖ := by
  rw [germCoeff, quad_iteratedDeriv_two, quad_normalized.2]
  norm_num

/-! ## 2. (U4): `σ⁻¹ + σ` attains the bound at `n = 1`; `σ⁻¹ + 2σ` is not injective and exceeds it -/

theorem hub_joukowski_injOn : InjOn (fun σ : ℂ => σ⁻¹ + σ) (ball 0 1 \ {0}) := by
  intro a ha b hb hab
  have ha0 : a ≠ 0 := ha.2
  have hb0 : b ≠ 0 := hb.2
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ha.1
  have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.1 hb.1
  have hab' : a⁻¹ + a = b⁻¹ + b := hab
  have e1 : a * b * (a⁻¹ + a) = b + a * a * b := by
    calc a * b * (a⁻¹ + a) = b * (a * a⁻¹) + a * a * b := by ring
      _ = b + a * a * b := by rw [mul_inv_cancel₀ ha0, mul_one]
  have e2 : a * b * (b⁻¹ + b) = a + a * b * b := by
    calc a * b * (b⁻¹ + b) = a * (b * b⁻¹) + a * b * b := by ring
      _ = a + a * b * b := by rw [mul_inv_cancel₀ hb0, mul_one]
  have e : b + a * a * b = a + a * b * b := by rw [← e1, ← e2, hab']
  have h : (a - b) * (a * b - 1) = 0 := by linear_combination e
  rcases mul_eq_zero.1 h with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have h1 : ‖a * b‖ = 1 := by rw [sub_eq_zero.1 h, norm_one]
    rw [norm_mul] at h1
    nlinarith [norm_nonneg a, norm_nonneg b]

/-- `hub_coeff_le` applies to `g σ = σ` on the unit disc ... -/
theorem hub_id_coeff_le :
    ‖iteratedDeriv 1 (fun σ : ℂ => σ) 0 / (Nat.factorial 1 : ℂ)‖ ≤
      1 / ((1 : ℝ) ^ (1 + 1) * Real.sqrt ((1 : ℕ) : ℝ)) :=
  hub_coeff_le one_pos differentiableOn_id hub_joukowski_injOn le_rfl

/-- ... with equality. -/
theorem hub_id_coeff_eq :
    ‖iteratedDeriv 1 (fun σ : ℂ => σ) 0 / (Nat.factorial 1 : ℂ)‖ =
      1 / ((1 : ℝ) ^ (1 + 1) * Real.sqrt ((1 : ℕ) : ℝ)) := by
  rw [iteratedDeriv_one, (hasDerivAt_id' (x := (0 : ℂ))).deriv]
  simp

/-- `σ⁻¹ + 2σ` takes the same value at `3/5` and `5/6`. -/
theorem hub_two_not_injOn : ¬ InjOn (fun σ : ℂ => σ⁻¹ + 2 * σ) (ball 0 1 \ {0}) := by
  intro h
  have h1 : (3 / 5 : ℂ) ∈ ball (0 : ℂ) 1 \ {0} := by
    refine ⟨?_, by norm_num⟩
    rw [mem_ball_zero_iff, norm_div]
    norm_num
  have h2 : (5 / 6 : ℂ) ∈ ball (0 : ℂ) 1 \ {0} := by
    refine ⟨?_, by norm_num⟩
    rw [mem_ball_zero_iff, norm_div]
    norm_num
  have h3 : (fun σ : ℂ => σ⁻¹ + 2 * σ) (3 / 5) = (fun σ : ℂ => σ⁻¹ + 2 * σ) (5 / 6) := by
    show (3 / 5 : ℂ)⁻¹ + 2 * (3 / 5) = (5 / 6 : ℂ)⁻¹ + 2 * (5 / 6)
    norm_num
  have h4 := h h1 h2 h3
  norm_num at h4

/-- Its coefficient `2` exceeds the bound `1` of `hub_coeff_le`. -/
theorem hub_two_coeff_fails :
    1 / ((1 : ℝ) ^ (1 + 1) * Real.sqrt ((1 : ℕ) : ℝ)) <
      ‖iteratedDeriv 1 (fun σ : ℂ => 2 * σ) 0 / (Nat.factorial 1 : ℂ)‖ := by
  rw [iteratedDeriv_one, ((hasDerivAt_id' (x := (0 : ℂ))).const_mul (2 : ℂ)).deriv]
  norm_num

/-! ## 3. (U5): `q(z) = exp(2πiz/ℓ)` satisfies the hypotheses of `long_cylinder`, and its conclusion with
`ε = 1`, `Λ = 0` -/

theorem qmap_inj_mod {ℓ : ℝ} (hℓ : 0 < ℓ) (z₁ z₂ : ℂ) (h : qmap ℓ z₁ = qmap ℓ z₂) :
    ∃ n : ℤ, z₁ - z₂ = n * ℓ := by
  rw [qmap, qmap, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have hℓ' : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ.ne'
  have hc : (2 * π * I : ℂ) / ℓ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero) hℓ'
  have e : (2 * π * I : ℂ) / ℓ * (n * ℓ) = n * (2 * π * I) := by
    rw [div_mul_eq_mul_div, div_eq_iff hℓ']
    ring
  have key : (2 * π * I : ℂ) / ℓ * (z₁ - z₂ - n * ℓ) = 0 := by linear_combination hn - e
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h hc
  · exact sub_eq_zero.1 (by linear_combination h)

theorem qmap_hyps {ℓ : ℝ} (hℓ : 0 < ℓ) (H : ℝ) :
    DifferentiableOn ℂ (qmap ℓ) (strip H) ∧ (∀ z ∈ strip H, qmap ℓ (z + ℓ) = qmap ℓ z) ∧
      ∀ z₁ ∈ strip H, ∀ z₂ ∈ strip H, qmap ℓ z₁ = qmap ℓ z₂ → ∃ n : ℤ, z₁ - z₂ = n * ℓ :=
  ⟨fun z _ => (hasDerivAt_qmap ℓ z).differentiableAt.differentiableWithinAt,
    fun z _ => qmap_add_period hℓ.ne' z, fun z₁ _ z₂ _ h => qmap_inj_mod hℓ z₁ z₂ h⟩

theorem qmap_conclusion {ℓ : ℝ} (hℓ : 0 < ℓ) (z : ℂ) :
    deriv (qmap ℓ) z = exp (log (2 * π * I / ℓ) + 2 * π * I * ((1 : ℤ) : ℂ) * z / ℓ + 0) := by
  have hℓ' : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ.ne'
  have hc : (2 * π * I : ℂ) / ℓ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero) hℓ'
  rw [(hasDerivAt_qmap ℓ z).deriv, add_zero, exp_add, exp_log hc, qmap, Int.cast_one, mul_one]

/-! ## 4. (U5) needs injectivity modulo `ℓ`: `exp(4πiz/ℓ) = q_{ℓ/2}(z)` has period `ℓ`, is not injective modulo
`ℓ`, and violates the conclusion of `long_cylinder` when `H ≥ 4ℓ` -/

theorem qmap_half_add_period {ℓ : ℝ} (hℓ : 0 < ℓ) (z : ℂ) : qmap (ℓ / 2) (z + ℓ) = qmap (ℓ / 2) z := by
  have hne : ℓ / 2 ≠ 0 := by positivity
  have e : z + (ℓ : ℂ) = (z + ((ℓ / 2 : ℝ) : ℂ)) + ((ℓ / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, qmap_add_period hne, qmap_add_period hne]

theorem qmap_half_not_inj_mod {ℓ H : ℝ} (hℓ : 0 < ℓ) (hH : 0 < H) :
    ¬ ∀ z₁ ∈ strip H, ∀ z₂ ∈ strip H, qmap (ℓ / 2) z₁ = qmap (ℓ / 2) z₂ → ∃ n : ℤ, z₁ - z₂ = n * ℓ := by
  intro h
  have hw : ((H / 2 : ℝ) : ℂ) * I ∈ strip H := by
    rw [mem_strip]
    simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, mul_one, add_zero]
    constructor <;> linarith
  have hw' : ((H / 2 : ℝ) : ℂ) * I + ((ℓ / 2 : ℝ) : ℂ) ∈ strip H := add_real_mem_strip hw _
  obtain ⟨n, hn⟩ := h _ hw' _ hw (qmap_add_period (by positivity) _)
  have h1 : ((ℓ / 2 : ℝ) : ℂ) = n * ℓ := by rw [← hn]; ring
  have h2 : ℓ / 2 = n * ℓ := by exact_mod_cast h1
  have h3 : ((2 * n - 1 : ℤ) : ℝ) * ℓ = 0 := by push_cast; linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · have h5 : (2 * n - 1 : ℤ) = 0 := by exact_mod_cast h4
    omega
  · exact hℓ.ne' h4

theorem norm_two_pi_I_mul_sub_ge {k ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    π ≤ ‖(k : ℂ) * (2 * π * I) - π * I * ε‖ := by
  have e : (k : ℂ) * (2 * π * I) - π * I * ε = ((2 * k - ε : ℤ) : ℂ) * (π * I) := by push_cast; ring
  have hm : (2 * k - ε : ℤ) ≠ 0 := by omega
  have hm1 : (1 : ℝ) ≤ |((2 * k - ε : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |2 * k - ε| := Int.one_le_abs hm
    exact_mod_cast this
  rw [e, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, norm_I, mul_one, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_pos]

theorem exp_neg_four_pi_le : Real.exp (-(4 * π)) ≤ 1 / 160000 := by
  have h3 := exp_three_ge
  have h12 : Real.exp 12 = Real.exp 3 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h12' : (160000 : ℝ) ≤ Real.exp 12 := by
    rw [h12]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) h3 4]
  have hle : Real.exp (-(4 * π)) ≤ Real.exp (-12) := Real.exp_le_exp.2 (by linarith [Real.pi_gt_three])
  have hinv : Real.exp (-12) = (Real.exp 12)⁻¹ := Real.exp_neg 12
  rw [hinv] at hle
  calc Real.exp (-(4 * π)) ≤ (Real.exp 12)⁻¹ := hle
    _ ≤ (160000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h12'
    _ = 1 / 160000 := by norm_num

theorem qmap_half_conclusion_fails {ℓ H : ℝ} (hℓ : 0 < ℓ) (hH : 4 * ℓ ≤ H) :
    ¬ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ lam₀ : ℂ, ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ (strip H) ∧
      (∀ z ∈ strip H, deriv (qmap (ℓ / 2)) z = exp (lam₀ + 2 * π * I * ε * z / ℓ + Λ z)) ∧
      (∀ z : ℂ, ℓ ≤ z.im → z.im ≤ H - ℓ → ‖Λ z‖ + ℓ * ‖deriv Λ z‖ ≤ 269 * cylEta ℓ H z.im) := by
  rintro ⟨ε, hε, lam₀, Λ, -, hZ, hΛ⟩
  set w : ℂ := ((H / 2 : ℝ) : ℂ) * I with hw_def
  have hwim : w.im = H / 2 := by simp [hw_def]
  have hw : w ∈ strip H := by
    rw [mem_strip, hwim]
    constructor <;> linarith
  set w' : ℂ := w + ((ℓ / 2 : ℝ) : ℂ) with hw'_def
  have hw'im : w'.im = H / 2 := by simp [hw'_def, hwim]
  have hw' : w' ∈ strip H := add_real_mem_strip hw _
  have hd : deriv (qmap (ℓ / 2)) w' = deriv (qmap (ℓ / 2)) w := by
    rw [(hasDerivAt_qmap _ w').deriv, (hasDerivAt_qmap _ w).deriv, hw'_def,
      qmap_add_period (by positivity : ℓ / 2 ≠ 0)]
  rw [hZ w' hw', hZ w hw, Complex.exp_eq_exp_iff_exists_int] at hd
  obtain ⟨k, hk⟩ := hd
  have hℓ' : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ.ne'
  have hshift : 2 * π * I * (ε : ℂ) * w' / ℓ = 2 * π * I * ε * w / ℓ + π * I * ε := by
    rw [hw'_def]
    push_cast
    field_simp
  have hdiff : Λ w' - Λ w = (k : ℂ) * (2 * π * I) - π * I * ε := by
    rw [hshift] at hk
    linear_combination hk
  have hb1 : ‖Λ w'‖ ≤ 269 * cylEta ℓ H (H / 2) := by
    have := hΛ w' (by rw [hw'im]; linarith) (by rw [hw'im]; linarith)
    rw [hw'im] at this
    nlinarith [norm_nonneg (deriv Λ w'), hℓ.le]
  have hb2 : ‖Λ w‖ ≤ 269 * cylEta ℓ H (H / 2) := by
    have := hΛ w (by rw [hwim]; linarith) (by rw [hwim]; linarith)
    rw [hwim] at this
    nlinarith [norm_nonneg (deriv Λ w), hℓ.le]
  have heta : cylEta ℓ H (H / 2) ≤ 2 / 160000 := by
    have hle : -2 * π * (H / 2) / ℓ ≤ -(4 * π) := by
      rw [div_le_iff₀ hℓ]
      nlinarith [Real.pi_pos]
    have hle' : -2 * π * (H - H / 2) / ℓ ≤ -(4 * π) := by
      rw [div_le_iff₀ hℓ]
      nlinarith [Real.pi_pos]
    have h4 := exp_neg_four_pi_le
    unfold cylEta
    have := Real.exp_le_exp.2 hle
    have := Real.exp_le_exp.2 hle'
    linarith
  have hlow := norm_two_pi_I_mul_sub_ge (k := k) hε
  rw [← hdiff] at hlow
  have hup : ‖Λ w' - Λ w‖ ≤ ‖Λ w'‖ + ‖Λ w‖ := norm_sub_le _ _
  nlinarith [Real.pi_gt_three]

end FixedSep.GermCylTests

end GermCylTests
