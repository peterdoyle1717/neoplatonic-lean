import FixedSep.LatDisc

/-!
# E1b part 4, packet 13: the defect

Step 6's (D) and the sums over `ℤ²` by shells, as `notes/e1-trial/E1B4-PLAN.md` §1–2 sets them out. The weight of
the equilateral lattice is `latW₀ = 2/√3` (the plan's `w₀`), `L₀ = latLap (fun _ _ => latW₀)`,
`ℓ(z) = ¼ log ‖latZ z‖` (`ell`; `ℓ(0) = 0` since `Real.log 0 = 0`), and the defect is `ρ = L₀ℓ + πδ₀` (`rho`).

(D): `latZ (z + e_k) = latZ z + ω^k` and `∏_k (X + ω^k) = X⁶ − 1` (`prod_add_ω_pow`), so
`L₀ℓ(z) = (w₀/4)(6 log ‖z‖ − Σ_k log ‖z + ω^k‖)` (`latLap_ell`). Hence `ρ(0) = π` (`rho_zero`);
`ρ(z) = −(w₀/4) log 6` at `N(z) = 1` (`rho_of_latNorm_eq_one`); `ρ(z) = −(w₀/4) log ‖1 − (latZ z)⁻⁶‖` at
`N(z) ≥ 2` (`rho_of_two_le`), where `‖z‖ ≥ (√3/2) N(z) ≥ √3` (`latNorm_le_norm_latZ`), so
`|ρ(z)| ≤ (27/26)(w₀/4)‖z‖⁻⁶` (`abs_rho_le`); and `ρ(−z) = ρ(z)` (`rho_neg`).

Shells: the shell `N = t` has `6t` points (`card_filter_latNorm_eq`), so `Σ_{D(0, s)} f(N) = f(0) + Σ_{t=1}^s 6t f(t)`
(`sum_latBall_eq`), and a function on `ℤ²` bounded by `h(N)`, with `Σ_{t=1}^s 6t h(t)` bounded, is summable
(`summable_of_abs_le`). With `|ρ(z)| ≤ w₀ N(z)⁻⁶` for `z ≠ 0` (`abs_rho_le_of_ne_zero`), `Σ_z N(z)^k |ρ(z)| < ∞`
for `k ≤ 2` (`summable_rho_mul`); with `|ρ(z)| ≤ (8/13) w₀ N(z)⁻⁶` at `N(z) ≥ 2` (`abs_rho_le_latNorm`), for `s ≥ 1`
`Σ_{N(z) > s} |ρ(z)| ≤ w₀ s⁻⁴` (`tsum_tail_le`), so `|Σ_z ρ(z) − Σ_{D(0, s)} ρ(z)| ≤ w₀ s⁻⁴` (`abs_tsum_rho_sub_le`).
-/

set_option autoImplicit false

namespace FixedSep.LatDefect

noncomputable section

open FixedSep Seam LatDev LatChart LatLift AvgOp LatGreen LatDisc Fin.NatCast
open scoped Real

/-- The weight of the equilateral lattice, `2/√3`: the plan's `w₀`. -/
def latW₀ : ℝ := 2 / √3

theorem latW₀_pos : 0 < latW₀ := by unfold latW₀; positivity

/-- `ℓ(z) = ¼ log ‖z‖`, so `ℓ(0) = 0`. -/
def ell (z : ℤ × ℤ) : ℝ := Real.log ‖latZ z‖ / 4

/-- The defect `ρ = L₀ℓ + πδ₀`, `L₀ = latLap (fun _ _ => latW₀)`. -/
def rho (z : ℤ × ℤ) : ℝ := latLap (fun _ _ => latW₀) ell z + if z = 0 then π else 0

/-- The `−ω^k` are the sixth roots of unity. -/
theorem prod_add_ω_pow (X : ℂ) : ∏ j : Fin 6, (X + ω ^ (j : ℕ)) = X ^ 6 - 1 := by
  have h2 : ω ^ 2 = ω - 1 := ω_sq
  have h3 : ω ^ 3 = -1 := ω_pow_three
  have h4 : ω ^ 4 = -ω := by rw [show ω ^ 4 = ω ^ 3 * ω by ring, h3]; ring
  have h5 : ω ^ 5 = 1 - ω := by rw [show ω ^ 5 = ω ^ 4 * ω by ring, h4]; linear_combination -h2
  rw [Fin.prod_univ_six]
  show (X + ω ^ 0) * (X + ω ^ 1) * (X + ω ^ 2) * (X + ω ^ 3) * (X + ω ^ 4) * (X + ω ^ 5) = X ^ 6 - 1
  rw [h3, h4, h5, h2, pow_zero, pow_one]
  linear_combination (X ^ 2 - 1) * (-2 * X ^ 2 + ω ^ 2 - ω - 1) * h2

/-- `L₀ℓ(z) = (w₀/4)(6 log ‖z‖ − Σ_k log ‖z + ω^k‖)`, at every `z` (`Real.log 0 = 0`). -/
theorem latLap_ell (z : ℤ × ℤ) : latLap (fun _ _ => latW₀) ell z =
    latW₀ / 4 * (6 * Real.log ‖latZ z‖ - ∑ j : Fin 6, Real.log ‖latZ z + ω ^ (j : ℕ)‖) := by
  simp only [latLap, ell, latZ_add, latZ_ustep]
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  ring

theorem norm_latZ_sq_eq (z : ℤ × ℤ) : ‖latZ z‖ ^ 2 = (z.1 : ℝ) ^ 2 + z.1 * z.2 + z.2 ^ 2 :=
  norm_latPt_sq z.1 z.2

/-- `‖z‖ ≤ N(z)`. -/
theorem norm_latZ_le (z : ℤ × ℤ) : ‖latZ z‖ ≤ latNorm z := by
  obtain ⟨h1, h2, h3⟩ := latNorm_ge z
  have key : z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2 ≤ ((latNorm z : ℤ)) ^ 2 := by
    rw [abs_le] at h1 h2 h3
    rcases le_total 0 z.1 with ha | ha <;> rcases le_total 0 z.2 with hb | hb <;>
      rcases le_total 0 (z.1 + z.2) with hc | hc <;> nlinarith
  have key' : (z.1 : ℝ) ^ 2 + z.1 * z.2 + z.2 ^ 2 ≤ (latNorm z : ℝ) ^ 2 := by exact_mod_cast key
  rw [← sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _), norm_latZ_sq_eq]
  exact key'

theorem three_mul_sq_latNorm_le (z : ℤ × ℤ) : 3 * (latNorm z : ℝ) ^ 2 ≤ 4 * ‖latZ z‖ ^ 2 := by
  rw [norm_latZ_sq_eq]
  have key : 3 * ((latNorm z : ℤ)) ^ 2 ≤ 4 * (z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2) := by
    rcases latNorm_cases z with h | h | h <;> rw [h, sq_abs] <;>
      nlinarith [sq_nonneg (z.1 + 2 * z.2), sq_nonneg (2 * z.1 + z.2), sq_nonneg (z.1 - z.2)]
  exact_mod_cast key

/-- `(√3/2) N(z) ≤ ‖z‖`. -/
theorem latNorm_le_norm_latZ (z : ℤ × ℤ) : √3 / 2 * latNorm z ≤ ‖latZ z‖ := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key := three_mul_sq_latNorm_le z
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, div_pow, h3]
  linarith

theorem three_le_sq_norm_latZ {z : ℤ × ℤ} (hz : 2 ≤ latNorm z) : 3 ≤ ‖latZ z‖ ^ 2 := by
  have key := three_mul_sq_latNorm_le z
  have : (2 : ℝ) ≤ latNorm z := by exact_mod_cast hz
  nlinarith

/-- `ρ(0) = π`. -/
theorem rho_zero : rho 0 = π := by
  rw [rho, if_pos rfl, latLap_ell, latZ_zero, norm_zero, Real.log_zero]
  simp only [zero_add, norm_ω_pow, Real.log_one, Finset.sum_const_zero, mul_zero, sub_zero]

theorem ω_pow_add_ω_pow (k j : Fin 6) :
    ω ^ (k : ℕ) + ω ^ (j : ℕ) = ω ^ (k : ℕ) * (1 + ω ^ ((j - k : Fin 6) : ℕ)) := by
  rw [mul_add, mul_one, ← pow_add, ← ω_pow_mod ((k : ℕ) + ((j - k : Fin 6) : ℕ)), ← Fin.val_add,
    add_sub_cancel k j]

theorem eq_ustep_of_latNorm_eq_one {z : ℤ × ℤ} (hz : latNorm z = 1) : ∃ k : Fin 6, z = ustep k := by
  have hz0 : z ≠ 0 := by rintro rfl; rw [latNorm_zero] at hz; omega
  obtain ⟨s, a, b, ha, rfl⟩ := exists_secPt_of_ne_zero hz0
  rw [latNorm_secPt s ha] at hz
  obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 0 := by omega
  exact ⟨s, by simp [secPt]⟩

theorem norm_add_mul_ω (x y : ℝ) : ‖(x : ℂ) + (y : ℂ) * ω‖ = √(x ^ 2 + x * y + y ^ 2) := by
  rw [← sq_norm_add_mul_ω, Real.sqrt_sq (norm_nonneg _)]

theorem sum_log_norm_one_add_ω_pow : ∑ j : Fin 6, Real.log ‖1 + ω ^ (j : ℕ)‖ = Real.log 6 := by
  have h2 : ω ^ 2 = ω - 1 := ω_sq
  have h3 : ω ^ 3 = -1 := ω_pow_three
  have h4 : ω ^ 4 = -ω := by rw [show ω ^ 4 = ω ^ 3 * ω by ring, h3]; ring
  have h5 : ω ^ 5 = 1 - ω := by rw [show ω ^ 5 = ω ^ 4 * ω by ring, h4]; linear_combination -h2
  rw [Fin.sum_univ_six]
  show Real.log ‖1 + ω ^ 0‖ + Real.log ‖1 + ω ^ 1‖ + Real.log ‖1 + ω ^ 2‖ + Real.log ‖1 + ω ^ 3‖ +
    Real.log ‖1 + ω ^ 4‖ + Real.log ‖1 + ω ^ 5‖ = Real.log 6
  have e0 : (1 : ℂ) + ω ^ 0 = ((2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * ω := by push_cast; ring
  have e1 : (1 : ℂ) + ω ^ 1 = ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * ω := by push_cast; ring
  have e2 : (1 : ℂ) + ω ^ 2 = ((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * ω := by rw [h2]; push_cast; ring
  have e3 : (1 : ℂ) + ω ^ 3 = 0 := by rw [h3]; ring
  have e4 : (1 : ℂ) + ω ^ 4 = ((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * ω := by rw [h4]; push_cast; ring
  have e5 : (1 : ℂ) + ω ^ 5 = ((2 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * ω := by rw [h5]; push_cast; ring
  rw [e0, e1, e2, e3, e4, e5, norm_add_mul_ω, norm_add_mul_ω, norm_add_mul_ω, norm_add_mul_ω,
    norm_add_mul_ω, norm_zero, Real.log_zero]
  have a0 : (2 : ℝ) ^ 2 + 2 * 0 + 0 ^ 2 = 2 ^ 2 := by norm_num
  have a1 : (1 : ℝ) ^ 2 + 1 * 1 + 1 ^ 2 = 3 := by norm_num
  have a2 : (0 : ℝ) ^ 2 + 0 * 1 + 1 ^ 2 = 1 := by norm_num
  have a4 : (1 : ℝ) ^ 2 + 1 * (-1) + (-1) ^ 2 = 1 := by norm_num
  have a5 : (2 : ℝ) ^ 2 + 2 * (-1) + (-1) ^ 2 = 3 := by norm_num
  have l3 : Real.log √3 = Real.log 3 / 2 := Real.log_sqrt (by norm_num)
  have l6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [a0, a1, a2, a4, a5, Real.sqrt_sq (by norm_num), Real.sqrt_one, Real.log_one, l3, l6]
  ring

/-- `ρ(z) = −(w₀/4) log 6` at `N(z) = 1`: the six neighbours have norms `2, √3, 1, 0, 1, √3`. -/
theorem rho_of_latNorm_eq_one {z : ℤ × ℤ} (hz : latNorm z = 1) : rho z = -(latW₀ / 4) * Real.log 6 := by
  obtain ⟨k, rfl⟩ := eq_ustep_of_latNorm_eq_one hz
  have hk0 : ustep k ≠ 0 := by intro h; rw [h, latNorm_zero] at hz; omega
  rw [rho, if_neg hk0, latLap_ell, latZ_ustep, norm_ω_pow, Real.log_one]
  have hs : ∑ j : Fin 6, Real.log ‖ω ^ (k : ℕ) + ω ^ (j : ℕ)‖ = Real.log 6 := by
    simp only [ω_pow_add_ω_pow k, norm_mul, norm_ω_pow, one_mul]
    rw [← sum_log_norm_one_add_ω_pow]
    exact Fintype.sum_equiv (Equiv.subRight k) _ _ (fun j => rfl)
  rw [hs]
  ring

theorem latZ_add_ω_pow_ne_zero {z : ℤ × ℤ} (hz : 2 ≤ latNorm z) (j : Fin 6) :
    latZ z + ω ^ (j : ℕ) ≠ 0 := by
  intro h
  have h0 : z + ustep j = 0 := latZ_injective (by rw [latZ_add, latZ_ustep, latZ_zero]; exact h)
  rw [eq_neg_of_add_eq_zero_left h0, latNorm_neg, latNorm_ustep] at hz
  omega

/-- `ρ(z) = −(w₀/4) log ‖1 − (latZ z)⁻⁶‖` at `N(z) ≥ 2`. -/
theorem rho_of_two_le {z : ℤ × ℤ} (hz : 2 ≤ latNorm z) :
    rho z = -(latW₀ / 4) * Real.log ‖1 - (latZ z ^ 6)⁻¹‖ := by
  have hz0 : z ≠ 0 := by rintro rfl; rw [latNorm_zero] at hz; omega
  have hZ : latZ z ≠ 0 := by
    intro h; have := three_le_sq_norm_latZ hz; rw [h, norm_zero] at this; norm_num at this
  have hprod : latZ z ^ 6 - 1 ≠ 0 := by
    rw [← prod_add_ω_pow]; exact Finset.prod_ne_zero_iff.mpr (fun j _ => latZ_add_ω_pow_ne_zero hz j)
  have hsum : ∑ j : Fin 6, Real.log ‖latZ z + ω ^ (j : ℕ)‖ = Real.log ‖latZ z ^ 6 - 1‖ := by
    rw [← prod_add_ω_pow, norm_prod, Real.log_prod]
    intro j _; exact norm_ne_zero_iff.mpr (latZ_add_ω_pow_ne_zero hz j)
  have hZ6 : latZ z ^ 6 ≠ 0 := pow_ne_zero _ hZ
  have h6 : latZ z ^ 6 - 1 = latZ z ^ 6 * (1 - (latZ z ^ 6)⁻¹) := by
    rw [mul_sub, mul_one, mul_inv_cancel₀ hZ6]
  have h1s : 1 - (latZ z ^ 6)⁻¹ ≠ 0 := by
    intro h; rw [h, mul_zero] at h6; exact hprod h6
  rw [rho, if_neg hz0, latLap_ell, hsum, h6, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hZ6)
    (norm_ne_zero_iff.mpr h1s), norm_pow, Real.log_pow]
  push_cast
  ring

theorem abs_log_norm_one_sub_le {s : ℂ} (hs : ‖s‖ ≤ 1 / 27) : |Real.log ‖1 - s‖| ≤ 27 / 26 * ‖s‖ := by
  have hs0 := norm_nonneg s
  have h1 : 1 - ‖s‖ ≤ ‖1 - s‖ := by
    have := norm_sub_norm_le (1 : ℂ) s; rw [norm_one] at this; linarith
  have h2 : ‖1 - s‖ ≤ 1 + ‖s‖ := by
    have := norm_sub_le (1 : ℂ) s; rw [norm_one] at this; linarith
  have hq : 0 < 1 - ‖s‖ := by linarith
  have hpos : 0 < ‖1 - s‖ := by linarith
  rw [abs_le]
  constructor
  · have hl := Real.one_sub_inv_le_log_of_pos hpos
    have hi : ‖1 - s‖⁻¹ ≤ (1 - ‖s‖)⁻¹ := inv_anti₀ hq h1
    have hj : (1 - ‖s‖)⁻¹ ≤ 1 + 27 / 26 * ‖s‖ := by
      rw [inv_le_iff_one_le_mul₀ hq]; nlinarith
    linarith
  · have hl := Real.log_le_sub_one_of_pos hpos
    linarith

/-- `|ρ(z)| ≤ (27/26)(w₀/4)‖z‖⁻⁶` at `N(z) ≥ 2`. -/
theorem abs_rho_le {z : ℤ × ℤ} (hz : 2 ≤ latNorm z) :
    |rho z| ≤ 27 / 26 * (latW₀ / 4) * (‖latZ z‖ ^ 6)⁻¹ := by
  have h3 := three_le_sq_norm_latZ hz
  have hn : 0 < ‖latZ z‖ := by nlinarith [norm_nonneg (latZ z)]
  have hs : ‖(latZ z ^ 6)⁻¹‖ = (‖latZ z‖ ^ 6)⁻¹ := by rw [norm_inv, norm_pow]
  have h27 : (‖latZ z‖ ^ 6)⁻¹ ≤ 1 / 27 := by
    have hp : (27 : ℝ) ≤ ‖latZ z‖ ^ 6 := by
      have := pow_le_pow_left₀ (by norm_num) h3 3
      rw [← pow_mul] at this; norm_num at this; exact this
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have hl := abs_log_norm_one_sub_le (hs ▸ h27)
  rw [hs] at hl
  have hw : 0 < latW₀ / 4 := by have := latW₀_pos; positivity
  rw [rho_of_two_le hz, abs_mul, abs_neg, abs_of_pos hw]
  calc latW₀ / 4 * |Real.log ‖1 - (latZ z ^ 6)⁻¹‖| ≤ latW₀ / 4 * (27 / 26 * (‖latZ z‖ ^ 6)⁻¹) := by gcongr
    _ = 27 / 26 * (latW₀ / 4) * (‖latZ z‖ ^ 6)⁻¹ := by ring

theorem ell_neg (y : ℤ × ℤ) : ell (-y) = ell y := by
  have h : latZ (-y) = -latZ y := by
    simp only [latZ, latPt, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring
  rw [ell, ell, h, norm_neg]

/-- `ρ(−z) = ρ(z)`. -/
theorem rho_neg (z : ℤ × ℤ) : rho (-z) = rho z := by
  have h : ∀ j : Fin 6, ell (-z + ustep j) = ell (z + ustep (j + 3)) := by
    intro j
    rw [← ell_neg (z + ustep (j + 3)), neg_add, neg_eq_of_add_eq_zero_left (ustep_add_ustep_add_three j)]
  have hL : latLap (fun _ _ => latW₀) ell (-z) = latLap (fun _ _ => latW₀) ell z := by
    simp only [latLap, ell_neg, h]
    exact Fintype.sum_equiv (Equiv.addRight 3) _ _ (fun j => rfl)
  simp only [rho, hL, neg_eq_zero]

/-! ## Sums over `ℤ²` by shells -/

theorem latNorm_eq_zero_iff {z : ℤ × ℤ} : latNorm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    obtain ⟨h1, h2, -⟩ := latNorm_ge z
    rw [h, Nat.cast_zero, abs_nonpos_iff] at h1 h2
    exact Prod.ext h1 h2
  · rintro rfl; exact latNorm_zero

/-- The shell `N = t` of `D(0, s)` has `6t` points, `1 ≤ t ≤ s`. -/
theorem card_filter_latNorm_eq {s t : ℕ} (ht : 1 ≤ t) (hts : t ≤ s) :
    ((latBall 0 s).filter fun z => latNorm z = t).card = 6 * t := by
  have e : ((latBall 0 s).filter fun z => latNorm z = t) = (Finset.range (6 * t)).image (latRingPt t) := by
    ext z
    simp only [Finset.mem_filter, mem_latBall, sub_zero, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨-, hz⟩; exact exists_latRingPt ht hz
    · rintro ⟨i, -, rfl⟩; rw [latNorm_latRingPt ht]; exact ⟨hts, rfl⟩
  rw [e, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi i' hi' h
  exact latRingPt_inj ht (by simpa using hi) (by simpa using hi') h

/-- Sums over `D(0, s)` of functions of `N` by shells. -/
theorem sum_latBall_eq (f : ℕ → ℝ) (s : ℕ) :
    ∑ z ∈ latBall 0 s, f (latNorm z) = f 0 + ∑ t ∈ Finset.Icc 1 s, 6 * t * f t := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (s + 1)) (g := latNorm)
    (fun z hz => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using mem_latBall.mp hz)))]
  have hfib : ∀ t ∈ Finset.range (s + 1),
      ∑ z ∈ (latBall 0 s).filter (fun z => latNorm z = t), f (latNorm z) =
        (if t = 0 then 1 else 6 * (t : ℝ)) * f t := by
    intro t ht
    rw [Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2]), Finset.sum_const, nsmul_eq_mul]
    split_ifs with h0
    · subst h0
      have e0 : ((latBall 0 s).filter fun z => latNorm z = 0) = {0} := by
        ext z
        simp only [Finset.mem_filter, mem_latBall, sub_zero, Finset.mem_singleton, latNorm_eq_zero_iff]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨by rw [latNorm_zero]; omega, rfl⟩
      rw [e0, Finset.card_singleton, Nat.cast_one]
    · rw [card_filter_latNorm_eq (by omega) (by simpa [Nat.lt_succ_iff] using ht)]
      push_cast; ring
  rw [Finset.sum_congr rfl hfib, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), if_pos rfl,
    one_mul, zero_add, Finset.Ico_add_one_right_eq_Icc]
  congr 1
  exact Finset.sum_congr rfl (fun t ht => by rw [if_neg (by simp only [Finset.mem_Icc] at ht; omega)])

theorem sum_abs_le_of_le {g : ℤ × ℤ → ℝ} {h : ℕ → ℝ} (hg : ∀ z, |g z| ≤ h (latNorm z))
    (u : Finset (ℤ × ℤ)) : ∃ s, ∑ z ∈ u, |g z| ≤ h 0 + ∑ t ∈ Finset.Icc 1 s, 6 * t * h t := by
  refine ⟨u.sup latNorm, ?_⟩
  have hs : u ⊆ latBall 0 (u.sup latNorm) := fun z hz =>
    mem_latBall.mpr (by rw [sub_zero]; exact Finset.le_sup hz)
  calc ∑ z ∈ u, |g z| ≤ ∑ z ∈ latBall 0 (u.sup latNorm), |g z| :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ z ∈ latBall 0 (u.sup latNorm), h (latNorm z) := Finset.sum_le_sum (fun z _ => hg z)
    _ = _ := sum_latBall_eq h _

/-- A function on `ℤ²` bounded by `h(N)`, with `Σ_{t=1}^s 6t h(t) ≤ B` for every `s`, is summable. -/
theorem summable_of_abs_le {g : ℤ × ℤ → ℝ} {h : ℕ → ℝ} {B : ℝ} (hg : ∀ z, |g z| ≤ h (latNorm z))
    (hB : ∀ s, ∑ t ∈ Finset.Icc 1 s, 6 * t * h t ≤ B) : Summable g ∧ ∑' z, |g z| ≤ h 0 + B := by
  have hsum : ∀ u : Finset (ℤ × ℤ), ∑ z ∈ u, |g z| ≤ h 0 + B := fun u => by
    obtain ⟨s, hs⟩ := sum_abs_le_of_le hg u; linarith [hB s]
  have ha : Summable fun z => |g z| := summable_of_sum_le (fun z => abs_nonneg _) hsum
  exact ⟨summable_abs_iff.mp ha, Real.tsum_le_of_sum_le (fun z => abs_nonneg _) hsum⟩

theorem sum_Icc_inv_pow_three_le (T : ℕ) : ∑ t ∈ Finset.Icc 1 T, 1 / (t : ℝ) ^ 3 ≤ 3 / 2 := by
  have key : ∀ T : ℕ, 1 ≤ T →
      ∑ t ∈ Finset.Icc 1 T, 1 / (t : ℝ) ^ 3 ≤ 3 / 2 - 1 / (2 * (T : ℝ) ^ 2) := by
    intro T hT
    induction T, hT using Nat.le_induction with
    | base => norm_num
    | succ T hT ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
      have hT0 : (T : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < T).ne'
      have hT2 : (T : ℝ) + 1 ≠ 0 := (by linarith : (0 : ℝ) < T + 1).ne'
      have e : 1 / (2 * (T : ℝ) ^ 2) - 1 / (2 * ((T + 1 : ℕ) : ℝ) ^ 2) - 1 / ((T + 1 : ℕ) : ℝ) ^ 3 =
          (3 * T + 1) / (2 * T ^ 2 * (T + 1) ^ 3) := by
        push_cast; field_simp; ring
      have : 0 ≤ (3 * (T : ℝ) + 1) / (2 * T ^ 2 * (T + 1) ^ 3) := by positivity
      linarith
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · norm_num
  · linarith [key T hT, show (0 : ℝ) ≤ 1 / (2 * (T : ℝ) ^ 2) by positivity]

theorem sum_Ioc_inv_pow_five_le {s : ℕ} (hs : 1 ≤ s) (T : ℕ) :
    ∑ t ∈ Finset.Ioc s T, 1 / (t : ℝ) ^ 5 ≤ 1 / (4 * (s : ℝ) ^ 4) := by
  have key : ∀ T : ℕ, s ≤ T →
      ∑ t ∈ Finset.Ioc s T, 1 / (t : ℝ) ^ 5 ≤ 1 / (4 * (s : ℝ) ^ 4) - 1 / (4 * (T : ℝ) ^ 4) := by
    intro T hT
    induction T, hT using Nat.le_induction with
    | base => simp
    | succ T hT ih =>
      rw [Finset.sum_Ioc_succ_top hT]
      have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hs.trans hT
      have hT0 : (T : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < T).ne'
      have hT2 : (T : ℝ) + 1 ≠ 0 := (by linarith : (0 : ℝ) < T + 1).ne'
      have e : 1 / (4 * (T : ℝ) ^ 4) - 1 / (4 * ((T + 1 : ℕ) : ℝ) ^ 4) - 1 / ((T + 1 : ℕ) : ℝ) ^ 5 =
          (10 * T ^ 3 + 10 * T ^ 2 + 5 * T + 1) / (4 * T ^ 4 * (T + 1) ^ 5) := by
        push_cast; field_simp; ring
      have : 0 ≤ (10 * (T : ℝ) ^ 3 + 10 * T ^ 2 + 5 * T + 1) / (4 * T ^ 4 * (T + 1) ^ 5) := by positivity
      linarith
  rcases lt_or_ge T s with h | h
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  · linarith [key T h, show (0 : ℝ) ≤ 1 / (4 * (T : ℝ) ^ 4) by positivity]

/-- `|ρ(z)| ≤ (8/13) w₀ N(z)⁻⁶` at `N(z) ≥ 2`. -/
theorem abs_rho_le_latNorm {z : ℤ × ℤ} (hz : 2 ≤ latNorm z) :
    |rho z| ≤ 8 / 13 * latW₀ / (latNorm z : ℝ) ^ 6 := by
  have h2 := latNorm_le_norm_latZ z
  have hN : (2 : ℝ) ≤ latNorm z := by exact_mod_cast hz
  have hN0 : (latNorm z : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < latNorm z).ne'
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < √3 / 2 * (latNorm z : ℝ) := by positivity
  have h6 : (‖latZ z‖ ^ 6)⁻¹ ≤ ((√3 / 2 * (latNorm z : ℝ)) ^ 6)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le h2 6)
  have e : ((√3 / 2 * (latNorm z : ℝ)) ^ 6)⁻¹ = 64 / 27 / (latNorm z : ℝ) ^ 6 := by
    rw [mul_pow, div_pow, show √3 ^ 6 = (√3 ^ 2) ^ 3 by ring, h3]
    field_simp
    norm_num
  have hw := latW₀_pos
  calc |rho z| ≤ 27 / 26 * (latW₀ / 4) * (‖latZ z‖ ^ 6)⁻¹ := abs_rho_le hz
    _ ≤ 27 / 26 * (latW₀ / 4) * (64 / 27 / (latNorm z : ℝ) ^ 6) := by
        rw [← e]; exact mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = 8 / 13 * latW₀ / (latNorm z : ℝ) ^ 6 := by ring

/-- `|ρ(z)| ≤ w₀ N(z)⁻⁶` for `z ≠ 0`. -/
theorem abs_rho_le_of_ne_zero {z : ℤ × ℤ} (hz : z ≠ 0) : |rho z| ≤ latW₀ / (latNorm z : ℝ) ^ 6 := by
  have hw := latW₀_pos
  rcases (by omega : latNorm z = 0 ∨ latNorm z = 1 ∨ 2 ≤ latNorm z) with h | h | h
  · exact absurd (latNorm_eq_zero_iff.mp h) hz
  · rw [rho_of_latNorm_eq_one h, h, Nat.cast_one, one_pow, div_one, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < latW₀ / 4), abs_of_pos (Real.log_pos (by norm_num))]
    have l6 : Real.log 6 ≤ 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num),
        Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    nlinarith
  · calc |rho z| ≤ 8 / 13 * latW₀ / (latNorm z : ℝ) ^ 6 := abs_rho_le_latNorm h
      _ ≤ latW₀ / (latNorm z : ℝ) ^ 6 := by gcongr; linarith

/-- `Σ_z N(z)^k |ρ(z)| < ∞` for `k ≤ 2`. -/
theorem summable_rho_mul {k : ℕ} (hk : k ≤ 2) : Summable fun z => (latNorm z : ℝ) ^ k * |rho z| := by
  have hw := latW₀_pos
  have hg : ∀ z, abs ((latNorm z : ℝ) ^ k * |rho z|) ≤
      (fun t : ℕ => if t = 0 then π else latW₀ / (t : ℝ) ^ 4) (latNorm z) := by
    intro z
    rw [abs_of_nonneg (by positivity)]
    by_cases hz : z = 0
    · subst hz
      simp only [latNorm_zero, if_pos, rho_zero, Nat.cast_zero, abs_of_pos Real.pi_pos]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · rw [zero_pow hk0.ne', zero_mul]; exact Real.pi_pos.le
    · have hN := latNorm_eq_zero_iff.not.mpr hz
      simp only [if_neg hN]
      have h1 : (1 : ℝ) ≤ latNorm z := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
      have hN0 : (latNorm z : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < latNorm z).ne'
      calc (latNorm z : ℝ) ^ k * |rho z| ≤ (latNorm z : ℝ) ^ k * (latW₀ / (latNorm z : ℝ) ^ 6) := by
            gcongr; exact abs_rho_le_of_ne_zero hz
        _ ≤ (latNorm z : ℝ) ^ 2 * (latW₀ / (latNorm z : ℝ) ^ 6) := by
            gcongr
            exact h1
        _ = latW₀ / (latNorm z : ℝ) ^ 4 := by field_simp
  have hB : ∀ s : ℕ, ∑ t ∈ Finset.Icc 1 s, 6 * (t : ℝ) *
      (fun t : ℕ => if t = 0 then π else latW₀ / (t : ℝ) ^ 4) t ≤ 9 * latW₀ := by
    intro s
    have e : ∑ t ∈ Finset.Icc 1 s, 6 * (t : ℝ) * (fun t : ℕ => if t = 0 then π else latW₀ / (t : ℝ) ^ 4) t =
        6 * latW₀ * ∑ t ∈ Finset.Icc 1 s, 1 / (t : ℝ) ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have ht1 : t ≠ 0 := by simp only [Finset.mem_Icc] at ht; omega
      have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht1
      simp only [if_neg ht1]
      field_simp
    rw [e]
    nlinarith [sum_Icc_inv_pow_three_le s]
  exact (summable_of_abs_le hg hB).1

theorem summable_rho : Summable rho := by
  have := summable_rho_mul (k := 0) (by norm_num)
  simp only [pow_zero, one_mul] at this
  exact summable_abs_iff.mp this

/-- `Σ_{N(z) > s} |ρ(z)| ≤ w₀ s⁻⁴` for `s ≥ 1`. -/
theorem tsum_tail_le {s : ℕ} (hs : 1 ≤ s) :
    ∑' z, (if s < latNorm z then |rho z| else 0) ≤ latW₀ / (s : ℝ) ^ 4 := by
  have hw := latW₀_pos
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hg : ∀ z, |(if s < latNorm z then |rho z| else 0)| ≤
      (fun t : ℕ => if s < t then 8 / 13 * latW₀ / (t : ℝ) ^ 6 else 0) (latNorm z) := by
    intro z
    simp only []
    split_ifs with h1
    · rw [abs_abs]; exact abs_rho_le_latNorm (by omega)
    · simp
  have hB : ∀ T : ℕ, ∑ t ∈ Finset.Icc 1 T, 6 * (t : ℝ) *
      (fun t : ℕ => if s < t then 8 / 13 * latW₀ / (t : ℝ) ^ 6 else 0) t ≤ 12 / 13 * latW₀ / (s : ℝ) ^ 4 := by
    intro T
    have e : ∑ t ∈ Finset.Icc 1 T, 6 * (t : ℝ) *
        (fun t : ℕ => if s < t then 8 / 13 * latW₀ / (t : ℝ) ^ 6 else 0) t =
        48 / 13 * latW₀ * ∑ t ∈ Finset.Ioc s T, 1 / (t : ℝ) ^ 5 := by
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 T) (fun t => s < t)]
      have hf : (Finset.Icc 1 T).filter (fun t => s < t) = Finset.Ioc s T := by
        ext t; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [hf, Finset.sum_eq_zero (s := (Finset.Icc 1 T).filter (fun t => ¬s < t)) (fun t ht => by
        simp only [if_neg (Finset.mem_filter.mp ht).2, mul_zero]), add_zero]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have hst : s < t := (Finset.mem_Ioc.mp ht).1
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [if_pos hst]
      field_simp
      ring
    rw [e]
    have := sum_Ioc_inv_pow_five_le hs T
    calc 48 / 13 * latW₀ * ∑ t ∈ Finset.Ioc s T, 1 / (t : ℝ) ^ 5
          ≤ 48 / 13 * latW₀ * (1 / (4 * (s : ℝ) ^ 4)) := by gcongr
      _ = 12 / 13 * latW₀ / (s : ℝ) ^ 4 := by field_simp; ring
  have hnn : ∀ z, 0 ≤ (if s < latNorm z then |rho z| else 0) := fun z => by split_ifs <;> simp
  calc ∑' z, (if s < latNorm z then |rho z| else 0)
      = ∑' z, |(if s < latNorm z then |rho z| else 0)| := tsum_congr (fun z => (abs_of_nonneg (hnn z)).symm)
    _ ≤ (if s < 0 then 8 / 13 * latW₀ / ((0 : ℕ) : ℝ) ^ 6 else 0) + 12 / 13 * latW₀ / (s : ℝ) ^ 4 :=
        (summable_of_abs_le hg hB).2
    _ ≤ latW₀ / (s : ℝ) ^ 4 := by
        rw [if_neg (by omega), zero_add]; gcongr; linarith

/-- `|Σ_z ρ(z) − Σ_{D(0, s)} ρ(z)| ≤ w₀ s⁻⁴` for `s ≥ 1`. -/
theorem abs_tsum_rho_sub_le {s : ℕ} (hs : 1 ≤ s) :
    |∑' z, rho z - ∑ z ∈ latBall 0 s, rho z| ≤ latW₀ / (s : ℝ) ^ 4 := by
  have hball : Summable fun z => if latNorm z ≤ s then rho z else 0 := by
    apply summable_of_ne_finset_zero (s := latBall 0 s)
    intro z hz; rw [mem_latBall, sub_zero] at hz; exact if_neg hz
  have htabs : Summable fun z => |if s < latNorm z then rho z else 0| :=
    Summable.of_nonneg_of_le (fun z => abs_nonneg _) (fun z => by split_ifs <;> simp) summable_rho.abs
  have htail : Summable fun z => if s < latNorm z then rho z else 0 := summable_abs_iff.mp htabs
  have e1 : ∑' z, rho z =
      ∑' z, (if latNorm z ≤ s then rho z else 0) + ∑' z, (if s < latNorm z then rho z else 0) := by
    rw [← hball.tsum_add htail]
    exact tsum_congr (fun z => by split_ifs <;> first | omega | ring)
  have e2 : ∑' z, (if latNorm z ≤ s then rho z else 0) = ∑ z ∈ latBall 0 s, rho z := by
    rw [tsum_eq_sum (s := latBall 0 s) (fun z hz => by rw [mem_latBall, sub_zero] at hz; exact if_neg hz)]
    exact Finset.sum_congr rfl (fun z hz => by rw [mem_latBall, sub_zero] at hz; exact if_pos hz)
  rw [e1, e2, add_sub_cancel_left]
  have hn := norm_tsum_le_tsum_norm (f := fun z => if s < latNorm z then rho z else 0)
    (by simpa only [Real.norm_eq_abs] using htabs)
  simp only [Real.norm_eq_abs] at hn
  calc |∑' z, (if s < latNorm z then rho z else 0)| ≤ ∑' z, |if s < latNorm z then rho z else 0| := hn
    _ = ∑' z, (if s < latNorm z then |rho z| else 0) := tsum_congr (fun z => by split_ifs <;> simp)
    _ ≤ latW₀ / (s : ℝ) ^ 4 := tsum_tail_le hs

end

end FixedSep.LatDefect
