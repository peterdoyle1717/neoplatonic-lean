import FixedSep.Bieber

/-!
# The germ at a point (U3) and the hub coefficients (U4) (blueprint node C4a)

G1 spec `notes/g1-specs/2026-10-18-fixedsep-germcyl.md` (APPROVE WITH FIXES; the fixes in its §7).

For `Z` differentiable and injective on `ball x r`, with `β = germCoeff Z x = Z″(x)/(2Z′(x))`:

* `‖β‖ ≤ 2/r` (`norm_germCoeff_le`): Bieberbach through `normalizeOn`.
* For `‖u‖ ≤ r/2`, `‖Z(x + u) − Z(x) − Z′(x)u(1 + βu)‖ ≤ 227‖Z′(x)‖‖u‖(‖u‖/r)²` (`germ_rem_le`) and
  `‖Z′(x + u) − Z′(x)(1 + 2βu)‖ ≤ 231‖Z′(x)‖(‖u‖/r)²` (`germ_deriv_rem_le`): growth, distortion and the second-order
  Schwarz lemma at radius `1/2`.
* For `‖u‖ ≤ r/40`, against the osculating Möbius germ `mobiusGerm Z x u = Z(x) + Z′(x)u/(1 − βu)`,
  `|log‖Z′(x + u)‖ − log‖Z′(x)/(1 − βu)²‖| ≤ 536(‖u‖/r)²` (`abs_log_norm_deriv_sub_mobius_le`).

For `g` differentiable on `ball 0 ρ` with `σ ↦ σ⁻¹ + g(σ)` injective on the punctured ball (the hub):
`‖g⁽ⁿ⁾(0)/n!‖ ≤ 1/(ρⁿ⁺¹√n)` for `n ≥ 1` (`hub_coeff_le`: C1's `area_theorem` after rescaling), and for `‖σ‖ ≤ ρ/2`,
`‖g(σ) − g(0)‖ ≤ 2‖σ‖/ρ²` (`hub_sub_le`) and `‖g′(σ) − g′(0)‖ ≤ 8‖σ‖/ρ³` (`hub_deriv_sub_le`).
-/

section Germ

open Complex Metric Set Filter Topology FixedSep.Bieber

namespace FixedSep.Germ

/-- `exp 4 < 54.62`, from `exp 2 < 7.39`. -/
theorem germ_exp_four_lt : Real.exp 4 < 54.62 := by
  have h := exp_two_lt
  have h2 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith [Real.exp_pos 2]

/-- The second derivative of the normalization at `0`: `r Z″(x)/Z′(x)`. -/
theorem iteratedDeriv_two_normalizeOn {Z : ℂ → ℂ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hZ : DifferentiableOn ℂ Z (ball x r)) (hinj : InjOn Z (ball x r)) :
    iteratedDeriv 2 (normalizeOn Z x r) 0 = r * iteratedDeriv 2 Z x / deriv Z x := by
  have hx : x ∈ ball x r := mem_ball_self hr
  obtain ⟨-, -, -, hfder⟩ := normalizeOn_spec hr hZ hinj
  have hB : ball (0:ℂ) 1 ∈ 𝓝 (0:ℂ) := ball_mem_nhds 0 one_pos
  have hdf : deriv (normalizeOn Z x r) =ᶠ[𝓝 0] fun ζ => deriv Z (x + r * ζ) / deriv Z x :=
    Filter.eventually_of_mem hB fun ζ hζ => (hfder ζ hζ).deriv
  have hA : HasDerivAt (fun ζ => x + r * ζ) (r : ℂ) 0 := by
    have h := ((hasDerivAt_id' (x := (0:ℂ))).const_mul (r : ℂ)).const_add x
    rw [mul_one] at h
    exact h
  have hZ2 : HasDerivAt (deriv Z) (deriv (deriv Z) x) (x + r * 0) := by
    rw [show x + (r:ℂ) * 0 = x by ring]
    exact ((hZ.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
  have hd2 : HasDerivAt (fun ζ => deriv Z (x + r * ζ) / deriv Z x)
      (deriv (deriv Z) x * r / deriv Z x) 0 :=
    (hZ2.comp 0 hA).div_const _
  rw [iteratedDeriv_two, hdf.deriv_eq, hd2.deriv, iteratedDeriv_two]
  ring

/-- The osculating coefficient `β = Z″(x)/(2 Z′(x))` of `Z` at `x`. -/
noncomputable def germCoeff (Z : ℂ → ℂ) (x : ℂ) : ℂ := iteratedDeriv 2 Z x / (2 * deriv Z x)

/-- The second Taylor coefficient of the normalization is `r β`. -/
theorem coeff_two_normalizeOn {Z : ℂ → ℂ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hZ : DifferentiableOn ℂ Z (ball x r)) (hinj : InjOn Z (ball x r)) :
    iteratedDeriv 2 (normalizeOn Z x r) 0 / 2 = r * germCoeff Z x := by
  have hc : deriv Z x ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hZ hinj (mem_ball_self hr)
  rw [iteratedDeriv_two_normalizeOn hr hZ hinj, germCoeff]
  field_simp

/-- **(U3)**, the coefficient: `‖β‖ ≤ 2/r` (Bieberbach). -/
theorem norm_germCoeff_le {Z : ℂ → ℂ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hZ : DifferentiableOn ℂ Z (ball x r)) (hinj : InjOn Z (ball x r)) :
    ‖germCoeff Z x‖ ≤ 2 / r := by
  obtain ⟨hfd, hfinj, hf0, -⟩ := normalizeOn_spec hr hZ hinj
  have hb := bieberbach_two hfd hfinj hf0 (deriv_normalizeOn_zero hr hZ hinj)
  rw [coeff_two_normalizeOn hr hZ hinj, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr] at hb
  rw [le_div_iff₀ hr]
  linarith

/-- The normalization in terms of `Z`: `Z (x + r ζ) − Z x = r Z′(x) f(ζ)`. -/
theorem sub_eq_normalizeOn {Z : ℂ → ℂ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hZ : DifferentiableOn ℂ Z (ball x r)) (hinj : InjOn Z (ball x r)) (ζ : ℂ) :
    Z (x + r * ζ) - Z x = r * deriv Z x * normalizeOn Z x r ζ := by
  have hc : deriv Z x ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hZ hinj (mem_ball_self hr)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [normalizeOn]
  field_simp

/-- **(U3)**, the germ: for `‖u‖ ≤ r/2`,
`‖Z (x + u) − Z x − Z′(x) u (1 + β u)‖ ≤ 227 ‖Z′(x)‖ ‖u‖ (‖u‖/r)²`. -/
theorem germ_rem_le {Z : ℂ → ℂ} {x u : ℂ} {r : ℝ} (hr : 0 < r)
    (hZ : DifferentiableOn ℂ Z (ball x r)) (hinj : InjOn Z (ball x r)) (hu : ‖u‖ ≤ r / 2) :
    ‖Z (x + u) - Z x - deriv Z x * u * (1 + germCoeff Z x * u)‖ ≤
      227 * ‖deriv Z x‖ * ‖u‖ * (‖u‖ / r) ^ 2 := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨hfd, hfinj, hf0, -⟩ := normalizeOn_spec hr hZ hinj
  have hf1 := deriv_normalizeOn_zero hr hZ hinj
  have ha₂ := coeff_two_normalizeOn hr hZ hinj
  set f := normalizeOn Z x r with hfdef
  have hB : ball (0:ℂ) 1 ∈ 𝓝 (0:ℂ) := ball_mem_nhds 0 one_pos
  -- `f = ζ φ`, `φ 0 = 1`, `φ′ 0 = a₂`
  set φ := dslope f 0 with hφdef
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := (Complex.differentiableOn_dslope hB).2 hfd
  have hfφ : ∀ w, f w = w * φ w := fun w => by
    have := sub_smul_dslope f 0 w
    rw [sub_zero, hf0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hφ0 : φ 0 = 1 := by rw [hφdef, dslope_same, hf1]
  set a₂ := iteratedDeriv 2 f 0 / 2 with ha₂def
  have hφ1 : deriv φ 0 = a₂ := by rw [ha₂def, iteratedDeriv_two_eq hfd]; ring
  have ha₂b : ‖a₂‖ ≤ 2 := bieberbach_two hfd hfinj hf0 hf1
  -- `k = φ − 1 − a₂ ζ` vanishes to second order at `0`
  set k : ℂ → ℂ := fun ζ => φ ζ - 1 - a₂ * ζ with hkdef
  have hkd : DifferentiableOn ℂ k (ball 0 1) :=
    (hφd.sub_const 1).sub ((differentiableOn_id).const_mul a₂)
  have hk0 : k 0 = 0 := by simp [hkdef, hφ0]
  have hk1 : deriv k 0 = 0 := by
    have h : HasDerivAt k (deriv φ 0 - a₂ * 1) 0 :=
      ((hφd.differentiableAt hB).hasDerivAt.sub_const 1).sub ((hasDerivAt_id (0:ℂ)).const_mul a₂)
    rw [h.deriv, hφ1]; ring
  -- `‖k‖ ≤ e⁴ + 2` on the circle of radius `1/2`
  have hcirc : ∀ ζ : ℂ, ‖ζ‖ = 1 / 2 → ‖k ζ‖ ≤ Real.exp 4 + 2 := by
    intro ζ hζ
    have hg := growth hfd hfinj hf0 hf1 (le_of_eq hζ) (by norm_num : (1/2:ℝ) < 1)
    rw [hfφ ζ, norm_mul, show (4:ℝ) * (1 / 2) / (1 - 1 / 2) = 4 by norm_num, hζ] at hg
    have hφζ : ‖φ ζ‖ ≤ Real.exp 4 := by nlinarith
    calc ‖k ζ‖ = ‖φ ζ - 1 - a₂ * ζ‖ := rfl
      _ ≤ ‖φ ζ‖ + ‖(1:ℂ)‖ + ‖a₂‖ * ‖ζ‖ := by
          rw [← norm_mul]
          exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ Real.exp 4 + 1 + 2 * (1 / 2) := by
          rw [norm_one, hζ]
          have := mul_le_mul_of_nonneg_right ha₂b (by norm_num : (0:ℝ) ≤ 1 / 2)
          linarith
      _ = Real.exp 4 + 2 := by ring
  -- the second-order Schwarz lemma at `ζ = u/r`
  have hζ : ‖u / r‖ = ‖u‖ / r := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hζle : ‖u / r‖ ≤ 1 / 2 := by
    rw [hζ, div_le_iff₀ hr]; linarith
  have hk := norm_le_of_vanish_two hkd hk0 hk1 (by norm_num : (0:ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hcirc hζle
  -- the identity `Z (x + u) − Z x − a u (1 + β u) = a u k(u/r)`
  have hu' : x + u = x + r * (u / r) := by field_simp
  have hid : Z (x + u) - Z x - deriv Z x * u * (1 + germCoeff Z x * u) =
      deriv Z x * u * k (u / r) := by
    rw [hu', sub_eq_normalizeOn hr hZ hinj, ← hfdef, hfφ, hkdef]
    simp only
    have hβ : germCoeff Z x = a₂ / r := by rw [ha₂]; field_simp
    rw [hβ]
    field_simp
    ring
  rw [hid, norm_mul, norm_mul]
  have he4 := germ_exp_four_lt
  have hk' : ‖k (u / r)‖ ≤ 227 * (‖u‖ / r) ^ 2 := by
    calc ‖k (u / r)‖ ≤ (Real.exp 4 + 2) / (1 / 2) ^ 2 * ‖u / r‖ ^ 2 := hk
      _ ≤ 227 * (‖u‖ / r) ^ 2 := by
          rw [hζ]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ (by norm_num)]
          linarith
  calc ‖deriv Z x‖ * ‖u‖ * ‖k (u / r)‖ ≤ ‖deriv Z x‖ * ‖u‖ * (227 * (‖u‖ / r) ^ 2) :=
        mul_le_mul_of_nonneg_left hk' (by positivity)
    _ = 227 * ‖deriv Z x‖ * ‖u‖ * (‖u‖ / r) ^ 2 := by ring

/-- **(U3)**, the derivative: for `‖u‖ ≤ r/2`,
`‖Z′(x + u) − Z′(x) (1 + 2 β u)‖ ≤ 231 ‖Z′(x)‖ (‖u‖/r)²`. -/
theorem germ_deriv_rem_le {Z : ℂ → ℂ} {x u : ℂ} {r : ℝ} (hr : 0 < r)
    (hZ : DifferentiableOn ℂ Z (ball x r)) (hinj : InjOn Z (ball x r)) (hu : ‖u‖ ≤ r / 2) :
    ‖deriv Z (x + u) - deriv Z x * (1 + 2 * germCoeff Z x * u)‖ ≤
      231 * ‖deriv Z x‖ * (‖u‖ / r) ^ 2 := by
  have hc : deriv Z x ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hZ hinj (mem_ball_self hr)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨hfd, hfinj, hf0, hfder⟩ := normalizeOn_spec hr hZ hinj
  have hf1 := deriv_normalizeOn_zero hr hZ hinj
  have ha₂ := coeff_two_normalizeOn hr hZ hinj
  set f := normalizeOn Z x r with hfdef
  have hB : ball (0:ℂ) 1 ∈ 𝓝 (0:ℂ) := ball_mem_nhds 0 one_pos
  set a₂ := iteratedDeriv 2 f 0 / 2 with ha₂def
  have ha₂b : ‖a₂‖ ≤ 2 := bieberbach_two hfd hfinj hf0 hf1
  have hf'd : DifferentiableOn ℂ (deriv f) (ball 0 1) := hfd.deriv isOpen_ball
  -- `k = f′ − 1 − 2 a₂ ζ` vanishes to second order at `0`
  set k : ℂ → ℂ := fun ζ => deriv f ζ - 1 - 2 * a₂ * ζ with hkdef
  have hkd : DifferentiableOn ℂ k (ball 0 1) :=
    (hf'd.sub_const 1).sub ((differentiableOn_id).const_mul (2 * a₂))
  have hk0 : k 0 = 0 := by simp [hkdef, hf1]
  have hk1 : deriv k 0 = 0 := by
    have h : HasDerivAt k (deriv (deriv f) 0 - 2 * a₂ * 1) 0 :=
      ((hf'd.differentiableAt hB).hasDerivAt.sub_const 1).sub
        ((hasDerivAt_id (0:ℂ)).const_mul (2 * a₂))
    rw [h.deriv, ha₂def, ← iteratedDeriv_two]; ring
  -- `‖k‖ ≤ e⁴ + 3` on the circle of radius `1/2`
  have hcirc : ∀ ζ : ℂ, ‖ζ‖ = 1 / 2 → ‖k ζ‖ ≤ Real.exp 4 + 3 := by
    intro ζ hζ
    have hd := (deriv_distortion hfd hfinj hf1 (le_of_eq hζ) (by norm_num : (1/2:ℝ) < 1)).2
    rw [show (4:ℝ) * (1 / 2) / (1 - 1 / 2) = 4 by norm_num] at hd
    calc ‖k ζ‖ = ‖deriv f ζ - 1 - 2 * a₂ * ζ‖ := rfl
      _ ≤ ‖deriv f ζ‖ + ‖(1:ℂ)‖ + ‖(2:ℂ)‖ * ‖a₂‖ * ‖ζ‖ := by
          rw [← norm_mul, ← norm_mul]
          exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ Real.exp 4 + 1 + 2 * 2 * (1 / 2) := by
          rw [norm_one, hζ, show ‖(2:ℂ)‖ = 2 by simp]
          nlinarith [norm_nonneg a₂]
      _ = Real.exp 4 + 3 := by ring
  have hζ : ‖u / r‖ = ‖u‖ / r := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hζle : ‖u / r‖ ≤ 1 / 2 := by
    rw [hζ, div_le_iff₀ hr]; linarith
  have hζB : u / r ∈ ball (0:ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have hk := norm_le_of_vanish_two hkd hk0 hk1 (by norm_num : (0:ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hcirc hζle
  -- `Z′(x + u) = Z′(x) f′(u/r)`
  have hu' : x + u = x + r * (u / r) := by field_simp
  have hder : deriv Z (x + u) = deriv Z x * deriv f (u / r) := by
    rw [(hfder _ hζB).deriv, ← hu']
    field_simp
  have hid : deriv Z (x + u) - deriv Z x * (1 + 2 * germCoeff Z x * u) =
      deriv Z x * k (u / r) := by
    rw [hder, hkdef]
    simp only
    have hβ : germCoeff Z x = a₂ / r := by rw [ha₂]; field_simp
    rw [hβ]
    field_simp
    ring
  rw [hid, norm_mul]
  have he4 := germ_exp_four_lt
  have hk' : ‖k (u / r)‖ ≤ 231 * (‖u‖ / r) ^ 2 := by
    calc ‖k (u / r)‖ ≤ (Real.exp 4 + 3) / (1 / 2) ^ 2 * ‖u / r‖ ^ 2 := hk
      _ ≤ 231 * (‖u‖ / r) ^ 2 := by
          rw [hζ]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ (by norm_num)]
          linarith
  calc ‖deriv Z x‖ * ‖k (u / r)‖ ≤ ‖deriv Z x‖ * (231 * (‖u‖ / r) ^ 2) :=
        mul_le_mul_of_nonneg_left hk' (norm_nonneg _)
    _ = 231 * ‖deriv Z x‖ * (‖u‖ / r) ^ 2 := by ring

/-- The osculating Möbius germ `M(u) = Z x + Z′(x) u/(1 − β u)` (fixed-base (13)). -/
noncomputable def mobiusGerm (Z : ℂ → ℂ) (x u : ℂ) : ℂ :=
  Z x + deriv Z x * u / (1 - germCoeff Z x * u)

/-- `M′(u) = Z′(x)/(1 − β u)²`. -/
theorem hasDerivAt_mobiusGerm {Z : ℂ → ℂ} {x u : ℂ} (h : 1 - germCoeff Z x * u ≠ 0) :
    HasDerivAt (mobiusGerm Z x) (deriv Z x / (1 - germCoeff Z x * u) ^ 2) u := by
  have h1 : HasDerivAt (fun v => deriv Z x * v) (deriv Z x * 1) u :=
    (hasDerivAt_id u).const_mul _
  have h2 : HasDerivAt (fun v => 1 - germCoeff Z x * v) (0 - germCoeff Z x * 1) u :=
    (hasDerivAt_const u (1:ℂ)).sub ((hasDerivAt_id u).const_mul _)
  have h3 : HasDerivAt (fun v => Z x + deriv Z x * v / (1 - germCoeff Z x * v))
      ((deriv Z x * 1 * (1 - germCoeff Z x * u) - deriv Z x * u * (0 - germCoeff Z x * 1)) /
        (1 - germCoeff Z x * u) ^ 2) u :=
    (h1.div h2 h).const_add (Z x)
  convert h3 using 2
  ring

/-- **(U3)**, the Möbius comparison of fixed-base (17): for `‖u‖ ≤ r/40`,
`|log ‖Z′(x + u)‖ − log ‖M′(u)‖| ≤ 536 (‖u‖/r)²`. -/
theorem abs_log_norm_deriv_sub_mobius_le {Z : ℂ → ℂ} {x u : ℂ} {r : ℝ} (hr : 0 < r)
    (hZ : DifferentiableOn ℂ Z (ball x r)) (hinj : InjOn Z (ball x r)) (hu : ‖u‖ ≤ r / 40) :
    |Real.log ‖deriv Z (x + u)‖ - Real.log ‖deriv Z x / (1 - germCoeff Z x * u) ^ 2‖| ≤
      536 * (‖u‖ / r) ^ 2 := by
  have hc : deriv Z x ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hZ hinj (mem_ball_self hr)
  have hE := germ_deriv_rem_le hr hZ hinj (u := u) (by linarith)
  have hβn := norm_germCoeff_le hr hZ hinj
  have hxu : x + u ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith [norm_nonneg u]
  have hcu : deriv Z (x + u) ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hZ hinj hxu
  set s := ‖u‖ / r with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 / 40 := by rw [hs, div_le_iff₀ hr]; linarith
  set β := germCoeff Z x with hβ
  set t := β * u with ht
  have htn : ‖t‖ ≤ 2 * s := by
    rw [ht, norm_mul, hs]
    calc ‖β‖ * ‖u‖ ≤ 2 / r * ‖u‖ := mul_le_mul_of_nonneg_right hβn (norm_nonneg _)
      _ = 2 * (‖u‖ / r) := by ring
  have h1t : ‖1 - t‖ ≤ 21 / 20 := by
    calc ‖1 - t‖ ≤ ‖(1:ℂ)‖ + ‖t‖ := norm_sub_le _ _
      _ ≤ 21 / 20 := by rw [norm_one]; linarith
  have h1t0 : 1 - t ≠ 0 := by
    intro h
    have : t = 1 := by linear_combination -h
    rw [this, norm_one] at htn
    linarith
  -- `w = Z′(x + u)(1 − t)²/Z′(x)` is within `268 s²` of `1`
  set w := deriv Z (x + u) * (1 - t) ^ 2 / deriv Z x with hw
  have hw1 : ‖w - 1‖ ≤ 268 * s ^ 2 := by
    have e : w - 1 = (deriv Z (x + u) - deriv Z x * (1 + 2 * t)) / deriv Z x * (1 - t) ^ 2 +
        t ^ 2 * (2 * t - 3) := by
      rw [hw]; field_simp; ring
    rw [e]
    have hEn : ‖(deriv Z (x + u) - deriv Z x * (1 + 2 * t)) / deriv Z x‖ ≤ 231 * s ^ 2 := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hc)]
      have e2 : deriv Z x * (1 + 2 * t) = deriv Z x * (1 + 2 * β * u) := by rw [ht]; ring
      rw [e2]
      linarith [hE]
    have h23 : ‖2 * t - 3‖ ≤ 31 / 10 := by
      calc ‖2 * t - 3‖ ≤ ‖2 * t‖ + ‖(3:ℂ)‖ := norm_sub_le _ _
        _ ≤ 31 / 10 := by
          rw [norm_mul, show ‖(2:ℂ)‖ = 2 by simp, show ‖(3:ℂ)‖ = 3 by simp]; linarith
    have hA := mul_le_mul hEn (pow_le_pow_left₀ (norm_nonneg _) h1t 2) (by positivity)
      (by positivity)
    have hB2 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) htn 2) h23 (norm_nonneg _)
      (by positivity)
    calc ‖(deriv Z (x + u) - deriv Z x * (1 + 2 * t)) / deriv Z x * (1 - t) ^ 2 +
          t ^ 2 * (2 * t - 3)‖
        ≤ ‖(deriv Z (x + u) - deriv Z x * (1 + 2 * t)) / deriv Z x‖ * ‖1 - t‖ ^ 2 +
            ‖t‖ ^ 2 * ‖2 * t - 3‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow, norm_pow]
      _ ≤ 231 * s ^ 2 * (21 / 20) ^ 2 + (2 * s) ^ 2 * (31 / 10) := add_le_add hA hB2
      _ ≤ 268 * s ^ 2 := by nlinarith
  -- `log ‖Z′(x + u)‖ − log ‖M′(u)‖ = log ‖w‖`
  have hprod : deriv Z x / (1 - t) ^ 2 * w = deriv Z (x + u) := by
    rw [hw]; field_simp
  have hM0 : ‖deriv Z x / (1 - t) ^ 2‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact div_ne_zero hc (pow_ne_zero 2 h1t0)
  have hw0 : ‖w‖ ≠ 0 := by
    rw [norm_ne_zero_iff, hw]
    exact div_ne_zero (mul_ne_zero hcu (pow_ne_zero 2 h1t0)) hc
  have hlogw : Real.log ‖deriv Z (x + u)‖ - Real.log ‖deriv Z x / (1 - t) ^ 2‖ = Real.log ‖w‖ := by
    rw [← hprod, norm_mul, Real.log_mul hM0 hw0]; ring
  rw [hlogw]
  -- `|log ‖w‖| ≤ 2 ‖w − 1‖`
  have hwe : ‖w - 1‖ ≤ 1 / 2 := by nlinarith
  have hy1 : |‖w‖ - 1| ≤ ‖w - 1‖ := by
    have := abs_norm_sub_norm_le w 1; rwa [norm_one] at this
  have hylo := (abs_le.1 hy1).1
  have hyhi := (abs_le.1 hy1).2
  have hypos : 0 < ‖w‖ := by linarith
  have hlog : |Real.log ‖w‖| ≤ 2 * ‖w - 1‖ := by
    rw [abs_le]; constructor
    · have h := Real.one_sub_inv_le_log_of_pos hypos
      have hinv : ‖w‖⁻¹ ≤ 1 + 2 * ‖w - 1‖ := by
        rw [inv_le_iff_one_le_mul₀ hypos, mul_comm]
        nlinarith [norm_nonneg (w - 1)]
      linarith
    · have h := Real.log_le_sub_one_of_pos hypos
      linarith
  linarith

/-- Iterated derivatives of a function differentiable on an open set are differentiable there. -/
theorem differentiableOn_iteratedDeriv {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (n : ℕ) : DifferentiableOn ℂ (iteratedDeriv n g) U := by
  induction n generalizing g with
  | zero => simpa using hg
  | succ n ih => rw [iteratedDeriv_succ']; exact ih (hg.deriv hU)

/-- Scaling: `(d/du)ⁿ (a g(c u)) = a cⁿ g⁽ⁿ⁾(c u)` when `g` is differentiable on an open set
containing `c u`. -/
theorem iteratedDeriv_scale {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (a c : ℂ) (n : ℕ) {u : ℂ} (hu : c * u ∈ U) :
    iteratedDeriv n (fun v => a * g (c * v)) u = a * c ^ n * iteratedDeriv n g (c * u) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have hV : IsOpen ((fun v => c * v) ⁻¹' U) := hU.preimage (continuous_const.mul continuous_id)
    have hev : iteratedDeriv n (fun v => a * g (c * v)) =ᶠ[𝓝 u]
        fun v => a * c ^ n * iteratedDeriv n g (c * v) :=
      Filter.eventually_of_mem (hV.mem_nhds hu) fun v hv => ih hv
    have h1 : HasDerivAt (iteratedDeriv n g) (deriv (iteratedDeriv n g) (c * u)) (c * u) :=
      ((differentiableOn_iteratedDeriv hU hg n).differentiableAt (hU.mem_nhds hu)).hasDerivAt
    have h2 : HasDerivAt (fun v => c * v) (c * 1) u := (hasDerivAt_id u).const_mul c
    have hd : HasDerivAt (fun v => a * c ^ n * iteratedDeriv n g (c * v))
        (a * c ^ n * (deriv (iteratedDeriv n g) (c * u) * (c * 1))) u :=
      (h1.comp u h2).const_mul (a * c ^ n)
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv, iteratedDeriv_succ]
    ring

/-- **(U4)**, the coefficients: if `g` is differentiable on `ball 0 ρ` and `σ ↦ σ⁻¹ + g σ` is
injective on the punctured disc, then `‖g⁽ⁿ⁾(0)/n!‖ ≤ 1/(ρⁿ⁺¹ √n)` for `n ≥ 1` (the area theorem
for `w ↦ ρ (w/ρ + g(ρ/w))`). -/
theorem hub_coeff_le {g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hg : DifferentiableOn ℂ g (ball 0 ρ))
    (hinj : InjOn (fun σ => σ⁻¹ + g σ) (ball 0 ρ \ {0})) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n g 0 / n.factorial‖ ≤ 1 / (ρ ^ (n + 1) * Real.sqrt n) := by
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hmem : ∀ u ∈ ball (0:ℂ) 1, (ρ:ℂ) * u ∈ ball (0:ℂ) ρ := by
    intro u hu
    rw [mem_ball_zero_iff] at hu ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    nlinarith [norm_nonneg u]
  have hF : DifferentiableOn ℂ (fun u => (ρ:ℂ) * g ((ρ:ℂ) * u)) (ball 0 1) := by
    intro u hu
    have h1 : DifferentiableAt ℂ g ((ρ:ℂ) * u) :=
      hg.differentiableAt (isOpen_ball.mem_nhds (hmem u hu))
    exact ((h1.comp u (differentiableAt_id.const_mul _)).const_mul _).differentiableWithinAt
  have hσ : ∀ w : ℂ, 1 < ‖w‖ → (ρ:ℂ) * w⁻¹ ∈ ball (0:ℂ) ρ \ {0} := by
    intro w hw
    refine ⟨hmem _ (inv_mem_ball hw), ?_⟩
    rw [mem_singleton_iff]
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; linarith
    exact mul_ne_zero hρ0 (inv_ne_zero hw0)
  have hrep : ∀ w : ℂ,
      w + (ρ:ℂ) * g ((ρ:ℂ) * w⁻¹) = ρ * (((ρ:ℂ) * w⁻¹)⁻¹ + g ((ρ:ℂ) * w⁻¹)) := by
    intro w
    rw [mul_add, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hρ0, one_mul]
  have hFinj : InjOn (fun w : ℂ => w + (fun u => (ρ:ℂ) * g ((ρ:ℂ) * u)) w⁻¹) {w | 1 < ‖w‖} := by
    intro w₁ hw₁ w₂ hw₂ heq
    simp only [Set.mem_setOf_eq] at hw₁ hw₂ heq
    rw [hrep w₁, hrep w₂] at heq
    have h3 := hinj (hσ w₁ hw₁) (hσ w₂ hw₂) (mul_left_cancel₀ hρ0 heq)
    exact inv_injective (mul_left_cancel₀ hρ0 h3)
  obtain ⟨hsum, hle⟩ := FixedSep.Area.area_theorem hF hFinj
  have hterm := (hsum.le_tsum n (fun j _ => by positivity)).trans hle
  beta_reduce at hterm
  have hscale : iteratedDeriv n (fun u => (ρ:ℂ) * g ((ρ:ℂ) * u)) 0 =
      (ρ:ℂ) * (ρ:ℂ) ^ n * iteratedDeriv n g 0 := by
    have := iteratedDeriv_scale isOpen_ball hg (ρ:ℂ) (ρ:ℂ) n (u := 0)
      (by rw [mul_zero]; exact mem_ball_self hρ)
    rwa [mul_zero] at this
  rw [hscale] at hterm
  set X := ‖iteratedDeriv n g 0 / n.factorial‖ with hX
  have hnorm : ‖(ρ:ℂ) * (ρ:ℂ) ^ n * iteratedDeriv n g 0 / n.factorial‖ = ρ ^ (n + 1) * X := by
    rw [hX, mul_div_assoc, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ, pow_succ]
    ring
  rw [hnorm] at hterm
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hρn : 0 < ρ ^ (n + 1) := pow_pos hρ _
  have hX0 : 0 ≤ X := norm_nonneg _
  rw [le_div_iff₀ (mul_pos hρn hsqpos)]
  have hY : (ρ ^ (n + 1) * X * Real.sqrt n) ^ 2 ≤ 1 := by
    calc (ρ ^ (n + 1) * X * Real.sqrt n) ^ 2 = (n:ℝ) * (ρ ^ (n + 1) * X) ^ 2 := by
          rw [mul_pow, hsq]; ring
      _ ≤ 1 := hterm
  have hY0 : 0 ≤ ρ ^ (n + 1) * X * Real.sqrt n := by positivity
  have := (pow_le_one_iff_of_nonneg hY0 two_ne_zero).1 hY
  calc X * (ρ ^ (n + 1) * Real.sqrt n) = ρ ^ (n + 1) * X * Real.sqrt n := by ring
    _ ≤ 1 := this

/-- The tail of a convergent series is bounded by a dominating tail. -/
theorem norm_sub_sum_range_le {f : ℕ → ℂ} {a : ℂ} (hf : HasSum f a) (k : ℕ) {b : ℕ → ℝ} {B : ℝ}
    (hb : HasSum (fun n => b (n + k)) B) (hfb : ∀ n, ‖f (n + k)‖ ≤ b (n + k)) :
    ‖a - ∑ i ∈ Finset.range k, f i‖ ≤ B :=
  ((hasSum_nat_add_iff' k).2 hf).norm_le_of_bounded hb hfb

theorem one_le_sqrt_succ (n : ℕ) : 1 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  have h := Real.sqrt_le_sqrt (show (1:ℝ) ≤ ((n + 1 : ℕ) : ℝ) by norm_cast; omega)
  rwa [Real.sqrt_one] at h

/-- **(U4)**, the value: under the hypotheses of `hub_coeff_le`, `‖g σ − g 0‖ ≤ 2 ‖σ‖/ρ²` for
`‖σ‖ ≤ ρ/2`. -/
theorem hub_sub_le {g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hg : DifferentiableOn ℂ g (ball 0 ρ))
    (hinj : InjOn (fun σ => σ⁻¹ + g σ) (ball 0 ρ \ {0})) {σ : ℂ} (hσ : ‖σ‖ ≤ ρ / 2) :
    ‖g σ - g 0‖ ≤ 2 * ‖σ‖ / ρ ^ 2 := by
  have hσB : σ ∈ ball (0:ℂ) ρ := by rw [mem_ball_zero_iff]; linarith
  have hT := Complex.hasSum_taylorSeries_on_ball hg hσB
  set t := ‖σ‖ / ρ with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by rw [ht, div_le_iff₀ hρ]; linarith
  have hgeom : HasSum (fun n : ℕ => t / ρ * t ^ n) (t / ρ * (1 - t)⁻¹) :=
    (hasSum_geometric_of_lt_one ht0 (by linarith)).mul_left (t / ρ)
  have hb : HasSum (fun n : ℕ => (fun m : ℕ => t ^ m / ρ) (n + 1)) (t / ρ * (1 - t)⁻¹) := by
    convert hgeom using 1
    funext n
    simp only
    rw [pow_succ]
    ring
  have hfb : ∀ n : ℕ,
      ‖(((n + 1).factorial : ℕ) : ℂ)⁻¹ • (σ - 0) ^ (n + 1) • iteratedDeriv (n + 1) g 0‖ ≤
        (fun m : ℕ => t ^ m / ρ) (n + 1) := by
    intro n
    have hc := hub_coeff_le hρ hg hinj (n := n + 1) (by omega)
    have hsq := one_le_sqrt_succ n
    have hρp : 0 < ρ ^ (n + 1 + 1) := pow_pos hρ _
    simp only [sub_zero, smul_eq_mul]
    calc ‖(((n + 1).factorial : ℕ) : ℂ)⁻¹ * (σ ^ (n + 1) * iteratedDeriv (n + 1) g 0)‖
        = ‖σ‖ ^ (n + 1) * ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ := by
          rw [norm_mul, norm_mul, norm_pow, norm_div, norm_inv]; ring
      _ ≤ ‖σ‖ ^ (n + 1) * (1 / (ρ ^ (n + 1 + 1) * Real.sqrt ((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ ‖σ‖ ^ (n + 1) * (1 / ρ ^ (n + 1 + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply one_div_le_one_div_of_le hρp
          nlinarith
      _ = t ^ (n + 1) / ρ := by
          rw [ht, div_pow, pow_succ ρ (n + 1)]
          field_simp
  have h := norm_sub_sum_range_le (b := fun m : ℕ => t ^ m / ρ) hT 1 hb hfb
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    iteratedDeriv_zero] at h
  calc ‖g σ - g 0‖ ≤ t / ρ * (1 - t)⁻¹ := h
    _ ≤ t / ρ * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
    _ = 2 * ‖σ‖ / ρ ^ 2 := by rw [ht]; ring

/-- **(U4)**, the derivative: under the hypotheses of `hub_coeff_le`, `‖g′ σ − g′ 0‖ ≤ 8 ‖σ‖/ρ³`
for `‖σ‖ ≤ ρ/2`. -/
theorem hub_deriv_sub_le {g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hg : DifferentiableOn ℂ g (ball 0 ρ))
    (hinj : InjOn (fun σ => σ⁻¹ + g σ) (ball 0 ρ \ {0})) {σ : ℂ} (hσ : ‖σ‖ ≤ ρ / 2) :
    ‖deriv g σ - deriv g 0‖ ≤ 8 * ‖σ‖ / ρ ^ 3 := by
  have hσB : σ ∈ ball (0:ℂ) ρ := by rw [mem_ball_zero_iff]; linarith
  have hT := Complex.hasSum_taylorSeries_on_ball (hg.deriv isOpen_ball) hσB
  set t := ‖σ‖ / ρ with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by rw [ht, div_le_iff₀ hρ]; linarith
  have htn : ‖t‖ < 1 := by rw [Real.norm_of_nonneg ht0]; linarith
  -- `∑ (m + 1) tᵐ/ρ² = (t/(1 − t)² + 1/(1 − t))/ρ²`
  have hS : HasSum (fun m : ℕ => ((m:ℝ) + 1) * t ^ m / ρ ^ 2)
      ((t / (1 - t) ^ 2 + (1 - t)⁻¹) / ρ ^ 2) := by
    have h := (hasSum_coe_mul_geometric_of_norm_lt_one htn).add
      (hasSum_geometric_of_lt_one ht0 (by linarith))
    convert h.div_const (ρ ^ 2) using 1
    funext m
    ring
  have hb := (hasSum_nat_add_iff' 1).2 hS
  have hfb : ∀ n : ℕ,
      ‖(((n + 1).factorial : ℕ) : ℂ)⁻¹ • (σ - 0) ^ (n + 1) • iteratedDeriv (n + 1) (deriv g) 0‖ ≤
        (fun m : ℕ => ((m:ℝ) + 1) * t ^ m / ρ ^ 2) (n + 1) := by
    intro n
    have hc := hub_coeff_le hρ hg hinj (n := n + 2) (by omega)
    have hsq := one_le_sqrt_succ (n + 1)
    have hρp : 0 < ρ ^ (n + 2 + 1) := pow_pos hρ _
    have hD : iteratedDeriv (n + 1) (deriv g) 0 = iteratedDeriv (n + 2) g 0 := by
      rw [← iteratedDeriv_succ']
    simp only [sub_zero, smul_eq_mul]
    rw [hD]
    have hfac0 : (((n + 1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
    have hfac : (((n + 2).factorial : ℕ) : ℂ) = (((n + 2 : ℕ) : ℂ)) * (((n + 1).factorial : ℕ) : ℂ) := by
      rw [Nat.factorial_succ (n + 1)]; push_cast; ring
    have hfac2 : (((n + 2).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (n + 2).factorial_ne_zero
    have e : (((n + 1).factorial : ℕ) : ℂ)⁻¹ * (σ ^ (n + 1) * iteratedDeriv (n + 2) g 0) =
        σ ^ (n + 1) * ((((n + 2 : ℕ) : ℂ)) * (iteratedDeriv (n + 2) g 0 / ((n + 2).factorial : ℂ))) := by
      have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
      rw [hfac]; field_simp
    rw [e, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    calc ‖σ‖ ^ (n + 1) * (((n + 2 : ℕ) : ℝ) * ‖iteratedDeriv (n + 2) g 0 / ((n + 2).factorial : ℂ)‖)
        ≤ ‖σ‖ ^ (n + 1) * (((n + 2 : ℕ) : ℝ) * (1 / (ρ ^ (n + 2 + 1) * Real.sqrt ((n + 1 + 1 : ℕ) : ℝ)))) := by
          gcongr
      _ ≤ ‖σ‖ ^ (n + 1) * (((n + 2 : ℕ) : ℝ) * (1 / ρ ^ (n + 2 + 1))) := by
          gcongr
          nlinarith
      _ = (fun m : ℕ => ((m:ℝ) + 1) * t ^ m / ρ ^ 2) (n + 1) := by
          simp only
          rw [ht, div_pow]
          push_cast
          field_simp
          ring
  have h := norm_sub_sum_range_le (b := fun m : ℕ => ((m:ℝ) + 1) * t ^ m / ρ ^ 2) hT 1 hb hfb
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    iteratedDeriv_zero, Nat.cast_zero, zero_add, one_mul] at h
  have key : t / (1 - t) ^ 2 + (1 - t)⁻¹ - 1 = t * (2 - t) / (1 - t) ^ 2 := by
    have : (1 - t) ≠ 0 := by intro h; linarith
    field_simp
    ring
  have hρ2 : 0 < ρ ^ 2 := by positivity
  calc ‖deriv g σ - deriv g 0‖ ≤ (t / (1 - t) ^ 2 + (1 - t)⁻¹) / ρ ^ 2 - 1 / ρ ^ 2 := h
    _ = (t * (2 - t) / (1 - t) ^ 2) / ρ ^ 2 := by rw [← key]; ring
    _ ≤ (8 * t) / ρ ^ 2 := by
        apply div_le_div_of_nonneg_right _ hρ2.le
        rw [div_le_iff₀ (by nlinarith)]
        nlinarith [mul_nonneg ht0 (mul_nonneg (sub_nonneg.2 ht1) (by linarith : (0:ℝ) ≤ 11 - 8 * t))]
    _ = 8 * ‖σ‖ / ρ ^ 3 := by rw [ht]; field_simp

end FixedSep.Germ

end Germ
