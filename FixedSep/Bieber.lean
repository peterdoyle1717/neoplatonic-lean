import FixedSep.Area

/-!
# Bieberbach, Koebe, growth and distortion, and the cores of (U1) and (U2) (blueprint nodes C2–C3)

G1 spec `notes/g1-specs/2026-10-18-fixedsep-bieber.md` (APPROVE WITH FIXES; the fixes in its §7).

For `f` differentiable and injective on the unit disc with `f 0 = 0` and `f′ 0 = 1`:

* Bieberbach's inequality `‖f″(0)/2‖ ≤ 2` (`bieberbach_two`): C1's `area_theorem` for the exterior map of the odd
  square root `z ψ(z²)`, `ψ² = f(z)/z`.
* Koebe's quarter theorem (`koebe_quarter`): Bieberbach for `f` and for its Koebe transform `c f/(c − f)`.
* `f′ ≠ 0`, on any open set (`deriv_ne_zero_of_injOn`): local roots of `f − f(z₀)` and the open mapping theorem.
* Distortion and growth with the constant `exp(4ρ/(1−ρ))` for `‖z‖ ≤ ρ < 1` (`deriv_distortion`, `growth`).
* The chord discrepancy `|log‖f z‖ − log‖z‖ − ½ log‖f′ z‖| ≤ 288‖z‖²` for `0 < ‖z‖ ≤ 1/16` (`chord_discrepancy`):
  `B = (f(z)/z) exp(−L/2)`, with `exp ∘ L = f′` and `L(0) = 0`, has `B(0) = 1` and `B′(0) = 0`, and a second-order
  Schwarz lemma (`norm_le_of_vanish_two`) bounds `B − 1`.

Through `normalizeOn`, for `Z` differentiable and injective on `ball x r`: `‖Z″(x)‖ ≤ (4/r)‖Z′(x)‖`
(`norm_iteratedDeriv_two_le`); the core of (U2), `|log‖Z′ y‖ − log‖Z′ x‖| ≤ 4ρ/(r − ρ)` for `ρ = ‖y − x‖ < r`
(`abs_log_norm_deriv_sub_le`, and `norm_log_deriv_sub_le` for a logarithm of `Z′`); the core of (U1), the two-point
form `≤ 288(‖y − x‖/r)²` for `0 < ‖y − x‖ ≤ r/16` (`abs_chord_le`). Bieberbach's `2` and Koebe's `1/4` are sharp
(the Koebe function, `FixedSep.BieberTests`), and so is the `4/r` above (the Koebe function at `x = 0`, `r = 1`); the
other constants are not optimized.
-/

section Bieber

set_option autoImplicit false

open Complex Metric Set Filter Topology

namespace FixedSep.Bieber

/-- `z ↦ z²` maps the unit disc into itself. -/
theorem sq_mem_ball {u : ℂ} (hu : u ∈ ball (0:ℂ) 1) : u ^ 2 ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff] at hu ⊢
  rw [norm_pow]
  nlinarith [norm_nonneg u]

/-- `w ↦ 1/w` maps the exterior of the unit disc into the disc. -/
theorem inv_mem_ball {w : ℂ} (hw : 1 < ‖w‖) : w⁻¹ ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_inv]
  exact inv_lt_one_of_one_lt₀ hw

/-- `iteratedDeriv 2 g z = g″(z)`. -/
theorem iteratedDeriv_two (g : ℂ → ℂ) (z : ℂ) : iteratedDeriv 2 g z = deriv (deriv g) z := by
  rw [show (2:ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- `f″(0) = 2 (dslope f 0)′(0)`. -/
theorem iteratedDeriv_two_eq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) :
    iteratedDeriv 2 f 0 = 2 * deriv (dslope f 0) 0 := by
  have hB : ball (0:ℂ) 1 ∈ 𝓝 (0:ℂ) := ball_mem_nhds 0 one_pos
  set φ := dslope f 0 with hφdef
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := (Complex.differentiableOn_dslope hB).2 hf
  have hφd' : DifferentiableOn ℂ (deriv φ) (ball 0 1) := hφd.deriv isOpen_ball
  have hfφ : ∀ z, f z = f 0 + z * φ z := fun z => by
    have := sub_smul_dslope f 0 z
    rw [sub_zero, smul_eq_mul] at this
    linear_combination -this
  have hderf : deriv f =ᶠ[𝓝 0] fun z => φ z + z * deriv φ z := by
    filter_upwards [hB] with z hz
    have h := ((hasDerivAt_id' (x := z)).fun_mul
      (hφd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).const_add (f 0)
    have hfeq : f = fun y => f 0 + y * φ y := funext hfφ
    rw [hfeq]
    exact h.deriv.trans (by ring)
  have hd2 : HasDerivAt (fun z => φ z + z * deriv φ z)
      (deriv φ 0 + (1 * deriv φ 0 + 0 * deriv (deriv φ) 0)) 0 :=
    (hφd.differentiableAt hB).hasDerivAt.add
      ((hasDerivAt_id' (x := (0:ℂ))).fun_mul (hφd'.differentiableAt hB).hasDerivAt)
  rw [show (2:ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderf.deriv_eq,
    hd2.deriv]
  ring

/-- If `exp ∘ L = g` on an open set, then `g′ = g L′` there. -/
theorem deriv_eq_mul_of_exp_eq {L g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hL : DifferentiableOn ℂ L U) (hLg : ∀ z ∈ U, exp (L z) = g z) {z : ℂ} (hz : z ∈ U) :
    deriv g z = g z * deriv L z := by
  have hzn := hU.mem_nhds hz
  have h1 : HasDerivAt (fun w => exp (L w)) (exp (L z) * deriv L z) z :=
    ((hL.differentiableAt hzn).hasDerivAt).cexp
  have h2 : (fun w => exp (L w)) =ᶠ[𝓝 z] g := Filter.eventually_of_mem hzn hLg
  rw [← h2.deriv_eq, h1.deriv, hLg z hz]

/-- On a ball, a nonvanishing differentiable function has a differentiable logarithm. -/
theorem exists_log {φ : ℂ → ℂ} {c : ℂ} {r : ℝ} (hφ : DifferentiableOn ℂ φ (ball c r))
    (hne : ∀ z ∈ ball c r, φ z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball c r) ∧ ∀ z ∈ ball c r, exp (L z) = φ z := by
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨0, fun z hz => ?_, fun z hz => ?_⟩ <;> simp [ball_eq_empty.2 hr] at hz
  have hc : c ∈ ball c r := mem_ball_self hr
  have hg : DifferentiableOn ℂ (fun z => deriv φ z / φ z) (ball c r) :=
    (hφ.deriv isOpen_ball).div hφ hne
  obtain ⟨L, hL0, hL⟩ := (hg.isExactOn_ball).with_val_at c (log (φ c))
  have hd : ∀ z ∈ ball c r, HasDerivAt (fun z => φ z * exp (-L z)) 0 z := by
    intro z hz
    have h1 : HasDerivAt φ (deriv φ z) z :=
      (hφ.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 := ((hL z hz).neg).cexp
    convert h1.mul h2 using 1
    field_simp [hne z hz]
    ring
  refine ⟨L, fun z hz => (hL z hz).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩
  have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz hc
  simp only [hL0, exp_neg, exp_log (hne c hc), mul_inv_cancel₀ (hne c hc)] at this
  field_simp at this
  exact this.symm

/-- On the unit disc, a nonvanishing differentiable function with value `1` at `0` has a
differentiable square root with value `1` at `0`. -/
theorem exists_sqrt {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hne : ∀ z ∈ ball (0:ℂ) 1, φ z ≠ 0) (h0 : φ 0 = 1) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ (∀ z ∈ ball (0:ℂ) 1, ψ z ^ 2 = φ z) ∧ ψ 0 = 1 := by
  obtain ⟨L, hLd, hL⟩ := exists_log hφ hne
  have h00 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  refine ⟨fun z => exp ((L z - L 0) / 2),
    fun z hz => (((hLd z hz).sub_const _).div_const 2).cexp, fun z hz => ?_, by simp⟩
  rw [← exp_nat_mul, show ((2:ℕ):ℂ) * ((L z - L 0) / 2) = L z - L 0 by push_cast; ring, exp_sub,
    hL z hz, hL 0 h00, h0, div_one]

/-- **Bieberbach's inequality** for the second coefficient: if `f` is differentiable and injective on
the unit disc with `f 0 = 0` and `f′ 0 = 1`, then `|f″(0)/2| ≤ 2`. -/
theorem bieberbach_two {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) (h0 : f 0 = 0) (h1 : deriv f 0 = 1) :
    ‖iteratedDeriv 2 f 0 / 2‖ ≤ 2 := by
  have hB : ball (0:ℂ) 1 ∈ 𝓝 (0:ℂ) := ball_mem_nhds 0 one_pos
  have h00 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  -- `f z = z φ(z)`
  set φ := dslope f 0 with hφdef
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := (Complex.differentiableOn_dslope hB).2 hf
  have hfφ : ∀ z, f z = z * φ z := fun z => by
    have := sub_smul_dslope f 0 z
    rw [sub_zero, h0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hφ0 : φ 0 = 1 := by rw [hφdef, dslope_same, h1]
  have hφne : ∀ z ∈ ball (0:ℂ) 1, φ z ≠ 0 := by
    intro z hz hz0
    by_cases hz' : z = 0
    · rw [hz', hφ0] at hz0
      exact one_ne_zero hz0
    · exact hz' (hinj hz h00 (by rw [hfφ z, hz0, mul_zero, h0]))
  -- a square root `ψ` of `φ`, and `ψ s = 1 + s χ(s)`
  obtain ⟨ψ, hψd, hψsq, hψ0⟩ := exists_sqrt hφd hφne hφ0
  have hψne : ∀ z ∈ ball (0:ℂ) 1, ψ z ≠ 0 := fun z hz h =>
    hφne z hz (by rw [← hψsq z hz, h]; ring)
  set χ := dslope ψ 0 with hχdef
  have hχd : DifferentiableOn ℂ χ (ball 0 1) := (Complex.differentiableOn_dslope hB).2 hψd
  have hψχ : ∀ s, ψ s = 1 + s * χ s := fun s => by
    have := sub_smul_dslope ψ 0 s
    rw [sub_zero, hψ0, smul_eq_mul] at this
    linear_combination -this
  -- the odd square root `z ψ(z²)` of `f(z²)` is injective on the disc
  have hh : InjOn (fun z => z * ψ (z ^ 2)) (ball 0 1) := by
    intro a ha b hb hab
    simp only at hab
    have hfa : f (a ^ 2) = (a * ψ (a ^ 2)) ^ 2 := by
      rw [hfφ, mul_pow, hψsq _ (sq_mem_ball ha)]
    have hfb : f (b ^ 2) = (b * ψ (b ^ 2)) ^ 2 := by
      rw [hfφ, mul_pow, hψsq _ (sq_mem_ball hb)]
    have hab2 : a ^ 2 = b ^ 2 :=
      hinj (sq_mem_ball ha) (sq_mem_ball hb) (by rw [hfa, hfb, hab])
    have hprod : (a - b) * (a + b) = 0 := by linear_combination hab2
    rcases mul_eq_zero.1 hprod with h | h
    · linear_combination h
    · have hb' : b = -a := by linear_combination h
      rw [hb', neg_sq] at hab
      have ha0 : a * ψ (a ^ 2) = 0 := by linear_combination hab / 2
      rcases mul_eq_zero.1 ha0 with h' | h'
      · rw [hb', h', neg_zero]
      · exact absurd h' (hψne _ (sq_mem_ball ha))
  -- the exterior function `F u = u K(u)`, `K u = −χ(u²)/ψ(u²)`, so that `w + F(1/w) = 1/(w⁻¹ ψ(w⁻²))`
  set K : ℂ → ℂ := fun u => -χ (u ^ 2) / ψ (u ^ 2) with hKdef
  set F : ℂ → ℂ := fun u => u * K u with hFdef
  have hKd : DifferentiableOn ℂ K (ball 0 1) :=
    (hχd.comp (differentiableOn_pow 2) (fun u hu => sq_mem_ball hu)).neg.div
      (hψd.comp (differentiableOn_pow 2) (fun u hu => sq_mem_ball hu))
      (fun u hu => hψne _ (sq_mem_ball hu))
  have hFd : DifferentiableOn ℂ F (ball 0 1) := differentiableOn_id.mul hKd
  have hext : ∀ w : ℂ, 1 < ‖w‖ → w + F w⁻¹ = (w⁻¹ * ψ (w⁻¹ ^ 2))⁻¹ := by
    intro w hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hw
      linarith
    have hD := hψne _ (sq_mem_ball (inv_mem_ball hw))
    simp only [hFdef, hKdef]
    rw [hψχ (w⁻¹ ^ 2)] at hD ⊢
    set c := χ (w⁻¹ ^ 2)
    set D := 1 + w⁻¹ ^ 2 * c with hDdef
    have e : (w⁻¹ * D) * (w + w⁻¹ * (-c / D)) = 1 := by
      have h1 : w⁻¹ * D * (w + w⁻¹ * (-c / D)) = D * (w⁻¹ * w) - w⁻¹ ^ 2 * c * (D / D) := by ring
      rw [h1, div_self hD, inv_mul_cancel₀ hw0, hDdef]
      ring
    exact (inv_eq_of_mul_eq_one_right e).symm
  have hinjF : InjOn (fun w : ℂ => w + F w⁻¹) {w | 1 < ‖w‖} := by
    intro w hw w' hw' he
    have hw1 : 1 < ‖w‖ := hw
    have hw1' : 1 < ‖w'‖ := hw'
    simp only at he
    rw [hext w hw1, hext w' hw1'] at he
    exact inv_inj.1 (hh (inv_mem_ball hw1) (inv_mem_ball hw1') (inv_inj.1 he))
  -- the area theorem at `n = 1`
  obtain ⟨hs, hle⟩ := FixedSep.Area.area_theorem hFd hinjF
  have h1le : ‖deriv F 0‖ ^ 2 ≤ 1 := by
    have := (hs.le_tsum 1 (fun j _ => by positivity)).trans hle
    simpa [iteratedDeriv_one] using this
  -- `F′(0) = K(0) = −χ(0) = −ψ′(0) = −φ′(0)/2` and `f″(0) = 2 φ′(0)`
  have hFder : HasDerivAt F (K 0) 0 := by
    rw [hFdef]
    simpa using (hasDerivAt_id' (x := (0:ℂ))).mul (hKd.differentiableAt hB).hasDerivAt
  have hK0v : K 0 = -χ 0 := by simp [hKdef, hψ0]
  have hφ' : HasDerivAt φ (2 * deriv ψ 0) 0 := by
    have hp := ((hψd.differentiableAt hB).hasDerivAt).fun_pow 2
    have heq : φ =ᶠ[𝓝 0] fun x => ψ x ^ 2 :=
      Filter.eventually_of_mem hB (fun z hz => (hψsq z hz).symm)
    simpa [hψ0] using hp.congr_of_eventuallyEq heq
  have hFv : deriv F 0 = -(deriv φ 0 / 2) := by
    rw [hFder.deriv, hK0v, hχdef, dslope_same, hφ'.deriv]
    ring
  have hf2 : iteratedDeriv 2 f 0 = 2 * deriv φ 0 := iteratedDeriv_two_eq hf
  have hkey : iteratedDeriv 2 f 0 / 2 = -2 * deriv F 0 := by rw [hf2, hFv]; ring
  rw [hkey, norm_mul, norm_neg]
  have h2 : ‖(2:ℂ)‖ = 2 := by simp
  rw [h2]
  nlinarith [norm_nonneg (deriv F 0)]

/-- **Koebe's quarter theorem**: a normalized injective differentiable map of the unit disc covers
the disc of radius `1/4`. -/
theorem koebe_quarter {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) (h0 : f 0 = 0) (h1 : deriv f 0 = 1) :
    ball (0:ℂ) (1/4) ⊆ f '' ball 0 1 := by
  intro c hc
  by_contra hcf
  have hB : ball (0:ℂ) 1 ∈ 𝓝 (0:ℂ) := ball_mem_nhds 0 one_pos
  have h00 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hcf ⟨0, h00, h0⟩
  have hne : ∀ z ∈ ball (0:ℂ) 1, c - f z ≠ 0 := fun z hz h =>
    hcf ⟨z, hz, (sub_eq_zero.1 h).symm⟩
  -- `g = c f/(c − f) = f k` with `k = c/(c − f)`
  set k : ℂ → ℂ := fun z => c / (c - f z) with hkdef
  set g : ℂ → ℂ := fun z => f z * k z with hgdef
  have hkd : DifferentiableOn ℂ k (ball 0 1) :=
    (differentiableOn_const c).div ((differentiableOn_const c).sub hf) hne
  have hgd : DifferentiableOn ℂ g (ball 0 1) := hf.mul hkd
  have hginj : InjOn g (ball 0 1) := by
    intro a ha b hb hab
    have e : ∀ z ∈ ball (0:ℂ) 1, g z = c ^ 2 / (c - f z) - c := by
      intro z hz
      simp only [hgdef, hkdef]
      rw [eq_sub_iff_add_eq, mul_div_assoc', div_add' _ _ _ (hne z hz)]
      congr 1
      ring
    rw [e a ha, e b hb, sub_left_inj, div_eq_div_iff (hne a ha) (hne b hb)] at hab
    have h2 : c ^ 2 * (f a - f b) = 0 := by linear_combination hab
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (pow_ne_zero 2 hc0)
    · exact hinj ha hb (sub_eq_zero.1 h)
  -- values and derivatives at `0`
  have hf' : HasDerivAt f 1 0 := h1 ▸ (hf.differentiableAt hB).hasDerivAt
  have hk0 : k 0 = 1 := by simp [hkdef, h0, hc0]
  have hk' : HasDerivAt k (1 / c) 0 := by
    have h := (hasDerivAt_const (0:ℂ) c).div (hf'.const_sub c) (hne 0 h00)
    convert h using 1
    simp only [h0, sub_zero]
    rw [div_eq_div_iff hc0 (pow_ne_zero 2 hc0)]
    ring
  have hg0 : g 0 = 0 := by simp [hgdef, h0]
  have hgder : HasDerivAt g (1 * k 0 + f 0 * (1 / c)) 0 := hf'.fun_mul hk'
  have hgd1 : deriv g 0 = 1 := by
    rw [hgder.deriv, hk0, h0]
    ring
  have hfd' : DifferentiableOn ℂ (deriv f) (ball 0 1) := hf.deriv isOpen_ball
  have hkd' : DifferentiableOn ℂ (deriv k) (ball 0 1) := hkd.deriv isOpen_ball
  have hderg : deriv g =ᶠ[𝓝 0] fun z => deriv f z * k z + f z * deriv k z := by
    filter_upwards [hB] with z hz
    have hz' := isOpen_ball.mem_nhds hz
    exact ((hf.differentiableAt hz').hasDerivAt.fun_mul (hkd.differentiableAt hz').hasDerivAt).deriv
  have hg2 : iteratedDeriv 2 g 0 = iteratedDeriv 2 f 0 + 2 * (1 / c) := by
    have hd2 : HasDerivAt (fun z => deriv f z * k z + f z * deriv k z)
        ((deriv (deriv f) 0 * k 0 + deriv f 0 * deriv k 0) +
          (deriv f 0 * deriv k 0 + f 0 * deriv (deriv k) 0)) 0 :=
      ((hfd'.differentiableAt hB).hasDerivAt.fun_mul (hkd.differentiableAt hB).hasDerivAt).add
        ((hf.differentiableAt hB).hasDerivAt.fun_mul (hkd'.differentiableAt hB).hasDerivAt)
    rw [show (2:ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ,
      iteratedDeriv_one, hderg.deriv_eq, hd2.deriv, hk0, h1, h0, hk'.deriv]
    ring
  -- Bieberbach for `g` and for `f`
  have hbg := bieberbach_two hgd hginj hg0 hgd1
  have hbf := bieberbach_two hf hinj h0 h1
  rw [hg2] at hbg
  have hc4 : ‖1 / c‖ ≤ 4 := by
    have e : 1 / c = (iteratedDeriv 2 f 0 + 2 * (1 / c)) / 2 - iteratedDeriv 2 f 0 / 2 := by ring
    rw [e]
    calc _ ≤ ‖(iteratedDeriv 2 f 0 + 2 * (1 / c)) / 2‖ + ‖iteratedDeriv 2 f 0 / 2‖ :=
          norm_sub_le _ _
      _ ≤ 2 + 2 := add_le_add hbg hbf
      _ = 4 := by norm_num
  have hcn : ‖c‖ < 1 / 4 := mem_ball_zero_iff.1 hc
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
  rw [norm_div, norm_one, div_le_iff₀ hcpos] at hc4
  linarith

/-- A differentiable function that is injective on an open set has nonvanishing derivative there. -/
theorem deriv_ne_zero_of_injOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    deriv f z₀ ≠ 0 := by
  intro hd
  have han : AnalyticAt ℂ f z₀ := hf.analyticAt (hU.mem_nhds hz₀)
  have han' : AnalyticAt ℂ (fun z => f z - f z₀) z₀ := han.sub analyticAt_const
  have hloc : ∀ z ∈ U, f z - f z₀ = 0 → z = z₀ := fun z hz h => hinj hz hz₀ (sub_eq_zero.1 h)
  -- the order of `f − f z₀` at `z₀` is finite
  have htop : analyticOrderAt (fun z => f z - f z₀) z₀ ≠ ⊤ := by
    intro h
    rw [analyticOrderAt_eq_top] at h
    obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (hU.eventually_mem hz₀))
    have hz1 : z₀ + ((ε / 2 : ℝ) : ℂ) ∈ ball z₀ ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      linarith
    obtain ⟨h1, h2⟩ := hεs _ hz1
    have h3 := hloc _ h2 h1
    have h4 : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination h3
    have h5 : ε / 2 = 0 := by exact_mod_cast h4
    linarith
  set n := analyticOrderNatAt (fun z => f z - f z₀) z₀ with hn
  -- the order is at least `2`, since `f′ z₀ = 0`
  have hn2 : 2 ≤ n := by
    have hsum := han.analyticOrderAt_deriv_add_one
    have hder : analyticOrderAt (deriv f) z₀ ≠ 0 := by
      rw [analyticOrderAt_ne_zero]
      exact ⟨han.deriv, hd⟩
    have h1 : (1 : ℕ∞) ≤ analyticOrderAt (deriv f) z₀ := ENat.one_le_iff_ne_zero.2 hder
    have h2 : ((2 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
      rw [hn, Nat.cast_analyticOrderNatAt htop, ← hsum]
      calc ((2 : ℕ) : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ analyticOrderAt (deriv f) z₀ + 1 := add_le_add h1 (le_refl 1)
    exact_mod_cast h2
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  -- `f z − f z₀ = (z − z₀)ⁿ g z` with `g` nonvanishing, on a ball
  obtain ⟨g, hga, hg0, hfg⟩ := han'.analyticOrderAt_ne_top.1 htop
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ f z - f z₀ = (z - z₀) ^ n * g z ∧ g z ≠ 0 ∧
      DifferentiableAt ℂ g z := by
    filter_upwards [hU.mem_nhds hz₀, hfg, hga.continuousAt.eventually_ne hg0,
      hga.eventually_analyticAt] with z hz h1 h2 h3
    exact ⟨hz, by rw [h1, smul_eq_mul], h2, h3.differentiableAt⟩
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1 hev
  -- an `n`-th root of `g`, and `f − f z₀ = sⁿ` with `s z = (z − z₀) g(z)^{1/n}`
  obtain ⟨L, hLd, hL⟩ := exists_log (φ := g) (c := z₀) (r := δ)
    (fun z hz => (hδs z hz).2.2.2.differentiableWithinAt) (fun z hz => (hδs z hz).2.2.1)
  set s : ℂ → ℂ := fun z => (z - z₀) * exp (L z / n) with hsdef
  have hsn : ∀ z ∈ ball z₀ δ, f z - f z₀ = s z ^ n := by
    intro z hz
    simp only [hsdef, mul_pow, ← exp_nat_mul]
    rw [show (n : ℂ) * (L z / n) = L z by field_simp, hL z hz]
    exact (hδs z hz).2.1
  have hsd : DifferentiableOn ℂ s (ball z₀ δ) :=
    (differentiableOn_id.sub_const z₀).mul (fun z hz => ((hLd z hz).div_const _).cexp)
  have hs0 : s z₀ = 0 := by simp [hsdef]
  -- `s` is open at `z₀`
  have hsa : AnalyticAt ℂ s z₀ := hsd.analyticAt (ball_mem_nhds z₀ hδ)
  have hopen : 𝓝 (s z₀) ≤ map s (𝓝 z₀) := by
    refine hsa.eventually_constant_or_nhds_le_map_nhds.resolve_left fun h => ?_
    obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (ball_mem_nhds z₀ hδ))
    have hz1 : z₀ + ((min ε δ / 2 : ℝ) : ℂ) ∈ ball z₀ (min ε δ) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos (lt_min hε hδ))]
      linarith [lt_min hε hδ]
    have hz1ε : z₀ + ((min ε δ / 2 : ℝ) : ℂ) ∈ ball z₀ ε := ball_subset_ball (min_le_left _ _) hz1
    obtain ⟨h1, h2⟩ := hεs _ hz1ε
    have h3 : f (z₀ + ((min ε δ / 2 : ℝ) : ℂ)) - f z₀ = 0 := by
      rw [hsn _ h2, h1, hs0, zero_pow (by omega)]
    have h4 := hloc _ (hδs _ h2).1 h3
    have h5 : ((min ε δ / 2 : ℝ) : ℂ) = 0 := by linear_combination h4
    have h6 : min ε δ / 2 = 0 := by exact_mod_cast h5
    linarith [lt_min hε hδ]
  have himg : s '' ball z₀ δ ∈ 𝓝 (0 : ℂ) := hs0 ▸ hopen (image_mem_map (ball_mem_nhds z₀ hδ))
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 himg
  -- two distinct values `a`, `ω a` with equal `n`-th powers
  set ω : ℂ := exp (2 * Real.pi * I / n) with hωdef
  have hω := Complex.isPrimitiveRoot_exp n (by omega)
  have hωn : ω ^ n = 1 := hω.pow_eq_one
  have hω1 : ω ≠ 1 := hω.ne_one (by omega)
  have hωnorm : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hωn (by omega)
  set a : ℂ := ((ε / 2 : ℝ) : ℂ) with hadef
  have ha : ‖a‖ = ε / 2 := by
    rw [hadef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha
    linarith
  have haε : a ∈ ball (0:ℂ) ε := by rw [mem_ball_zero_iff, ha]; linarith
  have hbε : ω * a ∈ ball (0:ℂ) ε := by rw [mem_ball_zero_iff, norm_mul, hωnorm, one_mul, ha]; linarith
  obtain ⟨z₁, hz₁, hs₁⟩ := hεs haε
  obtain ⟨z₂, hz₂, hs₂⟩ := hεs hbε
  have heq : f z₁ = f z₂ := by
    have e1 := hsn z₁ hz₁
    have e2 := hsn z₂ hz₂
    rw [hs₁] at e1
    rw [hs₂, mul_pow, hωn, one_mul] at e2
    linear_combination e1 - e2
  have hz : z₁ = z₂ := hinj (hδs z₁ hz₁).1 (hδs z₂ hz₂).1 heq
  have hab : a = ω * a := by
    calc a = s z₁ := hs₁.symm
      _ = s z₂ := by rw [hz]
      _ = ω * a := hs₂
  have : (ω - 1) * a = 0 := by linear_combination -hab
  rcases mul_eq_zero.1 this with h | h
  · exact hω1 (sub_eq_zero.1 h)
  · exact ha0 h

/-- The normalization of `Z` on `ball x r`: `ζ ↦ (Z (x + r ζ) − Z x)/(r Z′(x))`. -/
noncomputable def normalizeOn (Z : ℂ → ℂ) (x : ℂ) (r : ℝ) : ℂ → ℂ :=
  fun ζ => (Z (x + r * ζ) - Z x) / (r * deriv Z x)

/-- `ζ ↦ x + r ζ` maps the unit disc into `ball x r`. -/
theorem affine_mem_ball {x ζ : ℂ} {r : ℝ} (hr : 0 < r) (hζ : ζ ∈ ball (0:ℂ) 1) :
    x + r * ζ ∈ ball x r := by
  rw [mem_ball_zero_iff] at hζ
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr]
  nlinarith

/-- The normalization of a function differentiable and injective on `ball x r` is differentiable and
injective on the unit disc, vanishes at `0`, and has derivative `Z′(x + r ζ)/Z′(x)` at `ζ`. -/
theorem normalizeOn_spec {Z : ℂ → ℂ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hZ : DifferentiableOn ℂ Z (ball x r)) (hinj : InjOn Z (ball x r)) :
    DifferentiableOn ℂ (normalizeOn Z x r) (ball 0 1) ∧ InjOn (normalizeOn Z x r) (ball 0 1) ∧
      normalizeOn Z x r 0 = 0 ∧
      ∀ ζ ∈ ball (0:ℂ) 1, HasDerivAt (normalizeOn Z x r) (deriv Z (x + r * ζ) / deriv Z x) ζ := by
  have hc : deriv Z x ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hZ hinj (mem_ball_self hr)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrc : (r : ℂ) * deriv Z x ≠ 0 := mul_ne_zero hr0 hc
  have hA : ∀ ζ, HasDerivAt (fun ζ => x + r * ζ) (r : ℂ) ζ := fun ζ => by
    have h := ((hasDerivAt_id' (x := ζ)).const_mul (r : ℂ)).const_add x
    rw [mul_one] at h
    exact h
  have hder : ∀ ζ ∈ ball (0:ℂ) 1,
      HasDerivAt (normalizeOn Z x r) (deriv Z (x + r * ζ) / deriv Z x) ζ := by
    intro ζ hζ
    have hZd : HasDerivAt Z (deriv Z (x + r * ζ)) (x + r * ζ) :=
      (hZ.differentiableAt (isOpen_ball.mem_nhds (affine_mem_ball hr hζ))).hasDerivAt
    have h := ((hZd.comp ζ (hA ζ)).sub_const (Z x)).div_const ((r:ℂ) * deriv Z x)
    have e : deriv Z (x + r * ζ) * ↑r / (↑r * deriv Z x) = deriv Z (x + r * ζ) / deriv Z x := by
      rw [mul_comm (deriv Z (x + r * ζ)), mul_div_mul_left _ _ hr0]
    rw [e] at h
    exact h
  refine ⟨fun ζ hζ => (hder ζ hζ).differentiableAt.differentiableWithinAt, ?_,
    by simp [normalizeOn], hder⟩
  intro a ha b hb hab
  have h0 : (Z (x + r * a) - Z x) / (↑r * deriv Z x) =
      (Z (x + r * b) - Z x) / (↑r * deriv Z x) := hab
  rw [div_left_inj' hrc, sub_left_inj] at h0
  have h2 := hinj (affine_mem_ball hr ha) (affine_mem_ball hr hb) h0
  have h3 : (r:ℂ) * (a - b) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd h hr0
  · exact sub_eq_zero.1 h

/-- The normalization has derivative `1` at `0`. -/
theorem deriv_normalizeOn_zero {Z : ℂ → ℂ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hZ : DifferentiableOn ℂ Z (ball x r)) (hinj : InjOn Z (ball x r)) :
    deriv (normalizeOn Z x r) 0 = 1 := by
  have hc : deriv Z x ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hZ hinj (mem_ball_self hr)
  rw [((normalizeOn_spec hr hZ hinj).2.2.2 0 (mem_ball_self one_pos)).deriv,
    show x + (r:ℂ) * 0 = x by ring]
  exact div_self hc

/-- **Bieberbach on a ball**: if `Z` is differentiable and injective on `ball x r`, then
`‖Z″(x)‖ ≤ (4/r) ‖Z′(x)‖`. -/
theorem norm_iteratedDeriv_two_le {Z : ℂ → ℂ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hZ : DifferentiableOn ℂ Z (ball x r)) (hinj : InjOn Z (ball x r)) :
    ‖iteratedDeriv 2 Z x‖ ≤ 4 / r * ‖deriv Z x‖ := by
  have hx : x ∈ ball x r := mem_ball_self hr
  have hc : deriv Z x ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hZ hinj hx
  obtain ⟨hfd, hfinj, hf0, hfder⟩ := normalizeOn_spec hr hZ hinj
  have hf1 := deriv_normalizeOn_zero hr hZ hinj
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
  have hf2 : iteratedDeriv 2 (normalizeOn Z x r) 0 = deriv (deriv Z) x * r / deriv Z x := by
    rw [iteratedDeriv_two, hdf.deriv_eq, hd2.deriv]
  have hb := bieberbach_two hfd hfinj hf0 hf1
  rw [hf2] at hb
  rw [iteratedDeriv_two]
  have hcn : 0 < ‖deriv Z x‖ := norm_pos_iff.2 hc
  have e : ‖deriv (deriv Z) x * ↑r / deriv Z x / 2‖ =
      ‖deriv (deriv Z) x‖ * r / ‖deriv Z x‖ / 2 := by
    rw [norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    norm_num
  rw [e, div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_le_iff₀ hcn] at hb
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  linarith

/-- **(U2), analytic core**: if `Z` is differentiable and injective on `ball x r` and `L` is a
logarithm of `Z′` there, then `‖L y − L x‖ ≤ 4 ‖y − x‖/(r − ‖y − x‖)` for `‖y − x‖ < r`. -/
theorem norm_log_deriv_sub_le {Z L : ℂ → ℂ} {x y : ℂ} {r : ℝ}
    (hZ : DifferentiableOn ℂ Z (ball x r)) (hinj : InjOn Z (ball x r))
    (hL : DifferentiableOn ℂ L (ball x r)) (hLZ : ∀ z ∈ ball x r, exp (L z) = deriv Z z)
    (hy : ‖y - x‖ < r) :
    ‖L y - L x‖ ≤ 4 * ‖y - x‖ / (r - ‖y - x‖) := by
  set ρ := ‖y - x‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hrρ : 0 < r - ρ := by linarith
  have hsub : closedBall x ρ ⊆ ball x r := closedBall_subset_ball hy
  have hbound : ∀ z ∈ closedBall x ρ, ‖deriv L z‖ ≤ 4 / (r - ρ) := by
    intro z hz
    have hzr := hsub hz
    have hball : ball z (r - ρ) ⊆ ball x r := by
      intro w hw
      rw [mem_ball] at hw ⊢
      rw [mem_closedBall] at hz
      calc dist w x ≤ dist w z + dist z x := dist_triangle _ _ _
        _ < r := by linarith
    have h := norm_iteratedDeriv_two_le hrρ (hZ.mono hball) (hinj.mono hball)
    rw [iteratedDeriv_two] at h
    have hc : deriv Z z ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hZ hinj hzr
    have e := deriv_eq_mul_of_exp_eq isOpen_ball hL hLZ hzr
    have hLz : deriv L z = deriv (deriv Z) z / deriv Z z := by
      rw [e]
      field_simp
    rw [hLz, norm_div, div_le_iff₀ (norm_pos_iff.2 hc)]
    exact h
  have := (convex_closedBall x ρ).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hL.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) hbound
    (mem_closedBall_self hρ0) (by rw [mem_closedBall, dist_eq_norm, hρ])
  calc ‖L y - L x‖ ≤ 4 / (r - ρ) * ‖y - x‖ := this
    _ = 4 * ρ / (r - ρ) := by rw [← hρ]; ring

/-- **(U2)**: if `Z` is differentiable and injective on `ball x r` and `‖y − x‖ < r`, then
`|log ‖Z′ y‖ − log ‖Z′ x‖| ≤ 4 ‖y − x‖/(r − ‖y − x‖)`. -/
theorem abs_log_norm_deriv_sub_le {Z : ℂ → ℂ} {x y : ℂ} {r : ℝ}
    (hZ : DifferentiableOn ℂ Z (ball x r)) (hinj : InjOn Z (ball x r)) (hy : ‖y - x‖ < r) :
    |Real.log ‖deriv Z y‖ - Real.log ‖deriv Z x‖| ≤ 4 * ‖y - x‖ / (r - ‖y - x‖) := by
  have hne : ∀ z ∈ ball x r, deriv Z z ≠ 0 := fun z hz =>
    deriv_ne_zero_of_injOn isOpen_ball hZ hinj hz
  obtain ⟨L, hLd, hL⟩ := exists_log (hZ.deriv isOpen_ball) hne
  have hyr : y ∈ ball x r := by rw [mem_ball, dist_eq_norm]; exact hy
  have hxr : x ∈ ball x r := mem_ball_self (lt_of_le_of_lt (norm_nonneg _) hy)
  have e : ∀ z ∈ ball x r, Real.log ‖deriv Z z‖ = (L z).re := fun z hz => by
    rw [← hL z hz, Complex.norm_exp, Real.log_exp]
  rw [e y hyr, e x hxr, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (norm_log_deriv_sub_le hZ hinj hLd hL hy)

/-- **Distortion**, with uniform constants: if `f` is differentiable and injective on the unit disc
with `f′ 0 = 1` and `‖z‖ ≤ ρ < 1`, then `exp (−4ρ/(1−ρ)) ≤ ‖f′ z‖ ≤ exp (4ρ/(1−ρ))`. -/
theorem deriv_distortion {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1))
    (h1 : deriv f 0 = 1) {z : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (hρ : ρ < 1) :
    Real.exp (-(4 * ρ / (1 - ρ))) ≤ ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ Real.exp (4 * ρ / (1 - ρ)) := by
  have hz1 : ‖z - 0‖ < 1 := by rw [sub_zero]; linarith
  have h := abs_log_norm_deriv_sub_le hf hinj hz1
  rw [sub_zero, h1, norm_one, Real.log_one, sub_zero] at h
  have hmono : 4 * ‖z‖ / (1 - ‖z‖) ≤ 4 * ρ / (1 - ρ) :=
    div_le_div₀ (by linarith [norm_nonneg z]) (by linarith) (by linarith) (by linarith)
  have hpos : 0 < ‖deriv f z‖ := norm_pos_iff.2
    (deriv_ne_zero_of_injOn isOpen_ball hf hinj (by rw [mem_ball_zero_iff]; linarith))
  have hb := abs_le.1 (h.trans hmono)
  constructor
  · rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 hb.1
  · rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 hb.2

/-- **Growth**, with a uniform constant: under the hypotheses of `deriv_distortion` and `f 0 = 0`,
`‖f z‖ ≤ exp (4ρ/(1−ρ)) ‖z‖`. -/
theorem growth {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hinj : InjOn f (ball 0 1))
    (h0 : f 0 = 0) (h1 : deriv f 0 = 1) {z : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (hρ : ρ < 1) :
    ‖f z‖ ≤ Real.exp (4 * ρ / (1 - ρ)) * ‖z‖ := by
  have hsub : closedBall (0:ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ
  have := (convex_closedBall (0:ℂ) ρ).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => hf.differentiableAt (isOpen_ball.mem_nhds (hsub hw)))
    (fun w hw => (deriv_distortion hf hinj h1 (mem_closedBall_zero_iff.1 hw) hρ).2)
    (mem_closedBall_self (le_trans (norm_nonneg z) hz)) (mem_closedBall_zero_iff.2 hz)
  rwa [h0, sub_zero, sub_zero] at this

/-- A second-order **Schwarz lemma**: if `h` is differentiable on the unit disc, vanishes to second
order at `0` and `‖h‖ ≤ M` on the circle of radius `ρ < 1`, then `‖h w‖ ≤ M/ρ² ‖w‖²` for `‖w‖ ≤ ρ`. -/
theorem norm_le_of_vanish_two {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1)) (h0 : h 0 = 0)
    (h1 : deriv h 0 = 0) {ρ M : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (hM : ∀ ζ : ℂ, ‖ζ‖ = ρ → ‖h ζ‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖h w‖ ≤ M / ρ ^ 2 * ‖w‖ ^ 2 := by
  have hB : ball (0:ℂ) 1 ∈ 𝓝 (0:ℂ) := ball_mem_nhds 0 one_pos
  set h₁ := dslope h 0 with hh₁
  set h₂ := dslope h₁ 0 with hh₂
  have hd₁ : DifferentiableOn ℂ h₁ (ball 0 1) := (Complex.differentiableOn_dslope hB).2 hd
  have hd₂ : DifferentiableOn ℂ h₂ (ball 0 1) := (Complex.differentiableOn_dslope hB).2 hd₁
  have e1 : ∀ v, h v = v * h₁ v := fun v => by
    have := sub_smul_dslope h 0 v
    rw [sub_zero, h0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have h10 : h₁ 0 = 0 := by rw [hh₁, dslope_same, h1]
  have e2 : ∀ v, h₁ v = v * h₂ v := fun v => by
    have := sub_smul_dslope h₁ 0 v
    rw [sub_zero, h10, sub_zero, smul_eq_mul] at this
    exact this.symm
  have e : ∀ v, h v = v ^ 2 * h₂ v := fun v => by rw [e1, e2]; ring
  have hsub : closedBall (0:ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ
  have hcl : DiffContOnCl ℂ h₂ (ball 0 ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 hρ0.ne']
    exact hd₂.mono hsub
  have hfr : ∀ ζ ∈ frontier (ball (0:ℂ) ρ), ‖h₂ ζ‖ ≤ M / ρ ^ 2 := by
    intro ζ hζ
    rw [frontier_ball 0 hρ0.ne', mem_sphere_zero_iff_norm] at hζ
    have := hM ζ hζ
    rw [e ζ, norm_mul, norm_pow, hζ] at this
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hw' : w ∈ closure (ball (0:ℂ) ρ) := by
    rw [closure_ball 0 hρ0.ne', mem_closedBall_zero_iff]
    exact hw
  have := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl hfr hw'
  rw [e w, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-- `exp 2 < 7.39`. -/
theorem exp_two_lt : Real.exp 2 < 7.39 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  nlinarith [Real.exp_pos 1]

/-- **(U1), analytic core** (chord discrepancy): if `f` is differentiable and injective on the unit
disc with `f 0 = 0` and `f′ 0 = 1`, then for `0 < ‖z‖ ≤ 1/16`,
`|log ‖f z‖ − log ‖z‖ − (log ‖f′ z‖)/2| ≤ 288 ‖z‖²`. -/
theorem chord_discrepancy {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hinj : InjOn f (ball 0 1)) (h0 : f 0 = 0) (h1 : deriv f 0 = 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ‖z‖ ≤ 1 / 16) :
    |Real.log ‖f z‖ - Real.log ‖z‖ - Real.log ‖deriv f z‖ / 2| ≤ 288 * ‖z‖ ^ 2 := by
  have hB : ball (0:ℂ) 1 ∈ 𝓝 (0:ℂ) := ball_mem_nhds 0 one_pos
  have h00 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hzB : z ∈ ball (0:ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  -- `f = z φ`, and a logarithm `L` of `f′` with `L 0 = 0`
  set φ := dslope f 0 with hφdef
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := (Complex.differentiableOn_dslope hB).2 hf
  have hfφ : ∀ w, f w = w * φ w := fun w => by
    have := sub_smul_dslope f 0 w
    rw [sub_zero, h0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hφ0 : φ 0 = 1 := by rw [hφdef, dslope_same, h1]
  have hne : ∀ w ∈ ball (0:ℂ) 1, deriv f w ≠ 0 := fun w hw =>
    deriv_ne_zero_of_injOn isOpen_ball hf hinj hw
  obtain ⟨L', hL'd, hL'⟩ := exists_log (hf.deriv isOpen_ball) hne
  set L : ℂ → ℂ := fun w => L' w - L' 0 with hLdef
  have hLd : DifferentiableOn ℂ L (ball 0 1) := hL'd.sub_const _
  have hL : ∀ w ∈ ball (0:ℂ) 1, exp (L w) = deriv f w := by
    intro w hw
    simp only [hLdef, exp_sub, hL' w hw, hL' 0 h00, h1, div_one]
  have hL0 : L 0 = 0 := by simp [hLdef]
  -- `B = φ exp(−L/2)` has `B 0 = 1` and `B′ 0 = 0`
  set B : ℂ → ℂ := fun w => φ w * exp (-(L w / 2)) with hBdef
  have hBd : DifferentiableOn ℂ B (ball 0 1) :=
    hφd.mul (fun w hw => ((hLd w hw).div_const 2).neg.cexp)
  have hderL : deriv L 0 = 2 * deriv φ 0 := by
    have e1 := deriv_eq_mul_of_exp_eq isOpen_ball hLd hL h00
    rw [h1, one_mul] at e1
    rw [← e1, ← iteratedDeriv_two]
    exact iteratedDeriv_two_eq hf
  have hB0 : B 0 = 1 := by simp [hBdef, hφ0, hL0]
  have hBder : HasDerivAt B (deriv φ 0 * exp (-(L 0 / 2)) +
      φ 0 * (exp (-(L 0 / 2)) * -(deriv L 0 / 2))) 0 :=
    (hφd.differentiableAt hB).hasDerivAt.fun_mul
      (((hLd.differentiableAt hB).hasDerivAt.div_const 2).neg.cexp)
  have hB1 : deriv B 0 = 0 := by
    rw [hBder.deriv, hφ0, hL0, hderL]
    simp only [zero_div, neg_zero, Complex.exp_zero, mul_one, one_mul]
    ring
  -- `‖B − 1‖ ≤ exp 2 + 1` on the circle of radius `1/4`
  have hcirc : ∀ ζ : ℂ, ‖ζ‖ = 1 / 4 → ‖B ζ - 1‖ ≤ Real.exp 2 + 1 := by
    intro ζ hζ
    have hζ0 : 0 < ‖ζ‖ := by rw [hζ]; norm_num
    have h43 : (4:ℝ) * (1 / 4) / (1 - 1 / 4) = 4 / 3 := by norm_num
    have hg := growth hf hinj h0 h1 (le_of_eq hζ) (by norm_num : (1/4:ℝ) < 1)
    rw [hfφ ζ, norm_mul, h43] at hg
    have hφζ : ‖φ ζ‖ ≤ Real.exp (4 / 3) := by
      by_contra hc
      have hc' := not_le.1 hc
      nlinarith
    have hLζ : ‖L ζ - L 0‖ ≤ 4 * ‖ζ - 0‖ / (1 - ‖ζ - 0‖) :=
      norm_log_deriv_sub_le hf hinj hLd hL (by rw [sub_zero, hζ]; norm_num)
    rw [hL0, sub_zero, sub_zero, hζ, h43] at hLζ
    have hE : ‖exp (-(L ζ / 2))‖ ≤ Real.exp (2 / 3) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.2
      have hre : (-(L ζ / 2)).re = -((L ζ).re / 2) := by simp
      rw [hre]
      have := (abs_le.1 ((Complex.abs_re_le_norm (L ζ)).trans hLζ)).1
      linarith
    have hBζ : ‖B ζ‖ ≤ Real.exp 2 := by
      calc ‖B ζ‖ = ‖φ ζ‖ * ‖exp (-(L ζ / 2))‖ := norm_mul _ _
        _ ≤ Real.exp (4 / 3) * Real.exp (2 / 3) :=
          mul_le_mul hφζ hE (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    calc ‖B ζ - 1‖ ≤ ‖B ζ‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ ≤ Real.exp 2 + 1 := by rw [norm_one]; linarith
  -- the second-order Schwarz lemma: `‖B z − 1‖ ≤ 135 ‖z‖²`
  have hBz := norm_le_of_vanish_two (h := fun w => B w - 1) (hBd.sub_const 1)
    (by simp [hB0]) (by rw [deriv_sub_const, hB1]) (by norm_num : (0:ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1) hcirc (w := z) (by linarith)
  have he2 := exp_two_lt
  have hθ : ‖B z - 1‖ ≤ 135 * ‖z‖ ^ 2 := by
    calc ‖B z - 1‖ ≤ (Real.exp 2 + 1) / (1 / 4) ^ 2 * ‖z‖ ^ 2 := hBz
      _ ≤ 135 * ‖z‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_iff₀ (by norm_num)]
        linarith
  have hz2 : ‖z‖ ^ 2 ≤ 1 / 256 := by
    have : ‖z‖ ^ 2 ≤ (1 / 16) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
    linarith
  -- `log ‖B z‖` is the discrepancy
  have hφz : φ z ≠ 0 := by
    intro h
    have : f z = 0 := by rw [hfφ z, h, mul_zero]
    exact hz0 (hinj hzB h00 (by rw [this, h0]))
  have hfz : ‖f z‖ = ‖z‖ * ‖φ z‖ := by rw [hfφ z, norm_mul]
  have hlogB : Real.log ‖B z‖ = Real.log ‖f z‖ - Real.log ‖z‖ - Real.log ‖deriv f z‖ / 2 := by
    have hn1 : ‖B z‖ = ‖φ z‖ * Real.exp (-((L z).re / 2)) := by
      rw [show B z = φ z * exp (-(L z / 2)) from rfl, norm_mul, Complex.norm_exp]
      congr 2
      simp
    have hn2 : ‖deriv f z‖ = Real.exp (L z).re := by rw [← hL z hzB, Complex.norm_exp]
    rw [hn1, hn2, hfz, Real.log_mul (norm_ne_zero_iff.2 hφz) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (norm_ne_zero_iff.2 hz0) (norm_ne_zero_iff.2 hφz), Real.log_exp]
    ring
  rw [← hlogB]
  have hb1 := norm_sub_norm_le (B z) 1
  have hb2 := norm_sub_norm_le 1 (B z)
  rw [norm_one] at hb1 hb2
  rw [norm_sub_rev] at hb2
  have hBpos : 0 < ‖B z‖ := by nlinarith
  rw [abs_le]
  constructor
  · have hlow := Real.one_sub_inv_le_log_of_pos hBpos
    have key : 1 ≤ ‖B z‖ * (1 + 256 / 121 * (135 * ‖z‖ ^ 2)) := by
      nlinarith [sq_nonneg ‖z‖]
    have hinv : ‖B z‖⁻¹ ≤ 1 + 256 / 121 * (135 * ‖z‖ ^ 2) := by
      rw [inv_le_iff_one_le_mul₀ hBpos, mul_comm]
      exact key
    nlinarith [sq_nonneg ‖z‖]
  · have hup := Real.log_le_sub_one_of_pos hBpos
    nlinarith [sq_nonneg ‖z‖]

/-- **(U1)** for a function differentiable and injective on `ball x r`: for `0 < ‖y − x‖ ≤ r/16`,
`|log ‖Z y − Z x‖ − log ‖y − x‖ − (log ‖Z′ x‖ + log ‖Z′ y‖)/2| ≤ 288 (‖y − x‖/r)²`. -/
theorem abs_chord_le {Z : ℂ → ℂ} {x y : ℂ} {r : ℝ} (hr : 0 < r)
    (hZ : DifferentiableOn ℂ Z (ball x r)) (hinj : InjOn Z (ball x r)) (hxy : y ≠ x)
    (hy : ‖y - x‖ ≤ r / 16) :
    |Real.log ‖Z y - Z x‖ - Real.log ‖y - x‖ -
      (Real.log ‖deriv Z x‖ + Real.log ‖deriv Z y‖) / 2| ≤ 288 * (‖y - x‖ / r) ^ 2 := by
  have hx : x ∈ ball x r := mem_ball_self hr
  have hyr : y ∈ ball x r := by rw [mem_ball, dist_eq_norm]; linarith
  have hc : deriv Z x ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hZ hinj hx
  have hcy : deriv Z y ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hZ hinj hyr
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨hfd, hfinj, hf0, hfder⟩ := normalizeOn_spec hr hZ hinj
  have hf1 := deriv_normalizeOn_zero hr hZ hinj
  set z : ℂ := (y - x) / r with hzdef
  have hxz : x + r * z = y := by
    rw [hzdef, mul_div_cancel₀ _ hr0]
    ring
  have hzn : ‖z‖ = ‖y - x‖ / r := by
    rw [hzdef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hz0 : z ≠ 0 := div_ne_zero (sub_ne_zero.2 hxy) hr0
  have hz : ‖z‖ ≤ 1 / 16 := by
    rw [hzn, div_le_iff₀ hr]
    linarith
  have hzB : z ∈ ball (0:ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have h := chord_discrepancy hfd hfinj hf0 hf1 hz0 hz
  have e1 : normalizeOn Z x r z = (Z y - Z x) / (r * deriv Z x) := by simp only [normalizeOn, hxz]
  have e2 : deriv (normalizeOn Z x r) z = deriv Z y / deriv Z x := by
    rw [(hfder z hzB).deriv, hxz]
  have hZne : Z y - Z x ≠ 0 := sub_ne_zero.2 (fun h => hxy (hinj hyr hx h))
  rw [e1, e2, hzn] at h
  have hn1 : ‖(Z y - Z x) / (↑r * deriv Z x)‖ = ‖Z y - Z x‖ / (r * ‖deriv Z x‖) := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  rw [hn1, norm_div] at h
  have ha : ‖Z y - Z x‖ ≠ 0 := norm_ne_zero_iff.2 hZne
  have hb : ‖deriv Z x‖ ≠ 0 := norm_ne_zero_iff.2 hc
  have hc' : ‖deriv Z y‖ ≠ 0 := norm_ne_zero_iff.2 hcy
  have hd : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxy)
  rw [Real.log_div ha (mul_ne_zero hr.ne' hb), Real.log_mul hr.ne' hb, Real.log_div hd hr.ne',
    Real.log_div hc' hb] at h
  have e : Real.log ‖Z y - Z x‖ - (Real.log r + Real.log ‖deriv Z x‖) -
      (Real.log ‖y - x‖ - Real.log r) - (Real.log ‖deriv Z y‖ - Real.log ‖deriv Z x‖) / 2 =
      Real.log ‖Z y - Z x‖ - Real.log ‖y - x‖ -
        (Real.log ‖deriv Z x‖ + Real.log ‖deriv Z y‖) / 2 := by ring
  rw [e] at h
  exact h

end FixedSep.Bieber

end Bieber
