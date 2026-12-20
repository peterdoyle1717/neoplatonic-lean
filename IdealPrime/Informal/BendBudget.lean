import IdealPrime.Informal.Partner
import IdealPrime.Farey

/-!
# §7. The bend budget

The text's §7 (G1 spec `notes/g1-specs/2026-11-06-informal-budget.md`, section 6 governs). Notation: `μ = √q =
cos(β/2)`, `α = β/2 = arccos μ`, `H = 1/q = μ⁻²`, `t² = H − 1`; `ρ = L(k, A)` and `η = arccos ρ` for each of the four
chords; `u, u', w, w'` the exterior turns, each `arccos` of `turnCos` (an expression in Lorentz products), so the old
end (chart at `x`) and the gained end (chart at `k`) read the same turn.

First the plane lemmas: (7.1), the old end (7.2), the formula (7.3), the claim (7.4) by the text's reduction
(diagonal, corner), and the budget. Then the charts and `bend_budget`, in the shape of the library's
`cell_closure`, and `a_ne_e` (the link of `k`).
-/

namespace IdealPrime.Informal

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn ComplexConjugate Real

noncomputable section

/-! ## (7.1) -/

/-- **(7.1)** Since `ρ ≥ μ = cos(β/2)`: `η = arccos ρ ≤ β/2`. -/
theorem eq_7_1 {ρ α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ π) (hρ : cos α ≤ ρ) : arccos ρ ≤ α :=
  (arccos_le_arccos hρ).trans (arccos_cos hα0 hα).le

/-! ## (7.2) The old end -/

/-- `N = |2 + ρe^{iu} + ρ'e^{−iu'}|²`, written out. -/
def Nold (ρ ρ' u u' : ℝ) : ℝ := 4 + ρ ^ 2 + ρ' ^ 2 + 4 * ρ * cos u + 4 * ρ' * cos u' + 2 * ρ * ρ' * cos (u + u')

/-- `N` is strictly decreasing in `u'` on `[0, π − u]`: both cosines are, `cos u'` strictly. -/
theorem Nold_anti {ρ ρ' u a b : ℝ} (hρ : 0 ≤ ρ) (hρ' : 0 < ρ') (hu : 0 ≤ u) (ha : 0 ≤ a) (hab : a < b)
    (hb : u + b ≤ π) : Nold ρ ρ' u b < Nold ρ ρ' u a := by
  have h1 : cos b < cos a := cos_lt_cos_of_nonneg_of_le_pi ha (by linarith) hab
  have h2 : cos (u + b) ≤ cos (u + a) := cos_le_cos_of_nonneg_of_le_pi (by linarith) hb (by linarith)
  unfold Nold
  nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hρ hρ'.le)]

/-- At `u' = π − δ − u`, `δ = η + η'`: chords of a circle of diameter 1 give
`N − 4 = sin²δ + 4 sin δ sin(u + η')`. -/
theorem Nold_threshold (u η η' : ℝ) :
    Nold (cos η) (cos η') u (π - (η + η') - u) = 4 + sin (η + η') ^ 2 + 4 * sin (η + η') * sin (u + η') := by
  have e1 : cos (π - (η + η') - u) = -cos (η + η' + u) := by
    rw [show π - (η + η') - u = π - (η + η' + u) by ring, cos_pi_sub]
  have e2 : cos (u + (π - (η + η') - u)) = -cos (η + η') := by
    rw [show u + (π - (η + η') - u) = π - (η + η') by ring, cos_pi_sub]
  unfold Nold
  rw [e1, e2]
  simp only [cos_add, sin_add]
  linear_combination (-4 * cos η * cos u - cos η ^ 2) * sin_sq_add_cos_sq η' + (-cos η' ^ 2) * sin_sq_add_cos_sq η

/-- **(7.2)** The old end, in one polygon: with `k = 1`, `l = −1`, `A = 1 + ρe^{iu}`, `A' = −1 + ρ'e^{i(π−u')}` and
`|A − A'| ≤ 2`: `u + u' + η + η' ≥ π`, strict if one of the `η` is positive. -/
theorem eq_7_2 {ρ ρ' u u' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hu0 : 0 ≤ u)
    (hu'0 : 0 ≤ u') (hN : Nold ρ ρ' u u' ≤ 4) :
    π ≤ u + u' + arccos ρ + arccos ρ' ∧ (0 < arccos ρ + arccos ρ' → π < u + u' + arccos ρ + arccos ρ') := by
  have hc : cos (arccos ρ) = ρ := cos_arccos (by linarith) hρ1
  have hc' : cos (arccos ρ') = ρ' := cos_arccos (by linarith) hρ'1
  have hη0 := arccos_nonneg ρ
  have hη'0 := arccos_nonneg ρ'
  have hη2 := arccos_lt_pi_div_two.2 hρ0
  have hη'2 := arccos_lt_pi_div_two.2 hρ'0
  set η := arccos ρ
  set η' := arccos ρ'
  have key := Nold_threshold u η η'
  rw [hc, hc'] at key
  have hδπ : η + η' < π := by linarith
  have hsδ : 0 ≤ sin (η + η') := sin_nonneg_of_nonneg_of_le_pi (by linarith) hδπ.le
  constructor
  · by_contra hlt
    push Not at hlt
    have hs : 0 ≤ sin (u + η') := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have h1 := Nold_anti hρ0.le hρ'0 hu0 hu'0 (show u' < π - (η + η') - u by linarith) (by linarith)
    nlinarith [mul_nonneg hsδ hs, sq_nonneg (sin (η + η'))]
  · intro hpos
    by_contra hle
    push Not at hle
    have hsδ' : 0 < sin (η + η') := sin_pos_of_pos_of_lt_pi hpos hδπ
    have hs : 0 ≤ sin (u + η') := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rcases eq_or_lt_of_le (show u' ≤ π - (η + η') - u by linarith) with h | h
    · rw [h] at hN
      nlinarith [mul_nonneg hsδ'.le hs, pow_pos hsδ' 2]
    · have h1 := Nold_anti hρ0.le hρ'0 hu0 hu'0 h (by linarith)
      nlinarith [mul_nonneg hsδ'.le hs, pow_pos hsδ' 2]

/-! ## (7.3) and (7.4) The gained end -/

/-- **(7.3)** `F = L(A, E)²/q = ρ²σ² + H(ρ² + σ² + 2ρσcos(U+V)) + 2√Hρσ(σcos U + ρcos V)`, with `H = μ⁻²`. -/
def Fb (μ ρ σ U V : ℝ) : ℝ :=
  ρ ^ 2 * σ ^ 2 + (ρ ^ 2 + σ ^ 2 + 2 * ρ * σ * cos (U + V)) / μ ^ 2 + 2 * ρ * σ * (σ * cos U + ρ * cos V) / μ

/-- `K_ρ = (ρ² + t²)/(2ρ√H)`, `t² = H − 1`. -/
def Kb (μ ρ : ℝ) : ℝ := μ * (ρ ^ 2 + (1 / μ ^ 2 - 1)) / (2 * ρ)

/-- `F` is unchanged on exchanging `(ρ, U)` with `(σ, V)`. -/
theorem Fb_symm (μ ρ σ U V : ℝ) : Fb μ ρ σ U V = Fb μ σ ρ V U := by
  unfold Fb; rw [add_comm V U]; ring

/-- The part of `F` depending on `U`: `2ρσ√H (a cos U − b sin U)`, `a = √H cos V + σ`, `b = √H sin V`. -/
theorem Fb_U (μ ρ σ U V : ℝ) (hμ : μ ≠ 0) :
    Fb μ ρ σ U V = (ρ ^ 2 * σ ^ 2 + (ρ ^ 2 + σ ^ 2) / μ ^ 2 + 2 * ρ ^ 2 * σ * cos V / μ) +
      2 * ρ * σ / μ * ((cos V / μ + σ) * cos U - (sin V / μ) * sin U) := by
  unfold Fb; rw [cos_add]; field_simp; ring

/-- `cos` on `[0, 2π]` is strictly below the larger end value inside an interval. -/
theorem cos_qc {θ₁ θ θ₂ : ℝ} (h1 : 0 ≤ θ₁) (h12 : θ₁ < θ) (h23 : θ < θ₂) (h2 : θ₂ ≤ 2 * π) :
    cos θ < max (cos θ₁) (cos θ₂) := by
  rcases le_or_gt θ π with h | h
  · exact lt_max_of_lt_left (cos_lt_cos_of_nonneg_of_le_pi h1 h h12)
  · apply lt_max_of_lt_right
    have e : ∀ x, cos x = cos (2 * π - x) := fun x => by rw [cos_sub, cos_two_pi, sin_two_pi]; ring
    rw [e θ, e θ₂]
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

/-- `a cos U − b sin U = r cos(U + γ)`, `γ ∈ (0, π/2)`: on an interval in `[0, 3π/4]` it has at most an interior
minimum, so it is at most the larger end value, strictly at interior points. -/
theorem wave_qc {a b U₁ U U₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : 0 ≤ U₁) (h12 : U₁ ≤ U) (h23 : U ≤ U₂)
    (h2 : U₂ ≤ 3 * π / 4) :
    a * cos U - b * sin U ≤ max (a * cos U₁ - b * sin U₁) (a * cos U₂ - b * sin U₂) ∧
      (U₁ < U → U < U₂ → a * cos U - b * sin U < max (a * cos U₁ - b * sin U₁) (a * cos U₂ - b * sin U₂)) := by
  set r := √(a ^ 2 + b ^ 2)
  have hr : 0 < r := sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := sq_sqrt (by positivity)
  have har : a / r < 1 := by
    rw [div_lt_one hr]; nlinarith [sq_nonneg (r - a), pow_pos hb 2]
  have hcg : cos (arccos (a / r)) = a / r := cos_arccos (by linarith [div_pos ha hr]) har.le
  have hsg : sin (arccos (a / r)) = b / r := by
    rw [sin_arccos, show 1 - (a / r) ^ 2 = (b / r) ^ 2 by field_simp; linarith, sqrt_sq (div_pos hb hr).le]
  have hγ0 : 0 < arccos (a / r) := arccos_pos.2 har
  have hγ2 : arccos (a / r) < π / 2 := arccos_lt_pi_div_two.2 (div_pos ha hr)
  set γ := arccos (a / r)
  have key : ∀ U, a * cos U - b * sin U = r * cos (U + γ) := fun U => by
    rw [cos_add, hcg, hsg]; field_simp
  have strict : U₁ < U → U < U₂ →
      a * cos U - b * sin U < max (a * cos U₁ - b * sin U₁) (a * cos U₂ - b * sin U₂) := fun hl hr' => by
    rw [key, key, key]
    rcases lt_max_iff.1 (cos_qc (by linarith) (by linarith : U₁ + γ < U + γ) (by linarith : U + γ < U₂ + γ)
      (by linarith)) with h | h
    · exact lt_max_of_lt_left (mul_lt_mul_of_pos_left h hr)
    · exact lt_max_of_lt_right (mul_lt_mul_of_pos_left h hr)
  refine ⟨?_, strict⟩
  rcases eq_or_lt_of_le h12 with h | h
  · rw [← h]; exact le_max_left _ _
  rcases eq_or_lt_of_le h23 with h' | h'
  · rw [h']; exact le_max_right _ _
  exact (strict h h').le

/-- Raising by a constant and scaling by `κ > 0` keeps "below the larger end value". -/
theorem affine_max {C κ g x y : ℝ} (hκ : 0 < κ) :
    (g ≤ max x y → C + κ * g ≤ max (C + κ * x) (C + κ * y)) ∧
      (g < max x y → C + κ * g < max (C + κ * x) (C + κ * y)) := by
  constructor
  · intro h
    rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_left (by nlinarith)
    · exact le_max_of_le_right (by nlinarith)
  · intro h
    rcases lt_max_iff.1 h with h | h
    · exact lt_max_of_lt_left (by nlinarith)
    · exact lt_max_of_lt_right (by nlinarith)

/-- *Reduction,* one variable: for fixed `V` with `a > 0`, `b > 0`, `F` on an interval of `U` in `[0, 3π/4]` is at
most its larger end value, strictly at interior points. -/
theorem F_step {μ ρ σ U₁ U U₂ V : ℝ} (hμ0 : 0 < μ) (hρ0 : 0 < ρ) (hσ0 : 0 < σ) (ha : 0 < cos V / μ + σ)
    (hb : 0 < sin V) (h1 : 0 ≤ U₁) (h12 : U₁ ≤ U) (h23 : U ≤ U₂) (h2 : U₂ ≤ 3 * π / 4) :
    Fb μ ρ σ U V ≤ max (Fb μ ρ σ U₁ V) (Fb μ ρ σ U₂ V) ∧
      (U₁ < U → U < U₂ → Fb μ ρ σ U V < max (Fb μ ρ σ U₁ V) (Fb μ ρ σ U₂ V)) := by
  obtain ⟨w1, w2⟩ := wave_qc ha (div_pos hb hμ0) h1 h12 h23 h2
  have hκ : 0 < 2 * ρ * σ / μ := by positivity
  rw [Fb_U μ ρ σ U V hμ0.ne', Fb_U μ ρ σ U₁ V hμ0.ne', Fb_U μ ρ σ U₂ V hμ0.ne']
  exact ⟨(affine_max hκ).1 w1, fun h h' => (affine_max hκ).2 (w2 h h')⟩

/-- `0 < K_ρ ≤ 1/(2μ)`, hence `K_ρ < μ` and `K_ρ² < 1/2`; and `K_ρ < μρ`, which gives `a > 0`. -/
theorem Kb_facts {μ ρ : ℝ} (hμ : 3 / 4 ≤ μ ^ 2) (hμ0 : 0 < μ) (hρ : μ ≤ ρ) (hρ1 : ρ ≤ 1) :
    0 < Kb μ ρ ∧ Kb μ ρ < μ ∧ Kb μ ρ ^ 2 < 1 / 2 ∧ Kb μ ρ < μ * ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hμ1 : μ ≤ 1 := by linarith
  have hH : 1 ≤ 1 / μ ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hH' : 1 / μ ^ 2 ≤ 4 / 3 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hK0 : 0 < Kb μ ρ := by unfold Kb; apply div_pos _ (by linarith); apply mul_pos hμ0; nlinarith
  have hKle : Kb μ ρ ≤ 1 / (2 * μ) := by
    unfold Kb
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have e : μ * (ρ ^ 2 + (1 / μ ^ 2 - 1)) * (2 * μ) = 2 * (μ ^ 2 * ρ ^ 2 + 1 - μ ^ 2) := by field_simp; ring
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.2 hρ1) (show 0 ≤ μ ^ 2 * (ρ + 1) - 1 by nlinarith)]
  have h2 : 1 / (2 * μ) < μ := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  refine ⟨hK0, hKle.trans_lt h2, ?_, ?_⟩
  · have : (1 / (2 * μ)) ^ 2 ≤ 1 / 3 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith [pow_le_pow_left₀ hK0.le hKle 2]
  · unfold Kb
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [mul_pos hμ0 hρ0]

/-- `U_ρ = arccos(−K_ρ) ∈ (π/2, 3π/4)`, with `cos U_ρ = −K_ρ`, `sin U_ρ > 0`. -/
theorem Uρ_facts {K : ℝ} (hK0 : 0 < K) (hK2 : K ^ 2 < 1 / 2) :
    π / 2 < arccos (-K) ∧ arccos (-K) < 3 * π / 4 ∧ cos (arccos (-K)) = -K ∧ 0 < sin (arccos (-K)) := by
  have hs2 : √2 / 2 = cos (π / 4) := cos_pi_div_four.symm
  have hK1 : K < √2 / 2 := by
    have : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
    nlinarith [sqrt_nonneg 2]
  have hlt : π / 4 < arccos K := by
    have := arccos_lt_arccos (by linarith) hK1 (by rw [hs2]; exact cos_le_one _)
    rwa [hs2, arccos_cos (by positivity) (by linarith [pi_pos])] at this
  have hlt2 : arccos K < π / 2 := arccos_lt_pi_div_two.2 hK0
  have hK1' : K < 1 := by nlinarith [sqrt_nonneg 2, sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [arccos_neg]
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [← arccos_neg, cos_arccos (by linarith) (by linarith)]
  · exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- *The claim needs a bound on `U`:* from `cos U ≥ −K_ρ` and `U ∈ [0, π + α]`, `U ≤ U_ρ` (the other branch would
need `cos U ≤ −μ < −K_ρ`). -/
theorem U_le {μ K U : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hKμ : K < μ) (hU0 : 0 ≤ U) (hU : U ≤ π + arccos μ)
    (hKU : -K ≤ cos U) : U ≤ arccos (-K) := by
  rcases le_or_gt U π with h | h
  · rw [← arccos_cos hU0 h]; exact arccos_le_arccos hKU
  · exfalso
    have hc : cos (arccos μ) = μ := cos_arccos (by linarith) hμ1
    have e : cos U = -cos (U - π) := by rw [cos_sub_pi]; ring
    have : cos (arccos μ) ≤ cos (U - π) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [arccos_le_pi μ]) (by linarith)
    linarith

/-- *Diagonal* (`ρ ≤ σ`): `B = ρ² + Hσ² + ρσ(σ² − H − 1) ≤ 1`, by `B(σ,σ) = σ⁴`, `B(μ,σ) ≤ B(μ,1) ≤ 1` and the
convexity of `B` in `ρ` (the identity `(σ−μ)B(ρ) = (σ−ρ)B(μ) + (ρ−μ)B(σ) + (σ−μ)(ρ−μ)(ρ−σ)`). -/
theorem diag_B {μ ρ σ : ℝ} (hμ : 3 / 4 ≤ μ ^ 2) (hμ0 : 0 < μ) (hρ : μ ≤ ρ) (hρσ : ρ ≤ σ) (hσ1 : σ ≤ 1) :
    ρ ^ 2 + σ ^ 2 / μ ^ 2 + ρ * σ * (σ ^ 2 - 1 / μ ^ 2 - 1) ≤ 1 := by
  set B : ℝ → ℝ := fun r => r ^ 2 + σ ^ 2 / μ ^ 2 + r * σ * (σ ^ 2 - 1 / μ ^ 2 - 1)
  show B ρ ≤ 1
  have hμ1 : μ ≤ 1 := by linarith
  have hBσ : B σ = σ ^ 4 := by simp only [B]; ring
  have hσ4 : σ ^ 4 ≤ 1 := pow_le_one₀ (by linarith) hσ1
  have hBμ : B μ ≤ 1 := by
    have hB1 : μ ^ 2 + 1 / μ ^ 2 + μ * (1 - 1 / μ ^ 2 - 1) ≤ 1 := by
      have e : μ ^ 2 + 1 / μ ^ 2 + μ * (1 - 1 / μ ^ 2 - 1) - 1 = (μ - 1) * (μ ^ 3 + μ ^ 2 - 1) / μ ^ 2 := by
        field_simp; ring
      have : (μ - 1) * (μ ^ 3 + μ ^ 2 - 1) / μ ^ 2 ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        apply mul_nonpos_of_nonpos_of_nonneg (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hμ hμ0.le]
      linarith
    have hmono : B μ ≤ μ ^ 2 + 1 / μ ^ 2 + μ * (1 - 1 / μ ^ 2 - 1) := by
      have e : μ ^ 2 + 1 / μ ^ 2 + μ * (1 - 1 / μ ^ 2 - 1) - B μ =
          (1 - σ) * ((1 + σ - μ) / μ ^ 2 + μ * (σ + σ ^ 2)) := by simp only [B]; field_simp; ring
      have : 0 ≤ (1 - σ) * ((1 + σ - μ) / μ ^ 2 + μ * (σ + σ ^ 2)) :=
        mul_nonneg (by linarith) (add_nonneg (div_nonneg (by linarith) (by positivity))
          (mul_nonneg hμ0.le (by nlinarith)))
      linarith
    linarith
  have hid : (σ - μ) * B ρ = (σ - ρ) * B μ + (ρ - μ) * B σ + (σ - μ) * (ρ - μ) * (ρ - σ) := by
    simp only [B]; ring
  rcases eq_or_lt_of_le (hρ.trans hρσ) with h | h
  · have : ρ = σ := le_antisymm hρσ (h ▸ hρ)
    rw [this, hBσ]; exact hσ4
  · have hneg : (σ - μ) * (ρ - μ) * (ρ - σ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have : (σ - μ) * B ρ ≤ (σ - μ) * 1 := by
      rw [hid]; nlinarith [mul_le_mul_of_nonneg_left hBμ (show 0 ≤ σ - ρ by linarith),
        mul_le_mul_of_nonneg_left (hBσ ▸ hσ4) (show 0 ≤ ρ - μ by linarith)]
    exact le_of_mul_le_mul_left this (by linarith)

/-- *Diagonal:* on `U + V = π`, with `cos U ≥ −K_ρ` and `cos V ≥ −K_σ`, `F ≤ 1`. -/
theorem diag {μ ρ σ U : ℝ} (hμ : 3 / 4 ≤ μ ^ 2) (hμ0 : 0 < μ) (hρ : μ ≤ ρ) (hρ1 : ρ ≤ 1) (hσ : μ ≤ σ) (hσ1 : σ ≤ 1)
    (hc1 : -Kb μ ρ ≤ cos U) (hc2 : cos U ≤ Kb μ σ) : Fb μ ρ σ U (π - U) ≤ 1 := by
  have hρ0 : 0 < ρ := by linarith
  have hσ0 : 0 < σ := by linarith
  have e : Fb μ ρ σ U (π - U) = ρ ^ 2 * σ ^ 2 + (ρ - σ) ^ 2 / μ ^ 2 + 2 * ρ * σ * (σ - ρ) * cos U / μ := by
    unfold Fb; rw [show U + (π - U) = π by ring, cos_pi, cos_pi_sub]; field_simp; ring
  rw [e]
  rcases le_total ρ σ with h | h
  · have hb := diag_B hμ hμ0 hρ h hσ1
    have : 2 * ρ * σ * (σ - ρ) * cos U / μ ≤ 2 * ρ * σ * (σ - ρ) * Kb μ σ / μ := by
      apply div_le_div_of_nonneg_right _ hμ0.le
      exact mul_le_mul_of_nonneg_left hc2 (mul_nonneg (by positivity) (by linarith))
    have e2 : ρ ^ 2 * σ ^ 2 + (ρ - σ) ^ 2 / μ ^ 2 + 2 * ρ * σ * (σ - ρ) * Kb μ σ / μ =
        ρ ^ 2 + σ ^ 2 / μ ^ 2 + ρ * σ * (σ ^ 2 - 1 / μ ^ 2 - 1) := by unfold Kb; field_simp; ring
    linarith
  · have hb := diag_B hμ hμ0 hσ h hρ1
    have : 2 * ρ * σ * (σ - ρ) * cos U / μ ≤ 2 * ρ * σ * (ρ - σ) * Kb μ ρ / μ := by
      apply div_le_div_of_nonneg_right _ hμ0.le
      rw [show 2 * ρ * σ * (σ - ρ) * cos U = 2 * ρ * σ * (ρ - σ) * -cos U by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) (by linarith))
    have e2 : ρ ^ 2 * σ ^ 2 + (ρ - σ) ^ 2 / μ ^ 2 + 2 * ρ * σ * (ρ - σ) * Kb μ ρ / μ =
        σ ^ 2 + ρ ^ 2 / μ ^ 2 + σ * ρ * (ρ ^ 2 - 1 / μ ^ 2 - 1) := by unfold Kb; field_simp; ring
    linarith

/-- *Corner:* `1 − F = (1−ρ²)(1−σ²) − 2Hρσcos(U_ρ + U_σ) > 0`, because `U_ρ + U_σ ∈ (π, 3π/2)`. -/
theorem corner {μ ρ σ : ℝ} (hμ0 : 0 < μ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hρ : π / 2 < arccos (-Kb μ ρ) ∧ arccos (-Kb μ ρ) < 3 * π / 4 ∧ cos (arccos (-Kb μ ρ)) = -Kb μ ρ)
    (hσ : π / 2 < arccos (-Kb μ σ) ∧ arccos (-Kb μ σ) < 3 * π / 4 ∧ cos (arccos (-Kb μ σ)) = -Kb μ σ) :
    Fb μ ρ σ (arccos (-Kb μ ρ)) (arccos (-Kb μ σ)) < 1 := by
  obtain ⟨K1, hK1⟩ : ∃ K, K = Kb μ ρ := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K, K = Kb μ σ := ⟨_, rfl⟩
  rw [← hK1] at hρ ⊢
  rw [← hK2] at hσ ⊢
  have hc : cos (arccos (-K1) + arccos (-K2)) < 0 :=
    cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have e : Fb μ ρ σ (arccos (-K1)) (arccos (-K2)) = ρ ^ 2 + σ ^ 2 - ρ ^ 2 * σ ^ 2 +
      2 * ρ * σ * cos (arccos (-K1) + arccos (-K2)) / μ ^ 2 := by
    unfold Fb; rw [hρ.2.2, hσ.2.2]
    generalize cos (arccos (-K1) + arccos (-K2)) = C
    rw [hK1, hK2]; unfold Kb; field_simp; ring
  set c := cos (arccos (-K1) + arccos (-K2))
  rw [e]
  have : 2 * ρ * σ * c / μ ^ 2 < 0 := div_neg_of_neg_of_pos (by nlinarith [mul_pos hρ0 hσ0]) (by positivity)
  nlinarith [mul_nonneg (show 0 ≤ 1 - ρ ^ 2 by nlinarith) (show 0 ≤ 1 - σ ^ 2 by nlinarith)]

/-- **(7.4)** The gained end, at `k`: `F ≥ 1` (that is, `L(A, E)² ≥ q`), `cos U ≥ −K_ρ`, `cos V ≥ −K_σ`,
`U, V ∈ [0, π + α]` give `U + V ≤ π`, i.e. `u + w ≤ π − β`. By the text's reduction: above the diagonal the maximum
of `F` on the triangle `{U + V ≥ π, U ≤ U_ρ, V ≤ U_σ}` is on the diagonal (`F ≤ 1`) or at the corner (`F < 1`), and
every other point is strictly below it. -/
theorem eq_7_4 {μ ρ σ U V : ℝ} (hμ : 3 / 4 ≤ μ ^ 2) (hμ0 : 0 < μ) (hρ : μ ≤ ρ) (hρ1 : ρ ≤ 1) (hσ : μ ≤ σ)
    (hσ1 : σ ≤ 1) (hU0 : 0 ≤ U) (hU : U ≤ π + arccos μ) (hV0 : 0 ≤ V) (hV : V ≤ π + arccos μ)
    (hKU : -Kb μ ρ ≤ cos U) (hKV : -Kb μ σ ≤ cos V) (hF : 1 ≤ Fb μ ρ σ U V) : U + V ≤ π := by
  have hμ1 : μ ≤ 1 := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hσ0 : 0 < σ := by linarith
  obtain ⟨Kρ0, Kρμ, Kρ2, Kρa⟩ := Kb_facts hμ hμ0 hρ hρ1
  obtain ⟨Kσ0, Kσμ, Kσ2, Kσa⟩ := Kb_facts hμ hμ0 hσ hσ1
  obtain ⟨Uρ1, Uρ2, cUρ, sUρ⟩ := Uρ_facts Kρ0 Kρ2
  obtain ⟨Uσ1, Uσ2, cUσ, sUσ⟩ := Uρ_facts Kσ0 Kσ2
  set Uρ := arccos (-Kb μ ρ)
  set Uσ := arccos (-Kb μ σ)
  have hUρ : U ≤ Uρ := U_le hμ0 hμ1 Kρμ hU0 hU hKU
  have hVσ : V ≤ Uσ := U_le hμ0 hμ1 Kσμ hV0 hV hKV
  by_contra hlt
  push Not at hlt
  -- the coefficients `a > 0`, `b > 0`
  have aV : 0 < cos V / μ + σ := by
    have h1 : -Kb μ σ / μ ≤ cos V / μ := div_le_div_of_nonneg_right hKV hμ0.le
    have h2 : Kb μ σ / μ < σ := by rw [div_lt_iff₀ hμ0]; linarith
    rw [neg_div] at h1
    linarith
  have aUρ : 0 < cos Uρ / μ + ρ := by
    rw [cUρ, neg_div]
    have : Kb μ ρ / μ < ρ := by rw [div_lt_iff₀ hμ0]; linarith
    linarith
  have sV : 0 < sin V := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- the diagonal points
  have cosle : ∀ W, 0 ≤ W → W ≤ Uρ → -Kb μ ρ ≤ cos W := fun W h0 h1 => by
    rw [← cUρ]; exact cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
  have d1 : Fb μ ρ σ (π - V) V ≤ 1 := by
    have := diag hμ hμ0 hρ hρ1 hσ hσ1 (cosle (π - V) (by linarith) (by linarith))
      (by rw [cos_pi_sub]; linarith)
    rwa [show π - (π - V) = V by ring] at this
  have d2 : Fb μ ρ σ Uρ (π - Uρ) ≤ 1 :=
    diag hμ hμ0 hρ hρ1 hσ hσ1 (by rw [cUρ]) (by rw [cUρ]; linarith)
  have cor : Fb μ ρ σ Uρ Uσ < 1 := corner hμ0 hρ0 hρ1 hσ0 hσ1 ⟨Uρ1, Uρ2, cUρ⟩ ⟨Uσ1, Uσ2, cUσ⟩
  -- the edge `U = U_ρ`, in `V`
  have edge := F_step (μ := μ) (ρ := σ) (σ := ρ) (U₁ := π - Uρ) (U := V) (U₂ := Uσ) (V := Uρ) hμ0 hσ0 hρ0 aUρ sUρ
    (by linarith) (by linarith) hVσ Uσ2.le
  simp only [Fb_symm μ σ ρ] at edge
  have hedge : Fb μ ρ σ Uρ V ≤ 1 := (edge.1).trans (max_le d2 cor.le)
  -- the interior, in `U`
  have step := F_step (μ := μ) (ρ := ρ) (σ := σ) (U₁ := π - V) (U := U) (U₂ := Uρ) (V := V) hμ0 hρ0 hσ0 aV sV
    (by linarith) (by linarith) hUρ Uρ2.le
  rcases eq_or_lt_of_le hUρ with h | h
  · rw [h] at hF
    rcases eq_or_lt_of_le hVσ with h' | h'
    · rw [h'] at hF; linarith
    · have := edge.2 (by linarith) h'
      linarith [max_le d2 cor.le]
  · have := step.2 (by linarith) h
    linarith [max_le d1 hedge]

/-! ## The budget -/

/-- **The budget.** Adding (7.2) at `x` and at `y` and (7.4) at `k` and at `l`, the same four turns two ways:
`2π − Ση ≤ (u+u') + (w+w') = (u+w) + (u'+w') ≤ 2π − 2β`, so `Ση ≥ 2β`; by (7.1) `Ση ≤ 2β`; so some `η > 0`, one
(7.2) is strict, and `Ση > 2β`. Here `β = 2α`. -/
theorem budget {α u u' w w' ηa ηa' ηe ηe' : ℝ} (hα : 0 < α) (h0a : 0 ≤ ηa) (h0a' : 0 ≤ ηa') (h0e : 0 ≤ ηe)
    (h0e' : 0 ≤ ηe') (h1a : ηa ≤ α) (h1a' : ηa' ≤ α) (h1e : ηe ≤ α) (h1e' : ηe' ≤ α)
    (h2x : π ≤ u + u' + ηa + ηa' ∧ (0 < ηa + ηa' → π < u + u' + ηa + ηa'))
    (h2y : π ≤ w' + w + ηe' + ηe ∧ (0 < ηe' + ηe → π < w' + w + ηe' + ηe))
    (h4k : u + w ≤ π - 2 * α) (h4l : u' + w' ≤ π - 2 * α) : False := by
  rcases eq_or_lt_of_le (add_nonneg h0a h0a') with h | h
  · rcases eq_or_lt_of_le (add_nonneg h0e' h0e) with h' | h'
    · linarith [h2x.1, h2y.1]
    · linarith [h2x.1, h2y.2 h']
  · linarith [h2x.2 h, h2y.1]


/-! ## The charts -/

/-- The cosine of the exterior turn at `k` of the chord polygon, from the side `kl` (`λ = 2`) to the chord `ka`:
`(L(l,a)² − ρ² − 4)/(4ρ)`, `ρ = L(k,a)`. In the chart at `x` with `k = 1`, `l = −1`, `a = 1 + ρe^{iu}` it is
`cos u`; the turn `u = arccos (turnCos k l a)` is read in both charts from this one expression. -/
def turnCos (k l a : Fin 4 → ℝ) : ℝ := (-mink l a - (-mink k a) - 4) / (4 * √(-mink k a))

theorem det4_cycle (a b c d : Fin 4 → ℝ) : det4 a b c d = det4 c a b d := by simp only [det4_eq]; ring

theorem orient_swap_i (a b c : ℂ) : orient b a c = -orient a b c := by
  simp only [orient, Complex.sub_re, Complex.sub_im]; ring

theorem nsq_i (x y : ℝ) : ‖(x : ℂ) + y * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]

theorem neg_of_sq_i {a b : ℝ} (h : a ^ 2 = b ^ 2) (ha : a ≤ 0) (hb : 0 ≤ b) : a = -b := by
  have := eq_of_sq_eq_i (neg_nonneg.2 ha) hb (by rw [neg_sq]; exact h)
  linarith

/-- **Placement.** `Z − P` from `Q − P`: `(Z − P)|Q − P|² = (Q − P)(D + i·orient P Q Z)`, with
`2D = |Z−P|² + |Q−P|² − |Z−Q|²`, and `orient² = |Z−P|²|Q−P|² − D²`. -/
theorem place (P Q Z : ℂ) :
    (Z - P) * ((‖Q - P‖ ^ 2 : ℝ) : ℂ) = (Q - P) * (((‖Z - P‖ ^ 2 + ‖Q - P‖ ^ 2 - ‖Z - Q‖ ^ 2) / 2 : ℝ) +
      (orient P Q Z : ℂ) * Complex.I) ∧
    orient P Q Z ^ 2 = ‖Z - P‖ ^ 2 * ‖Q - P‖ ^ 2 - ((‖Z - P‖ ^ 2 + ‖Q - P‖ ^ 2 - ‖Z - Q‖ ^ 2) / 2) ^ 2 := by
  have e : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [e, orient, Complex.sub_re, Complex.sub_im]
  refine ⟨?_, by ring⟩
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im] <;> ring

/-- (1.1) with the heights named. -/
theorem chart_sq {ℓ m e₁ e₂ v w : Fin 4 → ℝ} (hF : CuspFrame ℓ m e₁ e₂) (hv0 : mink v v = 0) (hw0 : mink w w = 0)
    {a b : ℝ} (ha : ht ℓ v = a) (hb : ht ℓ w = b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ‖chart ℓ e₁ e₂ v - chart ℓ e₁ e₂ w‖ ^ 2 = -mink v w / (a * b) := by
  have := eq_1_1 hF hv0 hw0 (ha ▸ ha0) (hb ▸ hb0)
  rw [ha, hb] at this
  rw [this]; field_simp

/-- The turn read from a placement: with `|Q − P| = 2`, `|Z − P| = ρ`, `|Z − Q|² = L`, `c = (L − ρ² − 4)/(4ρ)`:
`c ∈ [−1, 1]`, and `Z − P = (Q − P)/2 · ρ(−c ± i sin(arccos c))`, the sign that of `orient P Q Z`. -/
theorem place_turn {P Q Z : ℂ} {ρ L : ℝ} (hρ : 0 < ρ) (hPQ : ‖Q - P‖ ^ 2 = 4) (hZP : ‖Z - P‖ ^ 2 = ρ ^ 2)
    (hZQ : ‖Z - Q‖ ^ 2 = L) :
    -1 ≤ (L - ρ ^ 2 - 4) / (4 * ρ) ∧ (L - ρ ^ 2 - 4) / (4 * ρ) ≤ 1 ∧
      Z - P = (Q - P) / 2 * ((-(ρ * ((L - ρ ^ 2 - 4) / (4 * ρ))) : ℝ) + ((orient P Q Z / 2 : ℝ) : ℂ) * Complex.I) ∧
      (orient P Q Z / (2 * ρ)) ^ 2 = 1 - ((L - ρ ^ 2 - 4) / (4 * ρ)) ^ 2 := by
  obtain ⟨h1, h2⟩ := place P Q Z
  rw [hPQ, hZP, hZQ] at h1 h2
  set c := (L - ρ ^ 2 - 4) / (4 * ρ)
  have hc : (ρ ^ 2 + 4 - L) / 2 = -(2 * ρ * c) := by simp only [c]; field_simp; ring
  have hsq : (orient P Q Z / (2 * ρ)) ^ 2 = 1 - c ^ 2 := by
    rw [div_pow, h2, hc]; field_simp; ring
  have hc1 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg (orient P Q Z / (2 * ρ))]
  refine ⟨by nlinarith, by nlinarith, ?_, hsq⟩
  rw [hc] at h1
  push_cast at h1 ⊢
  linear_combination (1 / 4 : ℂ) * h1

/-- **(7.2) in the chart at `x`.** Heights 1 at `k, l, a, n, a'`, `λ(k,l) = 2`, the chain `a n a'` of two units,
and `Q_x` on the side `det4 x l k · ≥ 0`: with `k − l` as the real direction, `a = k + ρe^{iu}`,
`a' = l + ρ'e^{i(π−u')}`, and `|a − a'| ≤ 2`, so (7.2). -/
theorem old_end {ℓ m e₁ e₂ k l a n a' : Fin 4 → ℝ} (hF : CuspFrame ℓ m e₁ e₂) (nk : mink k k = 0)
    (nl : mink l l = 0) (na : mink a a = 0) (nn : mink n n = 0) (na' : mink a' a' = 0) (hk : ht ℓ k = 1)
    (hl : ht ℓ l = 1) (ha : ht ℓ a = 1) (hn : ht ℓ n = 1) (ha' : ht ℓ a' = 1) (hkl : -mink k l = 4)
    (hka0 : 0 < -mink k a) (hka1 : -mink k a ≤ 1) (hla0 : 0 < -mink l a') (hla1 : -mink l a' ≤ 1)
    (han : -mink a n ≤ 1) (hna : -mink n a' ≤ 1) (hs : 0 ≤ det4 ℓ l k a) (hs' : 0 ≤ det4 ℓ l k a') :
    π ≤ arccos (turnCos k l a) + arccos (turnCos l k a') + arccos √(-mink k a) + arccos √(-mink l a') ∧
      (0 < arccos √(-mink k a) + arccos √(-mink l a') →
        π < arccos (turnCos k l a) + arccos (turnCos l k a') + arccos √(-mink k a) + arccos √(-mink l a')) := by
  set ρ := √(-mink k a)
  set ρ' := √(-mink l a')
  have hρ0 : 0 < ρ := sqrt_pos.2 hka0
  have hρ'0 : 0 < ρ' := sqrt_pos.2 hla0
  have hρ2 : ρ ^ 2 = -mink k a := sq_sqrt hka0.le
  have hρ'2 : ρ' ^ 2 = -mink l a' := sq_sqrt hla0.le
  have hρ1 : ρ ≤ 1 := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hka1
  have hρ'1 : ρ' ≤ 1 := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hla1
  set K := chart ℓ e₁ e₂ k
  set Lc := chart ℓ e₁ e₂ l
  set A := chart ℓ e₁ e₂ a
  set A' := chart ℓ e₁ e₂ a'
  set Nn := chart ℓ e₁ e₂ n
  have one : (1 : ℝ) ≠ 0 := one_ne_zero
  have dKL : ‖Lc - K‖ ^ 2 = 4 := by rw [chart_sq hF nl nk hl hk one one, mink_comm, ← hkl]; ring
  have dLK : ‖K - Lc‖ ^ 2 = 4 := by rw [norm_sub_rev]; exact dKL
  have dAK : ‖A - K‖ ^ 2 = ρ ^ 2 := by rw [chart_sq hF na nk ha hk one one, mink_comm, hρ2]; ring
  have dAL : ‖A - Lc‖ ^ 2 = -mink l a := by rw [chart_sq hF na nl ha hl one one, mink_comm]; ring
  have dA'L : ‖A' - Lc‖ ^ 2 = ρ' ^ 2 := by rw [chart_sq hF na' nl ha' hl one one, mink_comm, hρ'2]; ring
  have dA'K : ‖A' - K‖ ^ 2 = -mink k a' := by rw [chart_sq hF na' nk ha' hk one one, mink_comm]; ring
  have dAN : ‖A - Nn‖ ^ 2 ≤ 1 := by rw [chart_sq hF na nn ha hn one one]; linarith
  have dNA : ‖Nn - A'‖ ^ 2 ≤ 1 := by rw [chart_sq hF nn na' hn ha' one one]; linarith
  have pos : ∀ v, ht ℓ v = 1 → 0 < ht ℓ v := fun v h => by rw [h]; norm_num
  have oA : 0 ≤ orient Lc K A := (hF.det4_nonneg_iff (pos l hl) (pos k hk) (pos a ha)).1 hs
  have oA' : 0 ≤ orient Lc K A' := (hF.det4_nonneg_iff (pos l hl) (pos k hk) (pos a' ha')).1 hs'
  obtain ⟨c1, c2, eA, sA⟩ := place_turn hρ0 dKL dAK dAL
  obtain ⟨c1', c2', eA', sA'⟩ := place_turn hρ'0 dLK dA'L dA'K
  have tc : turnCos k l a = (-mink l a - ρ ^ 2 - 4) / (4 * ρ) := by rw [turnCos, hρ2]
  have tc' : turnCos l k a' = (-mink k a' - ρ' ^ 2 - 4) / (4 * ρ') := by
    rw [turnCos, hρ'2, mink_comm k a']
  rw [← tc] at c1 c2 eA sA
  rw [← tc'] at c1' c2' eA' sA'
  set c := turnCos k l a
  set c' := turnCos l k a'
  set u := arccos c
  set u' := arccos c'
  have cu : cos u = c := cos_arccos c1 c2
  have cu' : cos u' = c' := cos_arccos c1' c2'
  have su : sin u = √(1 - c ^ 2) := sin_arccos c
  have su' : sin u' = √(1 - c' ^ 2) := sin_arccos c'
  have q1 : 0 ≤ 1 - c ^ 2 := by
    have h := mul_nonneg (sub_nonneg.2 c2) (show 0 ≤ c + 1 by linarith)
    linarith [h, show (1 - c) * (c + 1) = 1 - c ^ 2 by ring]
  have q1' : 0 ≤ 1 - c' ^ 2 := by
    have h := mul_nonneg (sub_nonneg.2 c2') (show 0 ≤ c' + 1 by linarith)
    linarith [h, show (1 - c') * (c' + 1) = 1 - c' ^ 2 by ring]
  have hsu : sin u ^ 2 = 1 - c ^ 2 := by rw [su, sq_sqrt q1]
  have hsu' : sin u' ^ 2 = 1 - c' ^ 2 := by rw [su', sq_sqrt q1']
  have su0 : 0 ≤ sin u := by rw [su]; exact sqrt_nonneg _
  have su0' : 0 ≤ sin u' := by rw [su']; exact sqrt_nonneg _
  -- the sides: `orient K Lc A ≤ 0`, `orient Lc K A' ≥ 0`
  have oK : orient K Lc A / (2 * ρ) = -sin u := by
    have h0 : orient K Lc A / (2 * ρ) ≤ 0 := by
      have := orient_swap_i K Lc A
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    exact neg_of_sq_i (by rw [sA, hsu]) h0 su0
  have oL : orient Lc K A' / (2 * ρ') = sin u' := eq_of_sq_eq_i (div_nonneg oA' (by linarith)) su0' (by rw [sA', hsu'])
  have oK' : orient K Lc A / 2 = -(ρ * sin u) := by
    field_simp at oK ⊢; linarith
  have oL' : orient Lc K A' / 2 = ρ' * sin u' := by field_simp at oL ⊢; linarith
  rw [oK'] at eA
  rw [oL'] at eA'
  have hdiff : A - A' = (K - Lc) / 2 * (((2 + ρ * c + ρ' * c' : ℝ) : ℂ) + ((ρ * sin u - ρ' * sin u' : ℝ) : ℂ) * Complex.I) := by
    push_cast at eA eA' ⊢
    linear_combination eA - eA'
  have hN : ‖A - A'‖ ^ 2 = Nold ρ ρ' u u' := by
    rw [hdiff, norm_mul, mul_pow, nsq_i, norm_div, div_pow, dLK]
    simp only [Nold, cos_add, cu, cu', Complex.norm_ofNat]
    linear_combination ρ ^ 2 * hsu + ρ' ^ 2 * hsu'
  have h2 : ‖A - A'‖ ≤ 2 := by
    calc ‖A - A'‖ ≤ ‖A - Nn‖ + ‖Nn - A'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 1 + 1 := add_le_add ((pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 dAN)
          ((pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 dNA)
      _ = 2 := by norm_num
  have hN4 : Nold ρ ρ' u u' ≤ 4 := by
    rw [← hN]; have := pow_le_pow_left₀ (norm_nonneg _) h2 2; norm_num at this; exact this
  have := eq_7_2 hρ0 hρ1 hρ'0 hρ'1 (arccos_nonneg c) (arccos_nonneg c') hN4
  exact ⟨by linarith [this.1], fun h => by linarith [this.2 h]⟩


/-- A placement with the side read: from `(Z − P)|Q−P|² = (Q−P)(D + i·or)`, `κD = d`, `κ·or = o` (`κ` real),
`(Z − P)·(κ|Q−P|²) = (Q − P)(d + i o)` (stated for `Z − P`, `Q − P` as two points). -/
theorem place_scale {Q Z : ℂ} {N D o' κ d o : ℝ} (h : Z * (N : ℂ) = Q * ((D : ℂ) + (o' : ℂ) * Complex.I))
    (hd : κ * D = d) (ho : κ * o' = o) : Z * ((κ * N : ℝ) : ℂ) = Q * ((d : ℂ) + (o : ℂ) * Complex.I) := by
  rw [← hd, ← ho]; push_cast; linear_combination (κ : ℂ) * h

theorem norm_scale {Z Y W : ℂ} {κ : ℝ} (h : Z * (κ : ℂ) = Y * W) : ‖Z‖ ^ 2 * κ ^ 2 = ‖Y‖ ^ 2 * ‖W‖ ^ 2 := by
  have h' := congrArg (‖·‖) h
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h'
  rw [← sq_abs κ, ← mul_pow, h', mul_pow]

/-- **(7.3) and (7.4) in the chart at `k`** (frame `(k, x, f₁, f₂)`: `x` at 0, height 1). By (1.1), `|ŷ| = μ`,
`|l̂| = |l̂ − ŷ| = 1/2`, `|â| = 1/ρ`, `|ê − ŷ| = 1/σ`, and the sides of `a`, `y`, `e`, `x` from `det4`: with
`ω = ŷ/μ`, `l̂ = ωe^{−iα}/2`, `â = −ωe^{−iU}/ρ`, `ê = ω(μ + e^{iV}/σ)`, `U = u + α`, `V = w + α`. So
`L(a,e)²/q = F`, and `L(a,y)² ≥ q`, `L(e,x)² ≥ q` give `cos U ≥ −K_ρ`, `cos V ≥ −K_σ`; (7.4) gives
`u + w ≤ π − β`. -/
theorem gained_end {k x y l a e : Fin 4 → ℝ} {q : ℝ} (nk : mink k k = 0) (nx : mink x x = 0) (ny : mink y y = 0)
    (nl : mink l l = 0) (na : mink a a = 0) (ne : mink e e = 0) (hq : 3 / 4 ≤ q) (hq1 : q ≤ 1)
    (hxy : -mink x y = q) (hkx : -mink k x = 1) (hky : -mink k y = 1) (hkl : -mink k l = 4)
    (hxl : -mink x l = 1) (hyl : -mink y l = 1) (hxa : -mink x a = 1) (hye : -mink y e = 1)
    (hka : q ≤ -mink k a) (hka1 : -mink k a ≤ 1) (hke : q ≤ -mink k e) (hke1 : -mink k e ≤ 1)
    (hay : q ≤ -mink a y) (hex : q ≤ -mink e x) (hae : q ≤ -mink a e)
    (hsa : 0 ≤ det4 x l k a) (hsy : 0 ≤ det4 x l k y) (hse : 0 ≤ det4 y k l e) :
    arccos (turnCos k l a) + arccos (turnCos k l e) ≤ π - 2 * arccos √q := by
  obtain ⟨f₁, f₂, hG⟩ := exists_frame nk nx (by linarith : mink k x = -1)
  have hq0 : 0 < q := by linarith
  set μ := √q
  have hμ0 : 0 < μ := sqrt_pos.2 hq0
  have hμ2 : μ ^ 2 = q := sq_sqrt hq0.le
  set sα := √(1 - q)
  have hsα2 : sα ^ 2 = 1 - q := sq_sqrt (by linarith)
  have hsα0 : 0 ≤ sα := sqrt_nonneg _
  have hka0 : 0 < -mink k a := by linarith
  have hke0 : 0 < -mink k e := by linarith
  set ρ := √(-mink k a)
  set σ := √(-mink k e)
  have hρ0 : 0 < ρ := sqrt_pos.2 hka0
  have hσ0 : 0 < σ := sqrt_pos.2 hke0
  have hρ2 : ρ ^ 2 = -mink k a := sq_sqrt hka0.le
  have hσ2 : σ ^ 2 = -mink k e := sq_sqrt hke0.le
  -- heights in the chart at `k`
  have htx : ht k x = 1 := hG.ht_m
  have hty : ht k y = 1 := by simp only [ht]; rw [mink_comm]; exact hky
  have htl : ht k l = 4 := by simp only [ht]; rw [mink_comm]; exact hkl
  have hta : ht k a = ρ ^ 2 := by simp only [ht]; rw [mink_comm, hρ2]
  have hte : ht k e = σ ^ 2 := by simp only [ht]; rw [mink_comm, hσ2]
  have n1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have n4 : (4 : ℝ) ≠ 0 := by norm_num
  have nρ : ρ ^ 2 ≠ 0 := by positivity
  have nσ : σ ^ 2 ≠ 0 := by positivity
  set X := chart k f₁ f₂ x
  set Y := chart k f₁ f₂ y
  set Lh := chart k f₁ f₂ l
  set Ah := chart k f₁ f₂ a
  set Eh := chart k f₁ f₂ e
  have hX : X = 0 := hG.chart_m
  have dY : ‖Y - X‖ ^ 2 = q := by rw [chart_sq hG ny nx hty htx n1 n1, mink_comm, hxy]; ring
  have dL : ‖Lh - X‖ ^ 2 = 1 / 4 := by rw [chart_sq hG nl nx htl htx n4 n1, mink_comm, hxl]; norm_num
  have dLY : ‖Lh - Y‖ ^ 2 = 1 / 4 := by rw [chart_sq hG nl ny htl hty n4 n1, mink_comm, hyl]; norm_num
  have dA : ‖Ah - X‖ ^ 2 = 1 / ρ ^ 2 := by rw [chart_sq hG na nx hta htx nρ n1, mink_comm, hxa]; ring
  have dAL : ‖Ah - Lh‖ ^ 2 = -mink l a / (ρ ^ 2 * 4) := by rw [chart_sq hG na nl hta htl nρ n4, mink_comm]
  have dEY : ‖Eh - Y‖ ^ 2 = 1 / σ ^ 2 := by rw [chart_sq hG ne ny hte hty nσ n1, mink_comm, hye]; ring
  have dEL : ‖Eh - Lh‖ ^ 2 = -mink l e / (σ ^ 2 * 4) := by rw [chart_sq hG ne nl hte htl nσ n4, mink_comm]
  have dAE : ‖Ah - Eh‖ ^ 2 = -mink a e / (ρ ^ 2 * σ ^ 2) := chart_sq hG na ne hta hte nρ nσ
  have dAY : ‖Ah - Y‖ ^ 2 = -mink a y / (ρ ^ 2 * 1) := chart_sq hG na ny hta hty nρ n1
  have dEX : ‖Eh - X‖ ^ 2 = -mink e x / (σ ^ 2 * 1) := chart_sq hG ne nx hte htx nσ n1
  -- the sides
  have pos1 : 0 < ht k x := by rw [htx]; norm_num
  have posl : 0 < ht k l := by rw [htl]; norm_num
  have posy : 0 < ht k y := by rw [hty]; norm_num
  have oA : 0 ≤ orient X Lh Ah :=
    (hG.det4_nonneg_iff pos1 posl (by rw [hta]; positivity)).1 (by rw [← det4_cycle]; exact hsa)
  have oY : 0 ≤ orient X Lh Y := (hG.det4_nonneg_iff pos1 posl posy).1 (by rw [← det4_cycle]; exact hsy)
  have oE : 0 ≤ orient Lh Y Eh :=
    (hG.det4_nonneg_iff posl posy (by rw [hte]; positivity)).1 (by rw [← det4_cycle, ← det4_cycle]; exact hse)
  -- the turns
  set c := turnCos k l a
  set cw := turnCos k l e
  have tc : c = (-mink l a - ρ ^ 2 - 4) / (4 * ρ) := by simp only [c, turnCos]; rw [hρ2]
  have tcw : cw = (-mink l e - σ ^ 2 - 4) / (4 * σ) := by simp only [cw, turnCos]; rw [hσ2]
  -- placement of `l̂`: `l̂ · 2μ = ŷ(μ − i sα)`
  obtain ⟨pL, sL⟩ := place X Y Lh
  rw [dY, dL, dLY] at pL sL
  have or1 : orient X Y Lh = -(μ * sα / 2) := by
    have h0 : orient X Y Lh ≤ 0 := by
      have := orient_cycle Lh X Y; have := orient_swap_i X Lh Y; linarith
    apply neg_of_sq_i _ h0 (by positivity)
    rw [sL, show (μ * sα / 2) ^ 2 = μ ^ 2 * sα ^ 2 / 4 by ring, hμ2, hsα2]; ring
  rw [or1, hX, sub_zero, sub_zero] at pL
  have pL' : Lh * ((2 * μ : ℝ) : ℂ) = Y * ((μ : ℂ) + ((-sα : ℝ) : ℂ) * Complex.I) := by
    have h := place_scale (N := q) (D := (1 / 4 + q - 1 / 4) / 2) (o' := -(μ * sα / 2)) (κ := 2 / μ) (d := μ)
      (o := -sα) pL (by rw [← hμ2]; field_simp; ring) (by field_simp)
    rwa [show 2 / μ * q = 2 * μ by rw [← hμ2]; field_simp] at h
  -- placement of `â`: `â ρ = l̂ · 2(−c + i s)`
  obtain ⟨pA, sA⟩ := place X Lh Ah
  rw [dA, dL, dAL] at pA sA
  rw [show Ah - X = Ah by rw [hX, sub_zero], show Lh - X = Lh by rw [hX, sub_zero]] at pA
  have hD2 : 4 * ρ * ((1 / ρ ^ 2 + 1 / 4 - -mink l a / (ρ ^ 2 * 4)) / 2) = -2 * c := by
    rw [tc]; field_simp; ring
  have sA' : (orient X Lh Ah * (2 * ρ)) ^ 2 = 1 - c ^ 2 := by
    rw [mul_pow, sA, tc]; field_simp; ring
  have q1 : 0 ≤ 1 - c ^ 2 := by rw [← sA']; exact sq_nonneg _
  obtain ⟨c1, c2⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one c).1 (by linarith))
  have hs : sin (arccos c) = orient X Lh Ah * (2 * ρ) := by
    rw [sin_arccos]
    exact (eq_of_sq_eq_i (a := √(1 - c ^ 2)) (c := orient X Lh Ah * (2 * ρ)) (sqrt_nonneg _)
      (mul_nonneg oA (by positivity)) (by rw [sq_sqrt q1, sA']))
  have pA' : Ah * (ρ : ℝ) = Lh * (((-2 * c : ℝ) : ℂ) + ((2 * sin (arccos c) : ℝ) : ℂ) * Complex.I) := by
    have h := place_scale (N := 1 / 4) (D := (1 / ρ ^ 2 + 1 / 4 - -mink l a / (ρ ^ 2 * 4)) / 2)
      (o' := orient X Lh Ah) (κ := 4 * ρ) pA hD2 (show 4 * ρ * orient X Lh Ah = 2 * sin (arccos c) by rw [hs]; ring)
    rw [show 4 * ρ * (1 / 4) = ρ by ring] at h
    exact h
  -- placement of `ê`: `(ê − ŷ) σ = (l̂ − ŷ) · 2(−c_w − i s_w)`
  obtain ⟨pE, sE⟩ := place Y Lh Eh
  rw [dLY, dEY, dEL] at pE sE
  have hD3 : 4 * σ * ((1 / σ ^ 2 + 1 / 4 - -mink l e / (σ ^ 2 * 4)) / 2) = -2 * cw := by
    rw [tcw]; field_simp; ring
  have sE' : (orient Y Lh Eh * (2 * σ)) ^ 2 = 1 - cw ^ 2 := by
    rw [mul_pow, sE, tcw]; field_simp; ring
  have q1w : 0 ≤ 1 - cw ^ 2 := by rw [← sE']; exact sq_nonneg _
  obtain ⟨c1w, c2w⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one cw).1 (by linarith))
  have oE' : orient Y Lh Eh ≤ 0 := by have := orient_swap_i Lh Y Eh; linarith
  have hsw : sin (arccos cw) = -(orient Y Lh Eh * (2 * σ)) := by
    rw [sin_arccos]
    exact eq_of_sq_eq_i (a := √(1 - cw ^ 2)) (c := -(orient Y Lh Eh * (2 * σ))) (sqrt_nonneg _)
      (neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg oE' (by positivity)))
      (by rw [sq_sqrt q1w, neg_sq, sE'])
  have pE' : (Eh - Y) * (σ : ℝ) = (Lh - Y) * (((-2 * cw : ℝ) : ℂ) + ((-(2 * sin (arccos cw)) : ℝ) : ℂ) * Complex.I) := by
    have h := place_scale (N := 1 / 4) (D := (1 / σ ^ 2 + 1 / 4 - -mink l e / (σ ^ 2 * 4)) / 2)
      (o' := orient Y Lh Eh) (κ := 4 * σ) pE hD3
      (show 4 * σ * orient Y Lh Eh = -(2 * sin (arccos cw)) by rw [hsw]; ring)
    rw [show 4 * σ * (1 / 4) = σ by ring] at h
    exact h
  -- the angles `U = u + α`, `V = w + α`, `α = arccos μ`
  have hμ1 : μ ≤ 1 := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hq1
  have cα : cos (arccos μ) = μ := cos_arccos (by linarith) hμ1
  have sα' : sin (arccos μ) = sα := by rw [sin_arccos, hμ2]
  set s := sin (arccos c)
  set sw := sin (arccos cw)
  have cU : cos (arccos c + arccos μ) = c * μ - s * sα := by rw [cos_add, cos_arccos c1 c2, cα, sα']
  have sU : sin (arccos c + arccos μ) = s * μ + c * sα := by rw [sin_add, cos_arccos c1 c2, cα, sα']
  have cV : cos (arccos cw + arccos μ) = cw * μ - sw * sα := by rw [cos_add, cos_arccos c1w c2w, cα, sα']
  have sV : sin (arccos cw + arccos μ) = sw * μ + cw * sα := by rw [sin_add, cos_arccos c1w c2w, cα, sα']
  have pyth : s ^ 2 + c ^ 2 = 1 := by rw [← cos_arccos c1 c2]; exact sin_sq_add_cos_sq _
  have pythw : sw ^ 2 + cw ^ 2 = 1 := by rw [← cos_arccos c1w c2w]; exact sin_sq_add_cos_sq _
  set U := arccos c + arccos μ
  set V := arccos cw + arccos μ
  have pythU : sin U ^ 2 + cos U ^ 2 = 1 := sin_sq_add_cos_sq U
  have pythV : sin V ^ 2 + cos V ^ 2 = 1 := sin_sq_add_cos_sq V
  -- `â ρμ = ŷ(−cos U + i sin U)`, `ê σμ = ŷ(σμ + cos V + i sin V)`
  have hA : Ah * ((ρ * μ : ℝ) : ℂ) = Y * (((-cos U : ℝ) : ℂ) + ((sin U : ℝ) : ℂ) * Complex.I) := by
    rw [cU, sU]; push_cast at pA' pL' ⊢
    linear_combination (μ : ℂ) * pA' + (-(c : ℂ) + (s : ℂ) * Complex.I) * pL' -
      (s : ℂ) * Y * (sα : ℂ) * Complex.I_sq
  have hE : Eh * ((σ * μ : ℝ) : ℂ) = Y * (((σ * μ + cos V : ℝ) : ℂ) + ((sin V : ℝ) : ℂ) * Complex.I) := by
    rw [cV, sV]; push_cast at pE' pL' ⊢
    linear_combination (μ : ℂ) * pE' + (-(cw : ℂ) - (sw : ℂ) * Complex.I) * pL' +
      Y * (sw : ℂ) * (sα : ℂ) * Complex.I_sq
  have hY : ‖Y‖ ^ 2 = μ ^ 2 := by rw [hμ2, ← dY, hX, sub_zero]
  -- `F`, and the bounds on `U`, `V`
  have hAE : (Ah - Eh) * ((ρ * σ * μ : ℝ) : ℂ) = Y * (((-(σ * cos U) - ρ * (σ * μ + cos V)) : ℝ) +
      ((σ * sin U - ρ * sin V : ℝ) : ℂ) * Complex.I) := by
    push_cast at hA hE ⊢
    linear_combination (σ : ℂ) * hA - (ρ : ℂ) * hE
  have hAY : (Ah - Y) * ((ρ * μ : ℝ) : ℂ) = Y * (((-cos U - ρ * μ) : ℝ) + ((sin U : ℝ) : ℂ) * Complex.I) := by
    push_cast at hA ⊢
    linear_combination hA
  have nAE := norm_scale hAE
  have nAY := norm_scale hAY
  have nE := norm_scale hE
  rw [hY, nsq_i] at nAE nAY nE
  rw [dAE] at nAE
  rw [dAY] at nAY
  have dE0 : ‖Eh‖ ^ 2 = -mink e x / (σ ^ 2 * 1) := by rw [← dEX, hX, sub_zero]
  rw [dE0] at nE
  have nμ : μ ^ 2 ≠ 0 := by positivity
  have Fμ : μ ^ 2 * Fb μ ρ σ U V = ρ ^ 2 * σ ^ 2 * μ ^ 2 + ρ ^ 2 + σ ^ 2 + 2 * ρ * σ * cos (U + V) +
      2 * ρ * σ * μ * (σ * cos U + ρ * cos V) := by unfold Fb; field_simp; ring
  have FAE : -mink a e = μ ^ 2 * Fb μ ρ σ U V := by
    have h1 : -mink a e / (ρ ^ 2 * σ ^ 2) * (ρ * σ * μ) ^ 2 = μ ^ 2 * -mink a e := by field_simp
    rw [h1] at nAE
    rw [mul_left_cancel₀ nμ nAE, Fμ, cos_add U V]
    linear_combination σ ^ 2 * pythU + ρ ^ 2 * pythV
  have FAY : -mink a y = 1 + 2 * ρ * μ * cos U + ρ ^ 2 * μ ^ 2 := by
    have h1 : -mink a y / (ρ ^ 2 * 1) * (ρ * μ) ^ 2 = μ ^ 2 * -mink a y := by field_simp
    rw [h1] at nAY
    rw [mul_left_cancel₀ nμ nAY]
    linear_combination pythU
  have FEX : -mink e x = 1 + 2 * σ * μ * cos V + σ ^ 2 * μ ^ 2 := by
    have h1 : -mink e x / (σ ^ 2 * 1) * (σ * μ) ^ 2 = μ ^ 2 * -mink e x := by field_simp
    rw [h1] at nE
    rw [mul_left_cancel₀ nμ nE]
    linear_combination pythV
  have hK : ∀ r, 0 < r → 2 * r * μ * Kb μ r = μ ^ 2 * r ^ 2 + 1 - μ ^ 2 := fun r hr => by
    unfold Kb; field_simp; ring
  have kb : ∀ r C L, 0 < r → L = 1 + 2 * r * μ * C + r ^ 2 * μ ^ 2 → q ≤ L → -Kb μ r ≤ C := fun r C L hr hL hq' => by
    by_contra hneg
    push Not at hneg
    have h1 := mul_neg_of_pos_of_neg (by positivity : 0 < 2 * r * μ) (by linarith : Kb μ r + C < 0)
    have h2 : 2 * r * μ * (Kb μ r + C) = L - μ ^ 2 := by rw [mul_add, hK r hr, hL]; ring
    linarith
  have hρμ : μ ≤ ρ := sqrt_le_sqrt hka
  have hσμ : μ ≤ σ := sqrt_le_sqrt hke
  have hρ1 : ρ ≤ 1 := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hka1
  have hσ1 : σ ≤ 1 := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hke1
  have hF : 1 ≤ Fb μ ρ σ U V :=
    le_of_mul_le_mul_left (by rw [mul_one, ← FAE, hμ2]; exact hae) (by positivity : 0 < μ ^ 2)
  have := eq_7_4 (by rw [hμ2]; exact hq) hμ0 hρμ hρ1 hσμ hσ1 (add_nonneg (arccos_nonneg _) (arccos_nonneg _))
    (by linarith [arccos_le_pi c]) (add_nonneg (arccos_nonneg _) (arccos_nonneg _)) (by linarith [arccos_le_pi cw])
    (kb ρ _ _ hρ0 FAY hay) (kb σ _ _ hσ0 FEX hex) hF
  linarith


/-! ## `A ≠ E`, and the assembly -/

/-- The text's `β/2`: with (6.2)'s `β = kiteBendN`, `arccos √q = β/2`. -/
theorem bend_half {x y k l : Fin 4 → ℝ} {q : ℝ} (nx : mink x x = 0) (ny : mink y y = 0) (nk : mink k k = 0)
    (nl : mink l l = 0) (hxy : -mink x y = q) (hxk : -mink x k = 1) (hxl : -mink x l = 1) (hyk : -mink y k = 1)
    (hyl : -mink y l = 1) (hkl : -mink k l = 4) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    arccos √q = kiteBendN x y k l / 2 := by
  have h := (eq_6_2 nx ny nk nl hxy hxk hxl hyk hyl hkl hq0 hq1).2.2.2.2
  have hβ0 : 0 ≤ kiteBendN x y k l := arccos_nonneg _
  have hβπ : kiteBendN x y k l ≤ π := arccos_le_pi _
  have hc : 0 ≤ cos (kiteBendN x y k l / 2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  rw [h, sqrt_sq hc, arccos_cos (by linarith) (by linarith [pi_pos])]

variable {N : Net}

/-- **`A ≠ E`** (§7; the one use there of degree at least 4). The faces `kAx`, `kxy`, `kyE` make `A, x, y, E`
consecutive in the link of `k`; `A = E` would close the link at three vertices, giving `deg k = 3`, which
`nets_deg` allows only for the tetrahedron, where no vertex has degree 6. Likewise `A' ≠ E'` at `l`
(`A = n₂`, `E = r₄`, `A' = n₄`, `E' = r₂`). -/
theorem a_ne_e (hPr : N.IsPrimeSixNet) {x y : Fin N.V} (hxy : (x, y) ∈ N.dedges) (hdx : N.deg x = 6)
    (hdy : N.deg y = 6) : N.linkIter x y 2 ≠ N.linkIter y x 4 ∧ N.linkIter x y 4 ≠ N.linkIter y x 2 := by
  obtain ⟨hN, -, hL, -, -, -⟩ := isPrimeSixNet_parts hPr
  obtain ⟨hdeg, h3⟩ := nets_deg hPr
  have hyx : (y, x) ∈ N.dedges := dedge_symm hN hxy
  have ax := dart_face hN hxy
  have ay := dart_face hN hyx
  have it : ∀ v a j, N.linkIter v a (j + 1) = N.linkNext v (N.linkIter v a j) := fun v a j => by
    simp only [linkIter_eq_iterate, Function.iterate_succ_apply']
  have i0 : ∀ v a, N.linkIter v a 0 = a := fun v a => by simp only [linkIter_eq_iterate, Function.iterate_zero, id]
  have big : N.V ≠ 4 := fun hV => by
    have hinj : Function.Injective (fun i : Fin 6 => N.linkIter x y i) := fun i j h => by
      by_contra hij
      exact iter_ne_mod_i hN (hL x) ax hdx (i := i) (j := j) (by omega) h
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    omega
  have three : ∀ m a, (a, N.linkNext m a) ∈ N.linkArcs m → N.linkIter m a 3 = a → False := fun m a harc h => by
    by_cases h0 : 3 % N.deg m = 0
    · have hle := Nat.le_of_dvd (by norm_num) (Nat.dvd_of_mod_eq_zero h0)
      exact big (h3 m (le_antisymm hle (hdeg m).1))
    · exact linkIter_ne hN (hL m) harc h0 h
  have step3 : ∀ m a, N.linkIter m a 3 = N.linkNext m (N.linkNext m (N.linkNext m a)) := fun m a => by
    rw [it, it, it, i0]
  constructor
  · -- the link of `k = n₁`: `A → x → y → E`
    intro hAE
    set k := N.linkNext x y
    have dxk : (x, k) ∈ N.dedges := by have := linkIter_dedge hN ax 1; rwa [it, i0] at this
    have dyk : (y, k) ∈ N.dedges := sig_mem hN hxy
    have dkA : (k, N.linkNext x k) ∈ N.dedges := sig_mem hN dxk
    have s1 : N.linkNext k (N.linkNext x k) = x := linkNext_linkNext hN dxk
    have yk : N.linkNext y k = x := linkNext_linkNext hN hxy
    have s2 : N.linkNext k x = y := by have := linkNext_linkNext hN dyk; rwa [yk] at this
    have hk5 : N.linkIter y x 5 = k := by
      have h1 : N.linkIter y k 1 = x := by rw [it, i0, yk]
      rw [← h1, ← linkIter_add]
      exact iter_six_i hN (hL y) (dart_face hN dyk) hdy
    have dyE : (y, N.linkIter y x 4) ∈ N.dedges := linkIter_dedge hN ay 4
    have yE : N.linkNext y (N.linkIter y x 4) = k := by rw [← it, hk5]
    have dEk : (N.linkIter y x 4, k) ∈ N.dedges := by have := sig_mem hN dyE; simp only [sig] at this; rwa [yE] at this
    have s3 : N.linkNext (N.linkIter y x 4) k = y := by have := linkNext_linkNext hN dyE; rwa [yE] at this
    have s4 : N.linkNext k y = N.linkIter y x 4 := by have := linkNext_linkNext hN dEk; rwa [s3] at this
    have hA : N.linkIter x y 2 = N.linkNext x k := by rw [it, it, i0]
    rw [hA] at hAE
    exact three k _ (dart_face hN dkA) (by rw [step3, s1, s2, s4, hAE])
  · -- the link of `l = r₁`: `E' → y → x → A'`
    intro hAE
    set l := N.linkNext y x
    have dyl : (y, l) ∈ N.dedges := by have := linkIter_dedge hN ay 1; rwa [it, i0] at this
    have dxl : (x, l) ∈ N.dedges := sig_mem hN hyx
    have xl : N.linkNext x l = y := linkNext_linkNext hN hyx
    have hl5 : N.linkIter x y 5 = l := by
      have h1 : N.linkIter x l 1 = y := by rw [it, i0, xl]
      rw [← h1, ← linkIter_add]
      exact iter_six_i hN (hL x) (dart_face hN dxl) hdx
    have dxA : (x, N.linkIter x y 4) ∈ N.dedges := linkIter_dedge hN ax 4
    have xA : N.linkNext x (N.linkIter x y 4) = l := by rw [← it, hl5]
    have dAl : (N.linkIter x y 4, l) ∈ N.dedges := by have := sig_mem hN dxA; simp only [sig] at this; rwa [xA] at this
    have t1 : N.linkNext (N.linkIter x y 4) l = x := by have := linkNext_linkNext hN dxA; rwa [xA] at this
    have t2 : N.linkNext l x = N.linkIter x y 4 := by have := linkNext_linkNext hN dAl; rwa [t1] at this
    have t3 : N.linkNext l y = x := by have := linkNext_linkNext hN dxl; rwa [xl] at this
    have dlE : (l, N.linkNext y l) ∈ N.dedges := sig_mem hN dyl
    have t4 : N.linkNext l (N.linkNext y l) = y := linkNext_linkNext hN dyl
    have hE : N.linkIter y x 2 = N.linkNext y l := by rw [it, it, i0]
    rw [hE] at hAE
    exact three l _ (dart_face hN dlE) (by rw [step3, t4, t3, t2, hAE])

/-- **§7, the bend budget**: the case left by §6 is impossible. In the shape of the library's `cell_closure`
(`notes/idealprime/informal/PartnerInterface.lean` checks that `partner` supplies it), with `q ≥ 3/4` from §6's
four unit chunks. (7.2) at `x` and at `y` (`old_end`), (7.4) at `k` and at `l` (`gained_end`, the second with
`x ↔ y`, `k ↔ l`), (7.1) for the four chords, and `budget`; `α = arccos √q` is `β/2` (`bend_half`). -/
theorem bend_budget (R : RivinWitness N) {q : ℝ} {x y k l a n a' e n' e' : Fin N.V}
    (hqd : -mink (R.vec x) (R.vec y) = q) (hq : 3 / 4 ≤ q) (hq1 : q < 1)
    (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hxk : -mink (R.vec x) (R.vec k) = 1) (hxl : -mink (R.vec x) (R.vec l) = 1)
    (hyk : -mink (R.vec y) (R.vec k) = 1) (hyl : -mink (R.vec y) (R.vec l) = 1)
    (hxa : -mink (R.vec x) (R.vec a) = 1) (hxn : -mink (R.vec x) (R.vec n) = 1)
    (hxa' : -mink (R.vec x) (R.vec a') = 1) (hye : -mink (R.vec y) (R.vec e) = 1)
    (hyn' : -mink (R.vec y) (R.vec n') = 1) (hye' : -mink (R.vec y) (R.vec e') = 1)
    (hkl : -mink (R.vec k) (R.vec l) = 4)
    (hka : -mink (R.vec k) (R.vec a) ≤ 1) (han : -mink (R.vec a) (R.vec n) ≤ 1)
    (hna' : -mink (R.vec n) (R.vec a') ≤ 1) (ha'l : -mink (R.vec a') (R.vec l) ≤ 1)
    (hke : -mink (R.vec k) (R.vec e) ≤ 1) (hen' : -mink (R.vec e) (R.vec n') ≤ 1)
    (hn'e' : -mink (R.vec n') (R.vec e') ≤ 1) (he'l : -mink (R.vec e') (R.vec l) ≤ 1)
    (hka0 : k ≠ a) (hla0 : l ≠ a') (hke0 : k ≠ e) (hle0 : l ≠ e') (hae : a ≠ e) (hae' : a' ≠ e')
    (hsx : ∀ p, 0 ≤ det4 (R.vec x) (R.vec l) (R.vec k) (R.vec p))
    (hsy : ∀ p, 0 ≤ det4 (R.vec y) (R.vec k) (R.vec l) (R.vec p)) : False := by
  have hq0 : 0 < q := by linarith
  have cm : ∀ u v, -mink (R.vec u) (R.vec v) = -mink (R.vec v) (R.vec u) := fun u v => by rw [mink_comm]
  have ne_of : ∀ {u v w}, -mink (R.vec u) (R.vec v) = 1 → -mink (R.vec u) (R.vec w) = q → v ≠ w :=
    fun h1 h2 h => by rw [h] at h1; linarith
  have hyx : -mink (R.vec y) (R.vec x) = q := by rw [cm]; exact hqd
  -- (7.2) at `x`, in the chart at `x`
  obtain ⟨f₁, f₂, hF⟩ := exists_frame (R.null x) (R.null k) (by linarith : mink (R.vec x) (R.vec k) = -1)
  have htx : ∀ v, -mink (R.vec x) (R.vec v) = 1 → ht (R.vec x) (R.vec v) = 1 := fun v h => by
    simp only [ht]; rw [mink_comm]; exact h
  have Ox := old_end hF (R.null k) (R.null l) (R.null a) (R.null n) (R.null a') (htx k hxk) (htx l hxl)
    (htx a hxa) (htx n hxn) (htx a' hxa') hkl (by linarith [hmin k a hka0]) hka
    (by linarith [hmin l a' hla0]) (by rw [cm]; exact ha'l) han hna' (hsx a) (hsx a')
  -- (7.2) at `y`, in the chart at `y`
  obtain ⟨g₁, g₂, hG⟩ := exists_frame (R.null y) (R.null l) (by linarith : mink (R.vec y) (R.vec l) = -1)
  have hty : ∀ v, -mink (R.vec y) (R.vec v) = 1 → ht (R.vec y) (R.vec v) = 1 := fun v h => by
    simp only [ht]; rw [mink_comm]; exact h
  have Oy := old_end hG (R.null l) (R.null k) (R.null e') (R.null n') (R.null e) (hty l hyl) (hty k hyk)
    (hty e' hye') (hty n' hyn') (hty e hye) (by rw [cm]; exact hkl) (by linarith [hmin l e' hle0])
    (by rw [cm]; exact he'l) (by linarith [hmin k e hke0]) hke (by rw [cm]; exact hn'e')
    (by rw [cm]; exact hen') (hsy e') (hsy e)
  -- (7.4) at `k` and at `l`
  have Gk := gained_end (R.null k) (R.null x) (R.null y) (R.null l) (R.null a) (R.null e) hq hq1.le hqd
    (by rw [cm]; exact hxk) (by rw [cm]; exact hyk) hkl hxl hyl hxa hye (hmin k a hka0) hka (hmin k e hke0) hke
    (hmin a y (ne_of hxa hqd)) (hmin e x (ne_of hye hyx)) (hmin a e hae) (hsx a) (hsx y) (hsy e)
  have Gl := gained_end (R.null l) (R.null y) (R.null x) (R.null k) (R.null e') (R.null a') hq hq1.le hyx
    (by rw [cm]; exact hyl) (by rw [cm]; exact hxl) (by rw [cm]; exact hkl) hyk hxk hye' hxa'
    (hmin l e' hle0) (by rw [cm]; exact he'l) (hmin l a' hla0) (by rw [cm]; exact ha'l)
    (hmin e' x (ne_of hye' hyx)) (hmin a' y (ne_of hxa' hqd)) (hmin e' a' (Ne.symm hae')) (hsy e') (hsy x) (hsx a')
  -- (7.1) for the four chords
  have hμ1 : √q < 1 := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_lt_sqrt hq0.le hq1
  have hα : 0 < arccos √q := arccos_pos.2 hμ1
  have h71 : ∀ u v, u ≠ v → arccos √(-mink (R.vec u) (R.vec v)) ≤ arccos √q := fun u v h =>
    eq_7_1 (arccos_nonneg _) (arccos_le_pi _) (by
      rw [cos_arccos (by linarith [sqrt_nonneg q]) hμ1.le]; exact sqrt_le_sqrt (hmin u v h))
  exact budget hα (arccos_nonneg _) (arccos_nonneg _) (arccos_nonneg _) (arccos_nonneg _) (h71 k a hka0)
    (h71 l a' hla0) (h71 k e hke0) (h71 l e' hle0) Ox Oy Gk (by linarith [Gl])

end

end IdealPrime.Informal
