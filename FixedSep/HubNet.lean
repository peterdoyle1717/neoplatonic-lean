import FixedSep.HubModel
import FixedSep.ConeAssembly

/-!
# E4 packet 6b: the hub estimates on the net

(H1)–(H3) of the E4-rest plan's packet 6 on the net, against packet 6a's model `1/σ` (`HubModel`).
-/

set_option autoImplicit false

namespace FixedSep.HubNet

noncomputable section

open FixedSep Net Complex Metric Set Fin.NatCast Seam LatChart LatDev SeamLoad OuterFan NetDiscs BlendLoad HubModel
open scoped Real

variable {N : Net}

/-! ## The hub trial and the hub references -/

/-- The hub trial: `0` at the hub `h₀` and at its neighbours, the pins; `qOut` elsewhere. -/
def hubTrial (N : Net) (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (h₀ : Fin N.V) : Fin N.V → ℝ :=
  fun x => if x = h₀ ∨ N.adjB h₀ x = true then 0 else DiscBound.qOut hN f x

/-- The hub references: `π/3` on the faces at `h₀`, the chord angles of `f` elsewhere. -/
def hubRef (N : Net) (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (h₀ : Fin N.V) :
    Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ :=
  fun g j => if ∃ a, N.faceVertex g a = h₀ then π / 3 else chordAngle (fun v => f (N.vtxPt hN v)) g j

theorem hubTrial_eq (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (h₀ x : Fin N.V) :
    hubTrial N hN f h₀ x = if x = h₀ ∨ N.adjB h₀ x = true then 0 else DiscBound.qOut hN f x :=
  rfl

theorem hubRef_eq (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (h₀ : Fin N.V) (g : Fin N.V × Fin N.V × Fin N.V)
    (j : Fin 3) :
    hubRef N hN f h₀ g j =
      if ∃ a, N.faceVertex g a = h₀ then π / 3 else chordAngle (fun v => f (N.vtxPt hN v)) g j :=
  rfl

/-! ## Fix 2: a unit factor -/

theorem chordAngle_const_mul {ι : Type*} {c : ℂ} (hc : ‖c‖ = 1) (P : ι → ℂ) (F : ι × ι × ι) (j : Fin 3) :
    chordAngle (fun u => c * P u) F j = chordAngle P F j := by
  simp only [chordAngle, ← mul_sub, norm_mul, hc, one_mul]

theorem cornerRatio_const_mul {ι : Type*} {c : ℂ} (hc : c ≠ 0) (P : ι → ℂ) (F : ι × ι × ι) (j : Fin 3) :
    cornerRatio (fun u => c * P u) F j = cornerRatio P F j := by
  simp only [cornerRatio, ← mul_sub]
  exact mul_div_mul_left _ _ hc

theorem ccw_const_mul {c : ℂ} (hc : c ≠ 0) (X : ℤ × ℤ → ℂ) (v : ℤ × ℤ) (k : Fin 6) :
    Ccw (fun u => c * X u) v k ↔ Ccw X v k := by
  simp only [Ccw, ← mul_sub, mul_div_mul_left _ _ hc]

theorem chordExcess_const_mul {c : ℂ} (hc : ‖c‖ = 1) (X : ℤ × ℤ → ℂ) (v : ℤ × ℤ) :
    chordExcess (fun u => c * X u) v = chordExcess X v := by
  have e : chordAngle (fun u => c * X u) = chordAngle X :=
    funext fun F => funext fun j => chordAngle_const_mul hc X F j
  rw [chordExcess, chordExcess, e]

/-! ## The analytic bounds -/

/-- `|log ‖1 + d‖| ≤ 2 ‖d‖` for `‖d‖ ≤ 1/2`. -/
theorem abs_log_norm_one_add_le {d : ℂ} (hd : ‖d‖ ≤ 1 / 2) : |Real.log ‖1 + d‖| ≤ 2 * ‖d‖ := by
  have h0 := norm_nonneg d
  have h1 : 1 - ‖d‖ ≤ ‖1 + d‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-d)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    exact this
  have h2 : ‖1 + d‖ ≤ 1 + ‖d‖ := by
    have := norm_add_le (1 : ℂ) d
    rwa [norm_one] at this
  have hpos : 0 < ‖1 + d‖ := by linarith
  rw [abs_le]
  constructor
  · have h3 := Real.one_sub_inv_le_log_of_pos hpos
    have h4 : ‖1 + d‖⁻¹ ≤ (1 - ‖d‖)⁻¹ := inv_anti₀ (by linarith) h1
    have h5 : (1 - ‖d‖)⁻¹ ≤ 1 + 2 * ‖d‖ := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  · have := Real.log_le_sub_one_of_pos hpos
    linarith

/-- Fix 2, the analytic bounds: for a unit `c`, `G z = c g (c z)` is differentiable at every `z` with `‖z‖ ≤ M`,
`32 M ≤ ρ`, with `‖G′ z‖ ≤ (5/4)/ρ²`, when `g` is holomorphic on the disc of radius `ρ` with `‖g′ 0‖ ≤ 1/ρ²` and
`‖g′ σ − g′ 0‖ ≤ 8 ‖σ‖/ρ³` for `‖σ‖ ≤ ρ/2`. -/
theorem deriv_unit_le {g : ℂ → ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hg : DifferentiableOn ℂ g (ball 0 ρ))
    (hg0 : ‖deriv g 0‖ ≤ 1 / ρ ^ 2) (hg1 : ∀ σ : ℂ, ‖σ‖ ≤ ρ / 2 → ‖deriv g σ - deriv g 0‖ ≤ 8 * ‖σ‖ / ρ ^ 3)
    (hM : 32 * M ≤ ρ) {c : ℂ} (hc : ‖c‖ = 1) {z : ℂ} (hz : ‖z‖ ≤ M) :
    DifferentiableAt ℂ (fun z => c * g (c * z)) z ∧ ‖deriv (fun z => c * g (c * z)) z‖ ≤ 5 / 4 / ρ ^ 2 := by
  have hcz : ‖c * z‖ = ‖z‖ := by rw [norm_mul, hc, one_mul]
  have hM0 : 0 ≤ M := (norm_nonneg z).trans hz
  have hzρ : ‖c * z‖ < ρ := by rw [hcz]; linarith
  have hd : DifferentiableAt ℂ g (c * z) :=
    hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzρ))
  have hD : HasDerivAt (fun z => c * g (c * z)) (c * (deriv g (c * z) * c)) z := by
    have h1 : HasDerivAt (fun z : ℂ => c * z) c z := by simpa using (hasDerivAt_id z).const_mul c
    exact (hd.hasDerivAt.comp z h1).const_mul c
  refine ⟨hD.differentiableAt, ?_⟩
  rw [hD.deriv, norm_mul, norm_mul, hc, one_mul, mul_one]
  have h2 := hg1 (c * z) (by rw [hcz]; linarith)
  have h3 : ‖deriv g (c * z)‖ ≤ ‖deriv g 0‖ + ‖deriv g (c * z) - deriv g 0‖ := by
    have := norm_add_le (deriv g 0) (deriv g (c * z) - deriv g 0)
    rwa [add_sub_cancel] at this
  have h4 : 8 * ‖c * z‖ / ρ ^ 3 ≤ 1 / 4 / ρ ^ 2 := by
    rw [hcz, div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : 0 ≤ ρ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show 8 * ‖z‖ ≤ ρ / 4 by linarith) h5]
  calc ‖deriv g (c * z)‖ ≤ 1 / ρ ^ 2 + 1 / 4 / ρ ^ 2 := by linarith
    _ = 5 / 4 / ρ ^ 2 := by ring

/-- The chords of `z⁻¹ + G z`, where `‖G′‖ ≤ (5/4)/ρ²` on the closed disc of radius `M`: for distinct nonzero `a`,
`b` in it, `(a⁻¹ + G a) − (b⁻¹ + G b) = (a⁻¹ − b⁻¹)(1 + d)` with `‖d‖ ≤ (5/4) M²/ρ²`. -/
theorem chord_factor {G : ℂ → ℂ} {ρ M : ℝ}
    (hG : ∀ z : ℂ, ‖z‖ ≤ M → DifferentiableAt ℂ G z ∧ ‖deriv G z‖ ≤ 5 / 4 / ρ ^ 2) {a b : ℂ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (haM : ‖a‖ ≤ M) (hbM : ‖b‖ ≤ M) :
    ∃ d : ℂ, ‖d‖ ≤ 5 / 4 * M ^ 2 / ρ ^ 2 ∧ (a⁻¹ + G a) - (b⁻¹ + G b) = (a⁻¹ - b⁻¹) * (1 + d) := by
  have hX : a⁻¹ - b⁻¹ ≠ 0 := sub_ne_zero.2 fun h => hab (inv_inj.1 h)
  refine ⟨(G a - G b) / (a⁻¹ - b⁻¹), ?_, by rw [mul_add, mul_one, mul_div_cancel₀ _ hX]; ring⟩
  have hmv : ‖G a - G b‖ ≤ 5 / 4 / ρ ^ 2 * ‖a - b‖ :=
    (convex_closedBall (0 : ℂ) M).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hG z (mem_closedBall_zero_iff.1 hz)).1) (fun z hz => (hG z (mem_closedBall_zero_iff.1 hz)).2)
      (mem_closedBall_zero_iff.2 hbM) (mem_closedBall_zero_iff.2 haM)
  have hab' : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hM0 : 0 ≤ M := (norm_nonneg a).trans haM
  rw [norm_div, inv_sub_inv ha hb, norm_div, norm_mul, norm_sub_rev b a, div_div_eq_mul_div, div_le_iff₀ hab']
  calc ‖G a - G b‖ * (‖a‖ * ‖b‖) ≤ 5 / 4 / ρ ^ 2 * ‖a - b‖ * (M * M) :=
        mul_le_mul hmv (mul_le_mul haM hbM (norm_nonneg _) hM0) (by positivity) (by positivity)
    _ = 5 / 4 * M ^ 2 / ρ ^ 2 * ‖a - b‖ := by ring

/-- The derivative of `z⁻¹ + G z`: for `0 < ‖z‖ ≤ M`, `32 M ≤ ρ` and `‖G′‖ ≤ (5/4)/ρ²`,
`|log ‖−(z²)⁻¹ + G′‖ / 2 + log ‖z‖| ≤ (5/4) M²/ρ²`. -/
theorem abs_log_deriv_le {ρ M : ℝ} (hρ : 0 < ρ) (hM : 32 * M ≤ ρ) {z G' : ℂ} (hz : z ≠ 0) (hzM : ‖z‖ ≤ M)
    (hG' : ‖G'‖ ≤ 5 / 4 / ρ ^ 2) :
    |Real.log ‖-(z ^ 2)⁻¹ + G'‖ / 2 + Real.log ‖z‖| ≤ 5 / 4 * M ^ 2 / ρ ^ 2 := by
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hM0 : 0 ≤ M := (norm_nonneg z).trans hzM
  set d : ℂ := -(z ^ 2 * G') with hd
  have e : -(z ^ 2)⁻¹ + G' = -(z ^ 2)⁻¹ * (1 + d) := by
    rw [hd]
    field_simp
    ring
  have hdn : ‖d‖ ≤ 5 / 4 * M ^ 2 / ρ ^ 2 := by
    rw [hd, norm_neg, norm_mul, norm_pow]
    calc ‖z‖ ^ 2 * ‖G'‖ ≤ M ^ 2 * (5 / 4 / ρ ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzM 2) hG' (norm_nonneg _) (by positivity)
      _ = 5 / 4 * M ^ 2 / ρ ^ 2 := by ring
  have hd2 : ‖d‖ ≤ 1 / 2 := by
    refine hdn.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hlog := abs_log_norm_one_add_le hd2
  have hn1 : ‖1 + d‖ ≠ 0 := by
    have := norm_sub_norm_le (1 : ℂ) (-d)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have key : Real.log ‖-(z ^ 2)⁻¹ + G'‖ / 2 + Real.log ‖z‖ = Real.log ‖1 + d‖ / 2 := by
    rw [e, norm_mul, norm_neg, norm_inv, norm_pow,
      Real.log_mul (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hz))) hn1, Real.log_inv, Real.log_pow]
    push_cast
    ring
  rw [key, abs_div, abs_two]
  linarith

/-- A ratio `r` with `‖r‖ ≤ 2 Im r`, `Im r > 0`, keeps a positive imaginary part under factors `1 + d₂`, `(1 + d₁)⁻¹`
with `‖d₁‖, ‖d₂‖ ≤ 1/8`. -/
theorem im_mul_pos {r d₁ d₂ : ℂ} (hr : 0 < r.im) (h2 : ‖r‖ ≤ 2 * r.im) (hd₁ : ‖d₁‖ ≤ 1 / 8)
    (hd₂ : ‖d₂‖ ≤ 1 / 8) : 0 < (r * ((1 + d₂) / (1 + d₁))).im := by
  have hn1 : 7 / 8 ≤ ‖1 + d₁‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-d₁)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have h1 : 1 + d₁ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hw : ‖(1 + d₂) / (1 + d₁) - 1‖ ≤ 2 / 7 := by
    rw [div_sub_one h1, norm_div, div_le_iff₀ (by linarith)]
    have h3 : ‖1 + d₂ - (1 + d₁)‖ ≤ 1 / 4 := by
      rw [add_sub_add_left_eq_sub]
      calc ‖d₂ - d₁‖ ≤ ‖d₂‖ + ‖d₁‖ := norm_sub_le _ _
        _ ≤ 1 / 4 := by linarith
    nlinarith
  have e : r * ((1 + d₂) / (1 + d₁)) = r + r * ((1 + d₂) / (1 + d₁) - 1) := by ring
  rw [e, Complex.add_im]
  have h4 := Complex.abs_im_le_norm (r * ((1 + d₂) / (1 + d₁) - 1))
  rw [norm_mul] at h4
  have h5 : ‖r‖ * ‖(1 + d₂) / (1 + d₁) - 1‖ ≤ ‖r‖ * (2 / 7) := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  have h6 := neg_abs_le (r * ((1 + d₂) / (1 + d₁) - 1)).im
  linarith

/-! ## (H1) on a lattice face -/

/-- Sides whose logarithms are within `2e` of the model's, `e ≤ 1/256`, on a lattice face avoiding `0`: the triangle
angles are within `32e` of the model's (`triAngle_bounds_of_sides` at `τ = 1/2`, from `modelAngle_bounds`). -/
theorem triAngle_near_model {F : LatFace} (hF : IsLatFace F) (h0 : ∀ i, corner F i ≠ 0) {s' : Fin 3 → ℝ}
    (hs' : ∀ i, 0 < s' i) {e : ℝ} (he : e ≤ 1 / 256)
    (hD : ∀ i, |Real.log (s' i) - Real.log ‖(latZ (corner F (i + 1)))⁻¹ - (latZ (corner F (i + 2)))⁻¹‖| ≤ 2 * e)
    (j : Fin 3) :
    |triAngle (s' j) (s' (j + 1)) (s' (j + 2)) - chordAngle (fun u => (latZ u)⁻¹) F j| ≤ 32 * e := by
  set m : Fin 3 → ℝ := fun i => ‖(latZ (corner F (i + 1)))⁻¹ - (latZ (corner F (i + 2)))⁻¹‖ with hm
  have hmpos : ∀ i, 0 < m i := by
    intro i
    have e1 := norm_inv_sub_inv_corner hF (i := i + 1) (h0 _) (h0 _)
    rw [fin3_add_one_add_one] at e1
    simp only [hm]
    rw [e1]
    exact inv_pos.2 (mul_pos (norm_latZ_pos (h0 _)) (norm_latZ_pos (h0 _)))
  have hmodel : ∀ j, chordAngle (fun u => (latZ u)⁻¹) F j = triAngle (m j) (m (j + 1)) (m (j + 2)) := by
    intro j
    simp only [hm, chordAngle, fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one,
      fin3_add_two_add_two]
  have hf : ∀ j, 1 / 2 ≤ Real.sin (triAngle (m j) (m (j + 1)) (m (j + 2))) := by
    intro j
    rw [← hmodel]
    exact (modelAngle_bounds hF (h0 j) (h0 (j + 1)) (h0 (j + 2))).2.2.1
  obtain ⟨h1, -⟩ := triAngle_bounds_of_sides hmpos hs' (by norm_num : (0 : ℝ) < 1 / 2) hf hD (by nlinarith) j
  rw [hmodel]
  calc _ ≤ 4 / (1 / 2) * (2 * (2 * e)) := h1
    _ = 32 * e := by ring

/-- (H1) for a row: on a lattice face avoiding `0`, a row `Q` within `e ≤ 1/256` of `−log ‖z‖` at the corners has
angles within `32e` of the model's. -/
theorem rowAngle_near_model {F : LatFace} (hF : IsLatFace F) (h0 : ∀ i, corner F i ≠ 0) {Q : ℤ × ℤ → ℝ} {e : ℝ}
    (he : e ≤ 1 / 256) (hQ : ∀ i, |Q (corner F i) + Real.log ‖latZ (corner F i)‖| ≤ e) (j : Fin 3) :
    |rowAngle Q F j - chordAngle (fun u => (latZ u)⁻¹) F j| ≤ 32 * e := by
  have key := triAngle_near_model hF h0 (s' := fun i => Real.exp (Q (corner F (i + 1)) + Q (corner F (i + 2))))
    (fun i => Real.exp_pos _) he (fun i => ?_) j
  · simpa only [rowAngle, fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one,
      fin3_add_two_add_two] using key
  · have e1 := norm_inv_sub_inv_corner hF (i := i + 1) (h0 _) (h0 _)
    rw [fin3_add_one_add_one] at e1
    rw [Real.log_exp, e1, Real.log_inv, Real.log_mul (norm_latZ_pos (h0 _)).ne' (norm_latZ_pos (h0 _)).ne']
    have a1 := hQ (i + 1)
    have a2 := hQ (i + 2)
    rw [abs_le] at a1 a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- The model ratio at a corner of a lattice face avoiding `0`: positive imaginary part, at least half its norm. -/
theorem model_corner_ratio {F : LatFace} (hF : IsLatFace F) (h0 : ∀ i, corner F i ≠ 0) (j : Fin 3) :
    0 < (cornerRatio (fun u => (latZ u)⁻¹) F j).im ∧
      ‖cornerRatio (fun u => (latZ u)⁻¹) F j‖ ≤ 2 * (cornerRatio (fun u => (latZ u)⁻¹) F j).im := by
  obtain ⟨k, hk1, hk2⟩ := corner_face_eq hF j
  have hpos : 0 < (cornerRatio (fun u => (latZ u)⁻¹) F j).im := by
    have h := ccw_inv (h0 j) (by rw [← hk1]; exact h0 _) (by rw [← hk2]; exact h0 _)
    simp only [Ccw] at h
    simp only [cornerRatio]
    rw [hk1, hk2]
    exact h
  refine ⟨hpos, ?_⟩
  have hs := (modelAngle_bounds hF (h0 j) (h0 (j + 1)) (h0 (j + 2))).2.2.1
  rw [chordAngle_eq_arg hpos, Complex.sin_arg] at hs
  have hn : 0 < ‖cornerRatio (fun u => (latZ u)⁻¹) F j‖ := lt_of_lt_of_le hpos (Complex.im_le_norm _)
  rw [le_div_iff₀ hn] at hs
  linarith

/-- (H1) for chords: on a lattice face avoiding `0`, a map `P` whose chords are the model's times `1 + d`,
`‖d‖ ≤ e ≤ 1/256`, has chord angles within `32e` of the model's and positively oriented triangles. -/
theorem chordAngle_near_model {F : LatFace} (hF : IsLatFace F) (h0 : ∀ i, corner F i ≠ 0) {P : ℤ × ℤ → ℂ} {e : ℝ}
    (he : e ≤ 1 / 256)
    (hP : ∀ i, ∃ d : ℂ, ‖d‖ ≤ e ∧ P (corner F i) - P (corner F (i + 1)) =
      ((latZ (corner F i))⁻¹ - (latZ (corner F (i + 1)))⁻¹) * (1 + d)) (j : Fin 3) :
    |chordAngle P F j - chordAngle (fun u => (latZ u)⁻¹) F j| ≤ 32 * e ∧ 0 < (cornerRatio P F j).im := by
  have hd2 : ∀ d : ℂ, ‖d‖ ≤ e → ‖d‖ ≤ 1 / 2 := fun d hd => by linarith
  constructor
  · have hside : ∀ i, ∃ d : ℂ, ‖d‖ ≤ e ∧ P (corner F (i + 1)) - P (corner F (i + 2)) =
        ((latZ (corner F (i + 1)))⁻¹ - (latZ (corner F (i + 2)))⁻¹) * (1 + d) := by
      intro i
      obtain ⟨d, hd, hd'⟩ := hP (i + 1)
      rw [fin3_add_one_add_one] at hd'
      exact ⟨d, hd, hd'⟩
    have hm : ∀ i, 0 < ‖(latZ (corner F (i + 1)))⁻¹ - (latZ (corner F (i + 2)))⁻¹‖ := by
      intro i
      have e1 := norm_inv_sub_inv_corner hF (i := i + 1) (h0 _) (h0 _)
      rw [fin3_add_one_add_one] at e1
      rw [e1]
      exact inv_pos.2 (mul_pos (norm_latZ_pos (h0 _)) (norm_latZ_pos (h0 _)))
    have hn1 : ∀ d : ℂ, ‖d‖ ≤ e → 0 < ‖1 + d‖ := by
      intro d hd
      have := norm_sub_norm_le (1 : ℂ) (-d)
      rw [norm_one, norm_neg, sub_neg_eq_add] at this
      linarith [hd2 d hd]
    have hpos : ∀ i, 0 < ‖P (corner F (i + 1)) - P (corner F (i + 2))‖ := by
      intro i
      obtain ⟨d, hd, hd'⟩ := hside i
      rw [hd', norm_mul]
      exact mul_pos (hm i) (hn1 d hd)
    have key := triAngle_near_model hF h0 (s' := fun i => ‖P (corner F (i + 1)) - P (corner F (i + 2))‖) hpos he
      (fun i => ?_) j
    · simpa only [chordAngle, fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one,
        fin3_add_two_add_two] using key
    · obtain ⟨d, hd, hd'⟩ := hside i
      simp only
      rw [hd', norm_mul, Real.log_mul (hm i).ne' (hn1 d hd).ne', add_sub_cancel_left]
      exact (abs_log_norm_one_add_le (hd2 d hd)).trans (by linarith)
  · obtain ⟨d₀, hd₀, e₀⟩ := hP j
    obtain ⟨d₂, hd₂, e₂⟩ := hP (j + 2)
    rw [fin3_add_two_add_one] at e₂
    obtain ⟨hr, hr2⟩ := model_corner_ratio hF h0 j
    have e : cornerRatio P F j = cornerRatio (fun u => (latZ u)⁻¹) F j * ((1 + d₂) / (1 + d₀)) := by
      simp only [cornerRatio]
      rw [e₂, ← neg_sub (P (corner F j)) (P (corner F (j + 1))), e₀,
        ← neg_sub ((latZ (corner F j))⁻¹) ((latZ (corner F (j + 1)))⁻¹), ← neg_mul, mul_div_mul_comm]
    rw [e]
    exact im_mul_pos hr hr2 (by linarith) (by linarith)

/-- Three chord sides with positive corner ratios at corners `0` and `1` and an angle of positive sine at corner `0`
form a triangle: the chord angles sum to `π` (`FlatStars.face_sum_at`'s argument). -/
theorem chord_sum_of_ratio {ι : Type*} {P : ι → ℂ} {f : ι × ι × ι} (h0 : 0 < (cornerRatio P f 0).im)
    (h1 : 0 < (cornerRatio P f 1).im) (hs : 0 < Real.sin (chordAngle P f 0)) : ∑ j, chordAngle P f j = π := by
  have e0 : cornerRatio P f 0 = (P f.2.2 - P f.1) / (P f.2.1 - P f.1) := rfl
  have e1 : cornerRatio P f 1 = (P f.1 - P f.2.1) / (P f.2.2 - P f.2.1) := rfl
  rw [e0] at h0
  rw [e1] at h1
  obtain ⟨ha0, hb0⟩ := Seam.ne_zero_of_im_div_pos h0
  obtain ⟨ha1, -⟩ := Seam.ne_zero_of_im_div_pos h1
  have ec : chordAngle P f 0 = triAngle ‖P f.2.1 - P f.2.2‖ ‖P f.2.2 - P f.1‖ ‖P f.1 - P f.2.1‖ := rfl
  have hT : TriStrict ‖P f.2.1 - P f.2.2‖ ‖P f.2.2 - P f.1‖ ‖P f.1 - P f.2.1‖ :=
    triStrict_of_sin_pos (norm_pos_iff.2 (sub_ne_zero.2 (sub_ne_zero.1 ha1).symm)) (norm_pos_iff.2 hb0)
      (norm_pos_iff.2 (sub_ne_zero.2 (sub_ne_zero.1 ha0).symm)) (by rw [← ec]; exact hs)
  rw [Fin.sum_univ_three]
  exact chordAngle_sum P f hT

/-- The face `(φ u, φ (u + ustep n), φ (u + ustep (n + 1)))` is the sector face `sector u n` under `φ`, rotated by
`−(sector u n).2`. -/
theorem corner_sector_rot {κ : Type*} (φ : ℤ × ℤ → κ) (u : ℤ × ℤ) (n : Fin 6) (i : Fin 3) :
    corner (φ u, φ (u + ustep n), φ (u + ustep (n + 1))) (i + -(sector u n).2) = φ (corner (sector u n).1 i) := by
  obtain ⟨e0, e1, e2⟩ := corner_sector u n
  have key : ∀ a i : Fin 3, i = a ∨ i = a + 1 ∨ i = a + 2 := by decide
  rcases key (sector u n).2 i with rfl | rfl | rfl
  · rw [add_neg_cancel, e0]
    rfl
  · rw [show (sector u n).2 + 1 + -(sector u n).2 = 1 by abel, e1]
    rfl
  · rw [show (sector u n).2 + 2 + -(sector u n).2 = 2 by abel, e2]
    rfl

/-- The sector faces at a lattice point other than `0` and the pins avoid `0`. -/
theorem sector_corner_ne_zero {u : ℤ × ℤ} (hu0 : u ≠ 0) (hup : ∀ j, u ≠ ustep j) (k : Fin 6) (i : Fin 3) :
    corner (sector u k).1 i ≠ 0 := by
  obtain ⟨e0, e1, e2⟩ := corner_sector u k
  have h3 : ∀ t : Fin 6, ustep (t + 3) = -ustep t := by decide
  have key : ∀ t : Fin 6, u + ustep t ≠ 0 := fun t e =>
    hup (t + 3) (by rw [h3 t]; exact eq_neg_of_add_eq_zero_left e)
  have hi : ∀ a i : Fin 3, i = a ∨ i = a + 1 ∨ i = a + 2 := by decide
  rcases hi (sector u k).2 i with rfl | rfl | rfl
  · rw [e0]
    exact hu0
  · rw [e1]
    exact key k
  · rw [e2]
    exact key (k + 1)

/-! ## Fix 2: the hub chart normalized by `ω^k₁` -/

open scoped Topology

/-- Fix 2: `hub_latChart`'s chart about the hub, normalized by the unit factor `ω^k₁`: on the punctured disc of radius
`ρ`, `ω^k₁ f = z⁻¹ + ω^k₁ g(ω^k₁ z)` with `g` holomorphic on the disc, `‖g′(0)‖ ≤ 1/ρ²`, and
`‖g′(σ) − g′(0)‖ ≤ 8 ‖σ‖/ρ³` for `‖σ‖ ≤ ρ/2`. -/
theorem hub_chart {hP : N.IsPrimeSixNet} {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ}
    (hU : IsUniformizer hP h₀ Z f) (h6 : N.deg h₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R → N.deg v = 6) {k₀ : ℕ}
    (hemb : InjOn (latChart hP.1 (devLabel N h₀ k₀)) (ball 0 R)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ + 1 + √3 / 3 ≤ R) :
    ∃ (k₁ : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball 0 ρ) ∧ ‖deriv g 0‖ ≤ 1 / ρ ^ 2 ∧
      (∀ σ : ℂ, ‖σ‖ ≤ ρ / 2 → ‖deriv g σ - deriv g 0‖ ≤ 8 * ‖σ‖ / ρ ^ 3) ∧
      ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 →
        ω ^ k₁ * f (latChart hP.1 (devLabel N h₀ k₀) z) = z⁻¹ + ω ^ k₁ * g (ω ^ k₁ * z) := by
  obtain ⟨hφ, hop, hinj, h0, hdom, -⟩ := latChart_disc (isTriSurface_of_isPrimeSixNet hP) h6 hcone hemb
  have hR1 : 1 < R := by
    have : (0 : ℝ) < √3 := by positivity
    linarith
  obtain ⟨k₁, g, hg, hinj', hval⟩ := hub_latChart hU hφ hop hinj (zero_mem_latInt_discFaces hR1) h0 hρ0
    (by rw [latZ_zero]; exact hdom ρ hρ)
  have hω : ω ^ k₁ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_ω_pow]
    exact one_ne_zero
  refine ⟨k₁, g, hg, ?_, fun σ hσ => Germ.hub_deriv_sub_le hρ0 hg hinj' hσ, fun z hz hz0 => ?_⟩
  · have h1 := Germ.hub_coeff_le hρ0 hg hinj' (n := 1) le_rfl
    calc ‖deriv g 0‖ = ‖iteratedDeriv 1 g 0 / ((Nat.factorial 1 : ℕ) : ℂ)‖ := by
          rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
      _ ≤ 1 / (ρ ^ (1 + 1) * Real.sqrt ((1 : ℕ) : ℝ)) := h1
      _ = 1 / ρ ^ 2 := by norm_num
  · have hσ : ω ^ k₁ * z ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_mul, norm_ω_pow, one_mul]
      exact mem_ball_zero_iff.1 hz
    have e := hval (ω ^ k₁ * z) hσ (mul_ne_zero hω hz0)
    rw [latZ_zero, zero_add, mul_div_cancel_left₀ z hω] at e
    rw [← e, mul_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ hω, one_mul]

/-! ## The chart about the hub -/

theorem faceVertex_mem_verts (g : Fin N.V × Fin N.V × Fin N.V) (a : Fin 3) : N.faceVertex g a ∈ Net.verts g := by
  fin_cases a <;> simp [Net.faceVertex, Net.verts]

/-- Two distinct corners of a face are neighbours. -/
theorem adjB_of_face {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {a b : Fin 3}
    (hab : N.faceVertex g a ≠ N.faceVertex g b) : N.adjB (N.faceVertex g a) (N.faceVertex g b) = true :=
  ((graph_adj_iff_adjB N _ _).1
    (adj_of_mem_verts hg (faceVertex_mem_verts g a) (faceVertex_mem_verts g b) hab)).2

/-- A vertex within flat distance `r` of the hub is the label of a lattice point at its distance. -/
theorem exists_label (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} (h6 : N.deg h₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R → N.deg v = 6) {k₀ : ℕ}
    (hemb : InjOn (latChart hP.1 (devLabel N h₀ k₀)) (ball 0 R)) {r : ℝ} (hr : r + 1 + √3 / 3 ≤ R) {x : Fin N.V}
    (hx : edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 x) < ENNReal.ofReal r) :
    ∃ u ∈ latVerts (discFaces R), devLabel N h₀ k₀ u = x ∧ ‖latZ u‖ < r ∧
      edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 x) = ENNReal.ofReal ‖latZ u‖ := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨hφ, -⟩ := latChart_disc h h6 hcone hemb
  obtain ⟨w, hw, hwx⟩ := exists_latChart_eq_of_edist_lt (k₀ := k₀) h h6 hcone (by linarith) hx
  have hreg : w ∈ latReg (discFaces R) :=
    latDom_subset_latReg _ (ball_subset_latDom hr (mem_ball_zero_iff.2 hw))
  obtain ⟨u, hu, hux, huw⟩ := VertexCount.exists_corner_of_latChart_eq_vtxPt hP.1 hφ hreg hwx
  refine ⟨u, hu, hux, by rw [huw]; exact hw, ?_⟩
  rw [← hwx, ← huw]
  exact edist_vtxPt_latChart h h6 hcone hemb (by rw [huw]; linarith)

/-- The hub and the pins in the chart: on the lattice vertices the label is `h₀` exactly at `0`, and a neighbour of
`h₀` exactly at the six unit steps. -/
theorem label_hub_pin (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} (h6 : N.deg h₀ = 6) {R : ℝ} (hR : 1 < R)
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R → N.deg v = 6) {k₀ : ℕ}
    (hemb : InjOn (latChart hP.1 (devLabel N h₀ k₀)) (ball 0 R)) {u : ℤ × ℤ} (hu : u ∈ latVerts (discFaces R)) :
    (devLabel N h₀ k₀ u = h₀ ↔ u = 0) ∧ (N.adjB h₀ (devLabel N h₀ k₀ u) = true ↔ ∃ j, u = ustep j) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨-, -, hinj, h0, -⟩ := latChart_disc h h6 hcone hemb
  have h0i := zero_mem_latInt_discFaces hR
  have h0v : (0 : ℤ × ℤ) ∈ latVerts (discFaces R) := ⟨_, h0i 0, _, (corner_sector 0 0).1⟩
  have hsv : ∀ j, ustep j ∈ latVerts (discFaces R) := fun j =>
    ⟨_, h0i j, _, by rw [(corner_sector 0 j).2.1, zero_add]⟩
  refine ⟨⟨fun e => hinj hu h0v (e.trans h0.symm), fun e => by rw [e, h0]⟩, fun hadj => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := exists_linkArcs_of_adjB hP.1 hadj
    obtain ⟨j, hj⟩ := DiscBound.exists_ustep_of_mem (k₀ := k₀) h h6 hy
    exact ⟨j, hinj hu (hsv j) hj.symm⟩
  · rintro ⟨j, rfl⟩
    rw [DiscBound.devLabel_ustep]
    obtain ⟨F, hF, a, b, ha, hb⟩ := ConeNet.exists_faceVertex_lv hP.1 (h.2.1 h₀) (k₀ + j)
    have hne : N.faceVertex F a ≠ N.faceVertex F b := by
      rw [ha, hb]
      exact (lv_ne hP.1 (h.2.1 h₀) (k₀ + j)).1
    have := adjB_of_face hF hne
    rwa [ha, hb] at this

/-- The hub trial against the model `−log ‖z‖`: at a lattice point `u ≠ 0` with `‖latZ u‖ ≤ M`, `32 M ≤ ρ`,
`|hubTrial (φ u) + log ‖latZ u‖| ≤ (5/4) M²/ρ²` (`0` at the pins; elsewhere `qOut`, read through the chart). -/
theorem trial_dev (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {f : N.FlatPt → ℂ} (h6 : N.deg h₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R → N.deg v = 6) {k₀ : ℕ}
    (hemb : InjOn (latChart hP.1 (devLabel N h₀ k₀)) (ball 0 R)) {ρ M : ℝ} (hρ : 0 < ρ) (hM : 32 * M ≤ ρ)
    (hMR : M + 1 < R) {c : ℂ} (hc : ‖c‖ = 1) {G : ℂ → ℂ}
    (hval : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → c * f (latChart hP.1 (devLabel N h₀ k₀) z) = z⁻¹ + G z)
    (hG : ∀ z : ℂ, ‖z‖ ≤ M → DifferentiableAt ℂ G z ∧ ‖deriv G z‖ ≤ 5 / 4 / ρ ^ 2) {u : ℤ × ℤ} (hu0 : u ≠ 0)
    (huM : ‖latZ u‖ ≤ M) :
    |hubTrial N hP.1 f h₀ (devLabel N h₀ k₀ u) + Real.log ‖latZ u‖| ≤ 5 / 4 * M ^ 2 / ρ ^ 2 := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨hφ, hop, -⟩ := latChart_disc h h6 hcone hemb
  have hn := norm_latZ_pos hu0
  have huI : u ∈ latInt (discFaces R) := DiscBound.mem_latInt_discFaces (by linarith)
  have huV : u ∈ latVerts (discFaces R) := ⟨_, huI 0, _, (corner_sector u 0).1⟩
  obtain ⟨hhub, hpin⟩ := label_hub_pin hP h6 (by linarith) hcone hemb huV
  by_cases hp : ∃ j, u = ustep j
  · obtain ⟨j, rfl⟩ := hp
    rw [hubTrial_eq, if_pos (Or.inr (hpin.2 ⟨j, rfl⟩)), latZ_ustep, norm_ω_pow, Real.log_one, add_zero,
      abs_zero]
    positivity
  · rw [hubTrial_eq, if_neg (by rintro (e | e); exacts [hu0 (hhub.1 e), hp (hpin.1 e)]), DiscBound.qOut,
      ← norm_deriv_latChart h hφ huI (hop u huI) f]
    have hz0 : latZ u ≠ 0 := norm_pos_iff.1 hn
    have hzρ : ‖latZ u‖ < ρ := by linarith
    obtain ⟨hGd, hGn⟩ := hG _ huM
    have hc0 : c ≠ 0 := by
      rw [← norm_ne_zero_iff, hc]
      exact one_ne_zero
    have hD : HasDerivAt (fun z => c⁻¹ * (z⁻¹ + G z)) (c⁻¹ * (-(latZ u ^ 2)⁻¹ + deriv G (latZ u))) (latZ u) :=
      ((hasDerivAt_inv hz0).add hGd.hasDerivAt).const_mul c⁻¹
    have hev : (f ∘ latChart hP.1 (devLabel N h₀ k₀)) =ᶠ[𝓝 (latZ u)] fun z => c⁻¹ * (z⁻¹ + G z) := by
      filter_upwards [(isOpen_ball.inter isOpen_compl_singleton).mem_nhds
        (show latZ u ∈ ball (0 : ℂ) ρ ∩ {0}ᶜ from ⟨mem_ball_zero_iff.2 hzρ, hz0⟩)] with z hz
      rw [Function.comp_apply, ← hval z hz.1 hz.2, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    rw [hev.deriv_eq, hD.deriv, norm_mul, norm_inv, hc, inv_one, one_mul]
    exact abs_log_deriv_le hρ hM hz0 huM hGn

/-- A face of the net with a corner within flat distance `D` of the hub is the image of a sector face at a lattice
point `u` with `‖latZ u‖ ≤ D`; its corners have norm at most `D + 1`. -/
theorem exists_face_chart (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} (h6 : N.deg h₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R → N.deg v = 6) {k₀ : ℕ}
    (hemb : InjOn (latChart hP.1 (devLabel N h₀ k₀)) (ball 0 R)) {D : ℝ} (hD : 0 ≤ D) (hDR : D + 2 + √3 / 3 ≤ R)
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {a : Fin 3}
    (ha : edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal D) :
    ∃ (u : ℤ × ℤ) (k : Fin 6) (r : Fin 3), u ∈ latInt (discFaces R) ∧ ‖latZ u‖ ≤ D ∧
      (∀ i, N.faceVertex g (i + r) = devLabel N h₀ k₀ (corner (sector u k).1 i)) ∧
      ∀ i, ‖latZ (corner (sector u k).1 i)‖ ≤ D + 1 := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have h3 : (0 : ℝ) < √3 := by positivity
  obtain ⟨hφ, -⟩ := latChart_disc h h6 hcone hemb
  have hlt : edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) < ENNReal.ofReal (D + 1) :=
    lt_of_le_of_lt ha ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  obtain ⟨u, -, hux, -, hd⟩ := exists_label hP h6 hcone hemb (by linarith) hlt
  have huD : ‖latZ u‖ ≤ D := by
    rw [hd] at ha
    exact (ENNReal.ofReal_le_ofReal_iff hD).1 ha
  have huI : u ∈ latInt (discFaces R) := DiscBound.mem_latInt_discFaces (by linarith)
  have h6u : N.deg (devLabel N h₀ k₀ u) = 6 :=
    hcone _ (by rw [hux]; exact lt_of_le_of_lt ha ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)))
  obtain ⟨k, r, hkr⟩ := TubeNet.exists_sector_of_face h hφ huI h6u hg hux.symm
  exact ⟨u, k, r, huI, huD, hkr, fun i => (norm_corner_sector_le u k i).trans (by linarith)⟩

/-- (H1) on a lattice face in the hub chart: on a lattice face `F` avoiding `0` with corners of norm at most `M`,
`32 M ≤ ρ` and `e = (5/4) M²/ρ² ≤ 1/256`, the trial's angles and the chord angles of `c f` are within `32 e` of the
model's, and the chord triangles of `c f` are positively oriented. -/
theorem lat_face_bounds (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {f : N.FlatPt → ℂ} (h6 : N.deg h₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R → N.deg v = 6) {k₀ : ℕ}
    (hemb : InjOn (latChart hP.1 (devLabel N h₀ k₀)) (ball 0 R)) {ρ M : ℝ} (hρ : 0 < ρ) (hM : 32 * M ≤ ρ)
    (hMR : M + 1 < R) (he : 5 / 4 * M ^ 2 / ρ ^ 2 ≤ 1 / 256) {c : ℂ} (hc : ‖c‖ = 1) {G : ℂ → ℂ}
    (hval : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → c * f (latChart hP.1 (devLabel N h₀ k₀) z) = z⁻¹ + G z)
    (hG : ∀ z : ℂ, ‖z‖ ≤ M → DifferentiableAt ℂ G z ∧ ‖deriv G z‖ ≤ 5 / 4 / ρ ^ 2) {F : LatFace}
    (hF : IsLatFace F) (h0 : ∀ i, corner F i ≠ 0) (hFM : ∀ i, ‖latZ (corner F i)‖ ≤ M) (j : Fin 3) :
    |rowAngle (hubTrial N hP.1 f h₀ ∘ devLabel N h₀ k₀) F j - chordAngle (fun u => (latZ u)⁻¹) F j| ≤
        32 * (5 / 4 * M ^ 2 / ρ ^ 2) ∧
      |chordAngle (fun u => c * f (latChart hP.1 (devLabel N h₀ k₀) (latZ u))) F j -
        chordAngle (fun u => (latZ u)⁻¹) F j| ≤ 32 * (5 / 4 * M ^ 2 / ρ ^ 2) ∧
      0 < (cornerRatio (fun u => c * f (latChart hP.1 (devLabel N h₀ k₀) (latZ u))) F j).im := by
  have hM0 : 0 < M := (norm_latZ_pos (h0 0)).trans_le (hFM 0)
  refine ⟨rowAngle_near_model hF h0 he (fun i => ?_) j, chordAngle_near_model hF h0 he (fun i => ?_) j⟩
  · exact trial_dev hP h6 hcone hemb hρ hM hMR hc hval hG (h0 i) (hFM i)
  · obtain ⟨k, hk1, -⟩ := corner_face_eq hF i
    have hz : ∀ i, latZ (corner F i) ∈ ball (0 : ℂ) ρ := fun i => mem_ball_zero_iff.2 (by linarith [hFM i])
    have hz0 : ∀ i, latZ (corner F i) ≠ 0 := fun i => norm_pos_iff.1 (norm_latZ_pos (h0 i))
    have hne : latZ (corner F i) ≠ latZ (corner F (i + 1)) := by
      intro e
      apply ustep_ne_zero k
      have e2 := latZ_injective e
      rw [hk1] at e2
      simpa using e2
    obtain ⟨d, hd, hd'⟩ := chord_factor hG (hz0 i) (hz0 (i + 1)) hne (hFM i) (hFM (i + 1))
    refine ⟨d, hd, ?_⟩
    show c * f (latChart hP.1 (devLabel N h₀ k₀) (latZ (corner F i))) -
      c * f (latChart hP.1 (devLabel N h₀ k₀) (latZ (corner F (i + 1)))) = _
    rw [hval _ (hz i) (hz0 i), hval _ (hz (i + 1)) (hz0 (i + 1))]
    exact hd'

/-- The net's angles on a face mapped from a lattice face: at `j + r`, the trial's angle, `f`'s chord angle and
corner ratio are the lattice face's at `j`, the chord angle and the ratio taken for `c f` in the chart. -/
theorem face_transfer (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {f : N.FlatPt → ℂ} {k₀ : ℕ} {c : ℂ} (hc : ‖c‖ = 1)
    {g : Fin N.V × Fin N.V × Fin N.V} {F : LatFace} {r : Fin 3}
    (hgF : ∀ i, N.faceVertex g (i + r) = devLabel N h₀ k₀ (corner F i)) (j : Fin 3) :
    N.angle (hubTrial N hP.1 f h₀) g (j + r) = rowAngle (hubTrial N hP.1 f h₀ ∘ devLabel N h₀ k₀) F j ∧
      chordAngle (fun v => f (N.vtxPt hP.1 v)) g (j + r) =
        chordAngle (fun u => c * f (latChart hP.1 (devLabel N h₀ k₀) (latZ u))) F j ∧
      cornerRatio (fun v => f (N.vtxPt hP.1 v)) g (j + r) =
        cornerRatio (fun u => c * f (latChart hP.1 (devLabel N h₀ k₀) (latZ u))) F j := by
  have hc0 : c ≠ 0 := by
    rw [← norm_ne_zero_iff, hc]
    exact one_ne_zero
  have hg' : ∀ i, corner g (i + r) = devLabel N h₀ k₀ (corner F i) := hgF
  have e : (fun v => f (N.vtxPt hP.1 v)) ∘ devLabel N h₀ k₀ =
      fun u => f (latChart hP.1 (devLabel N h₀ k₀) (latZ u)) := by
    funext u
    simp only [Function.comp_apply, latChart_latZ_vtxPt]
  refine ⟨TubeNet.angle_rot hgF _ j, ?_, ?_⟩
  · rw [TubeNet.chordAngle_rot hg', e]
    exact (chordAngle_const_mul hc _ F j).symm
  · rw [OuterFan.cornerRatio_rot hg', e]
    exact (cornerRatio_const_mul hc0 _ F j).symm

/-! ## The estimates on the net

The common hypotheses: the hub `h₀` of degree `6`, every vertex within flat distance `R ≥ 202 + √3/3` of it of degree
`6`, the chart `devLabel N h₀ k₀` embedding the disc of radius `R`, and `c f = z⁻¹ + G z` on the punctured disc of
radius `ρ ≥ 6400`, `‖c‖ = 1`, with `‖G′‖ ≤ (5/4)/ρ²` on the closed disc of radius `200` (`hub_chart`,
`deriv_unit_le`). -/

theorem e200_le {ρ : ℝ} (hρ : 6400 ≤ ρ) : 5 / 4 * 200 ^ 2 / ρ ^ 2 ≤ 1 / 320 := by
  have h2 : (6400 : ℝ) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by norm_num) hρ 2
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem add_ustep_ne_zero {u : ℤ × ℤ} (hup : ∀ j, u ≠ ustep j) (t : Fin 6) : u + ustep t ≠ 0 := by
  have h3 : ∀ t : Fin 6, ustep (t + 3) = -ustep t := by decide
  intro e
  exact hup (t + 3) (by rw [h3 t]; exact eq_neg_of_add_eq_zero_left e)

/-- On a face at the hub every corner is `h₀` or a pin, where the trial vanishes: the face is equilateral. -/
theorem hub_equilateral (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) {h₀ : Fin N.V}
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) (hh : ∃ a, N.faceVertex g a = h₀) (j : Fin 3) :
    N.angle (hubTrial N hN f h₀) g j = π / 3 := by
  obtain ⟨a, ha⟩ := hh
  have h0 : ∀ i, hubTrial N hN f h₀ (N.faceVertex g i) = 0 := by
    intro i
    rw [hubTrial_eq]
    refine if_pos ?_
    by_cases e : N.faceVertex g i = h₀
    · exact Or.inl e
    · have hadj := adjB_of_face hg (a := a) (b := i) (by rw [ha]; exact Ne.symm e)
      rw [ha] at hadj
      exact Or.inr hadj
  simp only [Net.angle, h0, add_zero, Real.exp_zero]
  exact triAngle_one

/-- A vertex within flat distance `199` of the hub, neither `h₀` nor a pin, is the label of a lattice point `u ≠ 0`,
not a unit step, with `‖latZ u‖ ≤ 199`; it has degree `6`. -/
theorem exists_free_label (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} (h6 : N.deg h₀ = 6) {R : ℝ}
    (hR : 202 + √3 / 3 ≤ R)
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R → N.deg v = 6) {k₀ : ℕ}
    (hemb : InjOn (latChart hP.1 (devLabel N h₀ k₀)) (ball 0 R)) {x : Fin N.V}
    (hx : edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal 199) (hx0 : x ≠ h₀)
    (hxp : N.adjB h₀ x = false) :
    ∃ u, devLabel N h₀ k₀ u = x ∧ u ≠ 0 ∧ (∀ j, u ≠ ustep j) ∧ ‖latZ u‖ ≤ 199 ∧ u ∈ latInt (discFaces R) ∧
      N.deg x = 6 := by
  have hsq : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have hlt : edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 x) < ENNReal.ofReal 200 :=
    lt_of_le_of_lt hx ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))
  obtain ⟨u, huV, hux, -, hd⟩ := exists_label hP h6 hcone hemb (by linarith) hlt
  have huD : ‖latZ u‖ ≤ 199 := by
    rw [hd] at hx
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hx
  obtain ⟨hhub, hpin⟩ := label_hub_pin hP h6 (by linarith) hcone hemb huV
  refine ⟨u, hux, fun e => hx0 (hux.symm.trans (hhub.2 e)), fun j e => ?_, huD,
    DiscBound.mem_latInt_discFaces (by linarith), hcone x (lt_of_le_of_lt hx ?_)⟩
  · have := hpin.2 ⟨j, e⟩
    rw [hux, hxp] at this
    exact Bool.false_ne_true this
  · exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

/-- (H1), the sines: on the faces with a corner within flat distance `199` of the hub, the trial's angles have sine
at least `2/5`. -/
theorem hub_sin (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {f : N.FlatPt → ℂ} (h6 : N.deg h₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R → N.deg v = 6) {k₀ : ℕ}
    (hemb : InjOn (latChart hP.1 (devLabel N h₀ k₀)) (ball 0 R)) {ρ : ℝ} (hρ : 6400 ≤ ρ) (hR : 202 + √3 / 3 ≤ R)
    {c : ℂ} (hc : ‖c‖ = 1) {G : ℂ → ℂ}
    (hval : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → c * f (latChart hP.1 (devLabel N h₀ k₀) z) = z⁻¹ + G z)
    (hG : ∀ z : ℂ, ‖z‖ ≤ 200 → DifferentiableAt ℂ G z ∧ ‖deriv G z‖ ≤ 5 / 4 / ρ ^ 2)
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces)
    (hgD : ∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal 199) (j : Fin 3) :
    2 / 5 ≤ Real.sin (N.angle (hubTrial N hP.1 f h₀) g j) := by
  have hsq : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  by_cases hh : ∃ a, N.faceVertex g a = h₀
  · rw [hub_equilateral hP.1 f hg hh j, Real.sin_pi_div_three]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · obtain ⟨a, ha⟩ := hgD
    obtain ⟨u, k, r, -, -, hgF, hFM⟩ := exists_face_chart hP h6 hcone hemb (by norm_num) (by linarith) hg ha
    have h0 : ∀ i, corner (sector u k).1 i ≠ 0 := fun i e => hh ⟨i + r, by rw [hgF, e, devLabel_zero]⟩
    have hF := isLatFace_sector u k
    have he := e200_le hρ
    obtain ⟨hb, -, -⟩ := lat_face_bounds hP h6 hcone hemb (M := 200) (by linarith) (by linarith) (by linarith)
      (by linarith) hc hval hG hF h0 (fun i => (hFM i).trans (by norm_num)) (j - r)
    have ht := (face_transfer hP (f := f) hc hgF (j - r)).1
    rw [sub_add_cancel] at ht
    rw [ht]
    have hm := (modelAngle_bounds hF (h0 (j - r)) (h0 (j - r + 1)) (h0 (j - r + 2))).2.2.1
    have hs := abs_le.1 (Real.abs_sin_sub_sin_le
      (rowAngle (hubTrial N hP.1 f h₀ ∘ devLabel N h₀ k₀) (sector u k).1 (j - r))
      (chordAngle (fun u => (latZ u)⁻¹) (sector u k).1 (j - r)))
    linarith [hs.1]

/-- (H1), the gap: at a vertex within flat distance `199` of the hub, neither `h₀` nor a pin, the trial's two angles
opposite each edge sum to at most `π − 1/2` (`gap_core`'s conclusion). -/
theorem hub_gap (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {f : N.FlatPt → ℂ} (h6 : N.deg h₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R → N.deg v = 6) {k₀ : ℕ}
    (hemb : InjOn (latChart hP.1 (devLabel N h₀ k₀)) (ball 0 R)) {ρ : ℝ} (hρ : 6400 ≤ ρ) (hR : 202 + √3 / 3 ≤ R)
    {c : ℂ} (hc : ‖c‖ = 1) {G : ℂ → ℂ}
    (hval : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → c * f (latChart hP.1 (devLabel N h₀ k₀) z) = z⁻¹ + G z)
    (hG : ∀ z : ℂ, ‖z‖ ≤ 200 → DifferentiableAt ℂ G z ∧ ‖deriv G z‖ ≤ 5 / 4 / ρ ^ 2) {x : Fin N.V}
    (hx : edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal 199) (hx0 : x ≠ h₀)
    (hxp : N.adjB h₀ x = false) (m : ℕ) :
    rowAngle (hubTrial N hP.1 f h₀) (N.starFace x m) 2 + rowAngle (hubTrial N hP.1 f h₀) (N.starFace x (m + 5)) 1 ≤
      π - 1 / 2 := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hsq : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  obtain ⟨hφ, -⟩ := latChart_disc h h6 hcone hemb
  obtain ⟨u, rfl, hu0, hup, huD, huI, h6u⟩ := exists_free_label hP h6 hR hcone hemb hx hx0 hxp
  obtain ⟨k₂, -, hlv⟩ := exists_lv_eq hP.1 hφ huI (h.2.1 _)
  have hsf : ∀ n : Fin 6, N.starFace (devLabel N h₀ k₀ u) (k₂ + (n : ℕ)) =
      (devLabel N h₀ k₀ u, devLabel N h₀ k₀ (u + ustep n), devLabel N h₀ k₀ (u + ustep (n + 1))) := by
    intro n
    have e1 := hlv n
    have e2 := hlv ((n : ℕ) + 1)
    rw [Fin.cast_val_eq_self] at e1
    rw [Nat.cast_add, Fin.cast_val_eq_self, Nat.cast_one, ← add_assoc] at e2
    rw [Net.starFace, e1, e2]
  have hmod : ∀ (n : Fin 6) (m' : ℕ), (k₂ + (n : ℕ)) % 6 = m' % 6 →
      N.starFace (devLabel N h₀ k₀ u) m' = N.starFace (devLabel N h₀ k₀ u) (k₂ + (n : ℕ)) := by
    intro n m' e
    rw [← starFace_mod_six h h6u m', ← e]
    exact starFace_mod_six h h6u _
  obtain ⟨n, hn⟩ : ∃ n : Fin 6, (n : ℕ) = (m + 6 - k₂ % 6) % 6 :=
    ⟨((m + 6 - k₂ % 6 : ℕ) : Fin 6), Fin.val_natCast _ _⟩
  have h5 : ((n + 5 : Fin 6) : ℕ) = ((n : ℕ) + 5) % 6 := by
    fin_cases n <;> rfl
  rw [hmod n m (by omega), hmod (n + 5) (m + 5) (by omega), hsf, hsf]
  have r1 := TubeNet.rowAngle_rot (corner_sector_rot (devLabel N h₀ k₀) u n) (hubTrial N hP.1 f h₀)
    ((sector u n).2 + 2)
  have r2 := TubeNet.rowAngle_rot (corner_sector_rot (devLabel N h₀ k₀) u (n + 5)) (hubTrial N hP.1 f h₀)
    ((sector u (n + 5)).2 + 1)
  rw [show (sector u n).2 + 2 + -(sector u n).2 = 2 by abel] at r1
  rw [show (sector u (n + 5)).2 + 1 + -(sector u (n + 5)).2 = 1 by abel] at r2
  rw [r1, r2]
  have he := e200_le hρ
  have hb1 := abs_le.1 (lat_face_bounds hP h6 hcone hemb (M := 200) (by linarith) (by linarith) (by linarith)
    (by linarith) hc hval hG (isLatFace_sector u n) (sector_corner_ne_zero hu0 hup n)
    (fun i => (norm_corner_sector_le u n i).trans (by linarith)) ((sector u n).2 + 2)).1
  have hb2 := abs_le.1 (lat_face_bounds hP h6 hcone hemb (M := 200) (by linarith) (by linarith) (by linarith)
    (by linarith) hc hval hG (isLatFace_sector u (n + 5)) (sector_corner_ne_zero hu0 hup (n + 5))
    (fun i => (norm_corner_sector_le u (n + 5) i).trans (by linarith)) ((sector u (n + 5)).2 + 1)).1
  have hopp := modelAngle_opp hu0 (add_ustep_ne_zero hup n) (add_ustep_ne_zero hup (n + 1))
    (add_ustep_ne_zero hup (n + 5))
  linarith [Real.pi_gt_three, hb1.2, hb2.2]

/-- (H1), the pins: at a pin, the trial's angles in the four faces avoiding `h₀` sum to within `1/100` of `2π/3`. -/
theorem hub_pin (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {f : N.FlatPt → ℂ} (h6 : N.deg h₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R → N.deg v = 6) {k₀ : ℕ}
    (hemb : InjOn (latChart hP.1 (devLabel N h₀ k₀)) (ball 0 R)) {ρ : ℝ} (hρ : 6400 ≤ ρ) (hR : 202 + √3 / 3 ≤ R)
    {c : ℂ} (hc : ‖c‖ = 1) {G : ℂ → ℂ}
    (hval : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → c * f (latChart hP.1 (devLabel N h₀ k₀) z) = z⁻¹ + G z)
    (hG : ∀ z : ℂ, ‖z‖ ≤ 200 → DifferentiableAt ℂ G z ∧ ‖deriv G z‖ ≤ 5 / 4 / ρ ^ 2) {p : Fin N.V}
    (hp : N.adjB h₀ p = true) :
    |cornerStar N (fun g j => if ∃ a, N.faceVertex g a = h₀ then 0 else N.angle (hubTrial N hP.1 f h₀) g j) p -
      2 * π / 3| ≤ 1 / 100 := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hsq : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have hR1 : 1 < R := by linarith
  have hρ0 : 0 < ρ := by linarith
  have h2 : (6400 : ℝ) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by norm_num) hρ 2
  obtain ⟨hφ, -⟩ := latChart_disc h h6 hcone hemb
  obtain ⟨y, hy⟩ := exists_linkArcs_of_adjB hP.1 hp
  obtain ⟨i, rfl⟩ := DiscBound.exists_ustep_of_mem (k₀ := k₀) h h6 hy
  have hu1 : ‖latZ (ustep i)‖ = 1 := by rw [latZ_ustep, norm_ω_pow]
  have hiI : ustep i ∈ latInt (discFaces R) := DiscBound.mem_latInt_discFaces (by rw [hu1]; linarith)
  have h6i : N.deg (devLabel N h₀ k₀ (ustep i)) = 6 := by
    refine hcone _ ?_
    rw [← latChart_latZ_vtxPt hP.1 (devLabel N h₀ k₀) (ustep i),
      edist_vtxPt_latChart h h6 hcone hemb (by rw [hu1]; linarith), hu1]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hG' : ∀ k : Fin 6, ∀ g ∈ N.faces, ∀ r : Fin 3,
      (∀ i', N.faceVertex g (i' + r) = devLabel N h₀ k₀ (corner (sector (ustep i) k).1 i')) →
      (if ∃ a, N.faceVertex g a = h₀ then 0 else N.angle (hubTrial N hP.1 f h₀) g ((sector (ustep i) k).2 + r)) =
        if ∃ a, corner (sector (ustep i) k).1 a = 0 then 0
        else rowAngle (hubTrial N hP.1 f h₀ ∘ devLabel N h₀ k₀) (sector (ustep i) k).1 (sector (ustep i) k).2 := by
    intro k g _ r hgF
    have hiff : (∃ a, N.faceVertex g a = h₀) ↔ ∃ a, corner (sector (ustep i) k).1 a = 0 := by
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨a - r, (label_hub_pin hP h6 hR1 hcone hemb ⟨_, hiI k, _, rfl⟩).1.1 ?_⟩
        rw [← hgF, sub_add_cancel, ha]
      · rintro ⟨a, ha⟩
        exact ⟨a + r, by rw [hgF, ha, devLabel_zero]⟩
    by_cases hz : ∃ a, corner (sector (ustep i) k).1 a = 0
    · rw [if_pos (hiff.2 hz), if_pos hz]
    · rw [if_neg (mt hiff.1 hz), if_neg hz]
      exact TubeNet.angle_rot hgF _ _
  have hcond : ∀ k : Fin 6, (∃ a, corner (sector (ustep i) k).1 a = 0) ↔
      (ustep i + ustep k = 0 ∨ ustep i + ustep (k + 1) = 0) := by
    intro k
    obtain ⟨e0, e1, e2⟩ := corner_sector (ustep i) k
    have hb : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
    constructor
    · rintro ⟨a, ha⟩
      rcases hb (sector (ustep i) k).2 a with rfl | rfl | rfl
      · exact absurd (e0.symm.trans ha) (ustep_ne_zero i)
      · exact Or.inl (e1.symm.trans ha)
      · exact Or.inr (e2.symm.trans ha)
    · rintro (e | e)
      · exact ⟨_, e1.trans e⟩
      · exact ⟨_, e2.trans e⟩
  have he2 : 5 / 4 * 2 ^ 2 / ρ ^ 2 ≤ 1 / 256 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hk : ∀ k : Fin 6, |(if ∃ a, corner (sector (ustep i) k).1 a = 0 then 0
      else rowAngle (hubTrial N hP.1 f h₀ ∘ devLabel N h₀ k₀) (sector (ustep i) k).1 (sector (ustep i) k).2) -
      (if ustep i + ustep k = 0 ∨ ustep i + ustep (k + 1) = 0 then 0
      else chordAngle (fun u => (latZ u)⁻¹) (sector (ustep i) k).1 (sector (ustep i) k).2)| ≤
      32 * (5 / 4 * 2 ^ 2 / ρ ^ 2) := by
    intro k
    by_cases hz : ∃ a, corner (sector (ustep i) k).1 a = 0
    · rw [if_pos hz, if_pos ((hcond k).1 hz), sub_zero, abs_zero]
      positivity
    · rw [if_neg hz, if_neg (mt (hcond k).2 hz)]
      have h0 : ∀ a, corner (sector (ustep i) k).1 a ≠ 0 := fun a e => hz ⟨a, e⟩
      exact (lat_face_bounds hP h6 hcone hemb (M := 2) hρ0 (by linarith) (by linarith) he2 hc hval
        (fun z hz' => hG z (by linarith)) (isLatFace_sector _ _) h0
        (fun a => by linarith [norm_corner_sector_le (ustep i) k a]) _).1
  rw [cornerStar, TubeNet.star_sum_chart h hφ hiI h6i
    (fun g j => if ∃ a, N.faceVertex g a = h₀ then 0 else N.angle (hubTrial N hP.1 f h₀) g j)
    (fun F j => if ∃ a, corner F a = 0 then 0 else rowAngle (hubTrial N hP.1 f h₀ ∘ devLabel N h₀ k₀) F j) hG',
    ← modelAngle_pin i, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hk k).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show ((6 : ℕ) : ℝ) * (32 * (5 / 4 * 2 ^ 2 / ρ ^ 2)) = 960 / ρ ^ 2 by push_cast; ring,
    div_le_iff₀ (by positivity)]
  linarith

/-- (H2), the face sums: on the faces with a corner within flat distance `199` of the hub, the hub references sum
to `π`. -/
theorem hub_face_sum (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {f : N.FlatPt → ℂ} (h6 : N.deg h₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R → N.deg v = 6) {k₀ : ℕ}
    (hemb : InjOn (latChart hP.1 (devLabel N h₀ k₀)) (ball 0 R)) {ρ : ℝ} (hρ : 6400 ≤ ρ) (hR : 202 + √3 / 3 ≤ R)
    {c : ℂ} (hc : ‖c‖ = 1) {G : ℂ → ℂ}
    (hval : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → c * f (latChart hP.1 (devLabel N h₀ k₀) z) = z⁻¹ + G z)
    (hG : ∀ z : ℂ, ‖z‖ ≤ 200 → DifferentiableAt ℂ G z ∧ ‖deriv G z‖ ≤ 5 / 4 / ρ ^ 2)
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces)
    (hgD : ∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal 199) :
    ∑ j, hubRef N hP.1 f h₀ g j = π := by
  have hsq : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  by_cases hh : ∃ a, N.faceVertex g a = h₀
  · simp only [hubRef_eq, if_pos hh, Fin.sum_univ_three]
    ring
  · obtain ⟨a, ha⟩ := hgD
    obtain ⟨u, k, r, -, -, hgF, hFM⟩ := exists_face_chart hP h6 hcone hemb (by norm_num) (by linarith) hg ha
    have h0 : ∀ i, corner (sector u k).1 i ≠ 0 := fun i e => hh ⟨i + r, by rw [hgF, e, devLabel_zero]⟩
    have hF := isLatFace_sector u k
    have he := e200_le hρ
    have hb := fun j : Fin 3 => lat_face_bounds hP h6 hcone hemb (M := 200) (by linarith) (by linarith)
      (by linarith) (by linarith) hc hval hG hF h0 (fun i => (hFM i).trans (by norm_num)) j
    have hr : ∀ j, 0 < (cornerRatio (fun v => f (N.vtxPt hP.1 v)) g j).im := by
      intro j
      have ht := (face_transfer hP (f := f) hc hgF (j - r)).2.2
      rw [sub_add_cancel] at ht
      rw [ht]
      exact (hb (j - r)).2.2
    simp only [hubRef_eq, if_neg hh]
    refine chord_sum_of_ratio (hr 0) (hr 1) ?_
    have ht := (face_transfer hP (f := f) hc hgF (0 - r)).2.1
    rw [sub_add_cancel] at ht
    rw [ht]
    obtain ⟨hm1, hm2, -⟩ := modelAngle_bounds hF (h0 (0 - r)) (h0 (0 - r + 1)) (h0 (0 - r + 2))
    have hb2 := abs_le.1 (hb (0 - r)).2.1
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])

/-- (H2), the flat stars: at a vertex within flat distance `199` of the hub, neither `h₀` nor a pin, the hub
references sum to `2π`. -/
theorem hub_flat_star (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {f : N.FlatPt → ℂ} (h6 : N.deg h₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R → N.deg v = 6) {k₀ : ℕ}
    (hemb : InjOn (latChart hP.1 (devLabel N h₀ k₀)) (ball 0 R)) {ρ : ℝ} (hρ : 6400 ≤ ρ) (hR : 202 + √3 / 3 ≤ R)
    {c : ℂ} (hc : ‖c‖ = 1) {G : ℂ → ℂ}
    (hval : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → c * f (latChart hP.1 (devLabel N h₀ k₀) z) = z⁻¹ + G z)
    (hG : ∀ z : ℂ, ‖z‖ ≤ 200 → DifferentiableAt ℂ G z ∧ ‖deriv G z‖ ≤ 5 / 4 / ρ ^ 2) {x : Fin N.V}
    (hx : edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal 199) (hx0 : x ≠ h₀)
    (hxp : N.adjB h₀ x = false) :
    cornerStar N (hubRef N hP.1 f h₀) x = 2 * π := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hsq : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  obtain ⟨hφ, -⟩ := latChart_disc h h6 hcone hemb
  obtain ⟨u, rfl, hu0, hup, huD, huI, h6u⟩ := exists_free_label hP h6 hR hcone hemb hx hx0 hxp
  have hG' : ∀ k : Fin 6, ∀ g ∈ N.faces, ∀ r : Fin 3,
      (∀ i, N.faceVertex g (i + r) = devLabel N h₀ k₀ (corner (sector u k).1 i)) →
      hubRef N hP.1 f h₀ g ((sector u k).2 + r) =
        chordAngle (fun w => c * f (latChart hP.1 (devLabel N h₀ k₀) (latZ w))) (sector u k).1 (sector u k).2 := by
    intro k g hg r hgF
    have hh : ¬∃ a, N.faceVertex g a = h₀ := by
      rintro ⟨a, ha⟩
      have hu : N.faceVertex g ((sector u k).2 + r) = devLabel N h₀ k₀ u := by
        rw [hgF, (corner_sector u k).1]
      have hne : N.faceVertex g a ≠ N.faceVertex g ((sector u k).2 + r) := by
        rw [ha, hu]
        exact Ne.symm hx0
      have := adjB_of_face hg hne
      rw [ha, hu, hxp] at this
      exact Bool.false_ne_true this
    rw [hubRef_eq, if_neg hh]
    exact (face_transfer hP (f := f) hc hgF _).2.1
  rw [cornerStar, TubeNet.star_sum_chart h hφ huI h6u (hubRef N hP.1 f h₀)
    (chordAngle fun w => c * f (latChart hP.1 (devLabel N h₀ k₀) (latZ w))) hG', ← starSum_eq_sum_sector]
  have he := e200_le hρ
  have hb := fun k : Fin 6 => lat_face_bounds hP h6 hcone hemb (M := 200) (by linarith) (by linarith)
    (by linarith) (by linarith) hc hval hG (isLatFace_sector u k) (sector_corner_ne_zero hu0 hup k)
    (fun i => (norm_corner_sector_le u k i).trans (by linarith)) (sector u k).2
  have hccw : ∀ k, Ccw (fun w => c * f (latChart hP.1 (devLabel N h₀ k₀) (latZ w))) u k := by
    intro k
    obtain ⟨e0, e1, e2⟩ := corner_sector u k
    have hcr := (hb k).2.2
    rw [cornerRatio, e0, e1, e2] at hcr
    exact hcr
  have hex : chordExcess (fun w => c * f (latChart hP.1 (devLabel N h₀ k₀) (latZ w))) u =
      ∑ k : Fin 6, (chordAngle (fun w => c * f (latChart hP.1 (devLabel N h₀ k₀) (latZ w))) (sector u k).1
        (sector u k).2 - chordAngle (fun w => (latZ w)⁻¹) (sector u k).1 (sector u k).2) := by
    have h1 := chordExcess_inv hu0 hup
    rw [chordExcess, starSum_eq_sum_sector] at h1 ⊢
    rw [Finset.sum_sub_distrib]
    linarith
  have hsmall : |chordExcess (fun w => c * f (latChart hP.1 (devLabel N h₀ k₀) (latZ w))) u| < 2 * π := by
    rw [hex]
    refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => (hb k).2.1)) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith [Real.pi_gt_three]
  have := chordExcess_eq_zero_of_ccw hccw hsmall
  rw [chordExcess] at this
  linarith

/-- At most `6 · (16/3)(D + 1)²` faces have a corner within flat distance `D` of the hub: the vertices within `D` are
labels of lattice points of norm at most `D` (`exists_label`), at most `(16/3)(D + 1)²` of them (`box_card_le`),
each of degree `6` and so a corner of at most `6` faces (`length_filter_touch_le`). -/
theorem length_faces_hub_le (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} (h6 : N.deg h₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R → N.deg v = 6) {k₀ : ℕ}
    (hemb : InjOn (latChart hP.1 (devLabel N h₀ k₀)) (ball 0 R)) {D : ℝ} (hD : 0 ≤ D) (hDR : D + 2 + √3 / 3 ≤ R) :
    ((N.faces.filter fun g => decide (∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤
      ENNReal.ofReal D)).length : ℝ) ≤ 6 * (16 / 3 * (D + 1) ^ 2) := by
  have hsq : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  set S := Finset.univ.filter fun x => edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal D with hS
  have hmem : ∀ x, x ∈ S → edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal D := fun x hx => by
    simpa only [hS, Finset.mem_filter, Finset.mem_univ, true_and] using hx
  have e : (N.faces.filter fun g => decide (∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤
      ENNReal.ofReal D)) = N.faces.filter fun g => decide (∃ j, N.faceVertex g j ∈ S) := by
    refine List.filter_congr fun g _ => ?_
    exact decide_eq_decide.2 (by simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and])
  have h1 := TubeNet.length_filter_touch_le hP.1 S
  have h2 : ∑ y ∈ S, N.deg y ≤ S.card * 6 := by
    have := Finset.sum_le_card_nsmul S N.deg 6 fun y hy =>
      (hcone y (lt_of_le_of_lt (hmem y hy) ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)))).le
    simpa using this
  have hsub : S ⊆ (Finset.Icc (-(⌊2 * D / √3⌋₊ : ℤ)) ⌊2 * D / √3⌋₊ ×ˢ
      Finset.Icc (-(⌊2 * D / √3⌋₊ : ℤ)) ⌊2 * D / √3⌋₊).image (devLabel N h₀ k₀) := by
    intro x hx
    have hx' := hmem x hx
    have hlt : edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 x) < ENNReal.ofReal (D + 1) :=
      lt_of_le_of_lt hx' ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    obtain ⟨u, -, hux, -, hd⟩ := exists_label hP h6 hcone hemb (by linarith) hlt
    rw [hd] at hx'
    exact Finset.mem_image.2
      ⟨u, VertexCount.mem_box_of_norm_latZ_le ((ENNReal.ofReal_le_ofReal_iff hD).1 hx'), hux⟩
  have h4 : (S.card : ℝ) ≤ ((2 * ⌊2 * D / √3⌋₊ + 1 : ℕ) : ℝ) ^ 2 := by
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_product, VertexCount.card_Icc_neg] at this
    rw [sq]
    exact_mod_cast this
  have h5 := VertexCount.box_card_le hD
  rw [e]
  have h6' : ((N.faces.filter fun g => decide (∃ j, N.faceVertex g j ∈ S)).length : ℝ) ≤ S.card * 6 := by
    exact_mod_cast h1.trans h2
  linarith

/-- (H3), the sum of squares: over the faces with a corner within flat distance `(134 + √3)/3` of the hub, the squared
differences of the trial's angles and the hub references sum to at most `7·10¹⁵/ρ⁴`. -/
theorem hub_h3 (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {f : N.FlatPt → ℂ} (h6 : N.deg h₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R → N.deg v = 6) {k₀ : ℕ}
    (hemb : InjOn (latChart hP.1 (devLabel N h₀ k₀)) (ball 0 R)) {ρ : ℝ} (hρ : 6400 ≤ ρ) (hR : 202 + √3 / 3 ≤ R)
    {c : ℂ} (hc : ‖c‖ = 1) {G : ℂ → ℂ}
    (hval : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → c * f (latChart hP.1 (devLabel N h₀ k₀) z) = z⁻¹ + G z)
    (hG : ∀ z : ℂ, ‖z‖ ≤ 200 → DifferentiableAt ℂ G z ∧ ‖deriv G z‖ ≤ 5 / 4 / ρ ^ 2) :
    (N.faces.map fun g =>
      if ∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal ((134 + √3) / 3)
      then ∑ j, (N.angle (hubTrial N hP.1 f h₀) g j - hubRef N hP.1 f h₀ g j) ^ 2 else 0).sum ≤
      7 * 10 ^ 15 / ρ ^ 4 := by
  have hsq : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have hsq2 : √3 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hD0 : (0 : ℝ) ≤ (134 + √3) / 3 := by positivity
  have hD47 : (134 + √3) / 3 + 1 ≤ 47 := by linarith
  have hρ0 : 0 < ρ := by linarith
  have h2 : (6400 : ℝ) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by norm_num) hρ 2
  have he47 : 5 / 4 * 47 ^ 2 / ρ ^ 2 ≤ 1 / 256 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hle : ∀ g ∈ N.faces,
      (if ∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal ((134 + √3) / 3)
        then ∑ j, (N.angle (hubTrial N hP.1 f h₀) g j - hubRef N hP.1 f h₀ g j) ^ 2 else 0) ≤
      (if ∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal ((134 + √3) / 3)
        then 3 * (64 * (5 / 4 * 47 ^ 2 / ρ ^ 2)) ^ 2 else 0) := by
    intro g hg
    split_ifs with hga
    · have hj : ∀ j, (N.angle (hubTrial N hP.1 f h₀) g j - hubRef N hP.1 f h₀ g j) ^ 2 ≤
          (64 * (5 / 4 * 47 ^ 2 / ρ ^ 2)) ^ 2 := by
        intro j
        by_cases hh : ∃ a, N.faceVertex g a = h₀
        · rw [hub_equilateral hP.1 f hg hh j, hubRef_eq, if_pos hh, sub_self, zero_pow two_ne_zero]
          positivity
        · obtain ⟨a, ha⟩ := hga
          obtain ⟨u, k, r, -, -, hgF, hFM⟩ := exists_face_chart hP h6 hcone hemb hD0 (by linarith) hg ha
          have h0 : ∀ i, corner (sector u k).1 i ≠ 0 := fun i e => hh ⟨i + r, by rw [hgF, e, devLabel_zero]⟩
          have hb := lat_face_bounds hP h6 hcone hemb (M := 47) hρ0 (by linarith) (by linarith) he47 hc hval
            (fun z hz => hG z (by linarith)) (isLatFace_sector u k) h0 (fun i => (hFM i).trans hD47) (j - r)
          obtain ⟨ht1, ht2, -⟩ := face_transfer hP (f := f) hc hgF (j - r)
          rw [sub_add_cancel] at ht1 ht2
          rw [hubRef_eq, if_neg hh, ht1, ht2]
          have hb1 := abs_le.1 hb.1
          have hb2 := abs_le.1 hb.2.1
          exact sq_le_sq' (by linarith) (by linarith)
      calc ∑ j, (N.angle (hubTrial N hP.1 f h₀) g j - hubRef N hP.1 f h₀ g j) ^ 2
          ≤ ∑ _j : Fin 3, (64 * (5 / 4 * 47 ^ 2 / ρ ^ 2)) ^ 2 := Finset.sum_le_sum fun j _ => hj j
        _ = 3 * (64 * (5 / 4 * 47 ^ 2 / ρ ^ 2)) ^ 2 := by simp
    · exact le_rfl
  refine (lsum_le_lsum hle).trans ((TubeNet.sum_map_ite_const _ _ _).trans_le ?_)
  have hn := length_faces_hub_le hP h6 hcone hemb hD0 (by linarith : (134 + √3) / 3 + 2 + √3 / 3 ≤ R)
  have hρne : ρ ≠ 0 := hρ0.ne'
  have hK : 3 * (64 * (5 / 4 * 47 ^ 2 / ρ ^ 2)) ^ 2 = 93689875200 / ρ ^ 4 := by
    field_simp
    ring
  rw [hK]
  calc _ ≤ 6 * (16 / 3 * ((134 + √3) / 3 + 1) ^ 2) * (93689875200 / ρ ^ 4) :=
        mul_le_mul_of_nonneg_right hn (by positivity)
    _ ≤ 6 * (16 / 3 * 47 ^ 2) * (93689875200 / ρ ^ 4) := by gcongr
    _ = 6622749898137600 / ρ ^ 4 := by ring
    _ ≤ 7 * 10 ^ 15 / ρ ^ 4 := by gcongr; norm_num

/-- **The hub estimates on the net** ((H1)–(H3) of the E4-rest plan's packet 6). For a prime six-net with
cone-separation `s ≥ 328050` and a hub `h₀` at flat distance at least `s/8` from every cone point, the trial
`hubTrial` and the references `hubRef` satisfy, with `K = s/50`: (H1) on the faces with a corner within flat distance
`199` of `h₀` the trial's angles have sine at least `2/5`, the faces at `h₀` are equilateral, at the vertices within
`199` other than `h₀` and the pins the gap `π − 1/2` holds in `gap_core`'s form, and at each pin the trial's angles in
the faces avoiding `h₀` sum to within `1/100` of `2π/3`; (H2) on the faces with a corner within `199` the references
sum to `π`, and at the vertices within `199` other than `h₀` and the pins they sum to `2π`; (H3) on the faces with a
corner within `(134 + √3)/3` the squared differences sum to at most `7·10¹⁵/K⁴`. -/
theorem hub_assembly (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ}
    (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀)) :
    (∀ g ∈ N.faces, (∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal 199) →
      ∀ j, 2 / 5 ≤ Real.sin (N.angle (hubTrial N hP.1 f h₀) g j)) ∧
    (∀ g ∈ N.faces, (∃ a, N.faceVertex g a = h₀) → ∀ j, N.angle (hubTrial N hP.1 f h₀) g j = π / 3) ∧
    (∀ x, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal 199 → x ≠ h₀ → N.adjB h₀ x = false →
      ∀ m : ℕ, rowAngle (hubTrial N hP.1 f h₀) (N.starFace x m) 2 +
        rowAngle (hubTrial N hP.1 f h₀) (N.starFace x (m + 5)) 1 ≤ π - 1 / 2) ∧
    (∀ p, N.adjB h₀ p = true → |cornerStar N (fun g j => if ∃ a, N.faceVertex g a = h₀ then 0
        else N.angle (hubTrial N hP.1 f h₀) g j) p - 2 * π / 3| ≤ 1 / 100) ∧
    (∀ g ∈ N.faces, (∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal 199) →
      ∑ j, hubRef N hP.1 f h₀ g j = π) ∧
    (∀ x, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal 199 → x ≠ h₀ → N.adjB h₀ x = false →
      cornerStar N (hubRef N hP.1 f h₀) x = 2 * π) ∧
    (N.faces.map fun g =>
      if ∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal ((134 + √3) / 3)
      then ∑ j, (N.angle (hubTrial N hP.1 f h₀) g j - hubRef N hP.1 f h₀ g j) ^ 2 else 0).sum ≤
      7 * 10 ^ 15 / (s / 50) ^ 4 := by
  obtain ⟨h6, hcone, hemb, -⟩ := net_discs hP hs hsep hfar
  have hsq : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have hsq2 : √3 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hK : 6561 ≤ s / 50 := by linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = 2 * (s / 50) - 1 - √3 / 3 := ⟨_, rfl⟩
  have hρK : s / 50 ≤ ρ := by linarith
  have hρ : 6400 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hR : 202 + √3 / 3 ≤ 2 * (s / 50) := by linarith
  obtain ⟨k₁, g₀, hg, hg0, hg1, hval⟩ := hub_chart hU h6 hcone (hemb 0) hρ0 (by linarith)
  have hG : ∀ z : ℂ, ‖z‖ ≤ 200 → DifferentiableAt ℂ (fun z => ω ^ k₁ * g₀ (ω ^ k₁ * z)) z ∧
      ‖deriv (fun z => ω ^ k₁ * g₀ (ω ^ k₁ * z)) z‖ ≤ 5 / 4 / ρ ^ 2 :=
    fun z hz => deriv_unit_le hρ0 hg hg0 hg1 (by linarith) (norm_ω_pow k₁) hz
  have hc := norm_ω_pow k₁
  refine ⟨fun g hg' hD j => hub_sin hP h6 hcone (hemb 0) hρ hR hc hval hG hg' hD j,
    fun g hg' hh j => hub_equilateral hP.1 f hg' hh j,
    fun x hx hx0 hxp m => hub_gap hP h6 hcone (hemb 0) hρ hR hc hval hG hx hx0 hxp m,
    fun p hp => hub_pin hP h6 hcone (hemb 0) hρ hR hc hval hG hp,
    fun g hg' hD => hub_face_sum hP h6 hcone (hemb 0) hρ hR hc hval hG hg' hD,
    fun x hx hx0 hxp => hub_flat_star hP h6 hcone (hemb 0) hρ hR hc hval hG hx hx0 hxp,
    (hub_h3 hP h6 hcone (hemb 0) hρ hR hc hval hG).trans ?_⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) hρK 4)

end

end FixedSep.HubNet
