import IdealPrime.HeadQuad
import IdealPrime.Phase

/-!
# Lemma E: the shortcut at a first head bounds the ear's phase output

Second proof, nw3000 item 5 and §4 (nw2950 §B). In the cusp polygon of `z`, an ear arc runs from the unit corner
`S = c 0` to the unit corner `E = c e`, with sides `1/2, 1/10` and the rest `2/5`. A point `Z` of the polygon's
closure at distance at least `1` from `E` makes, at `E`, an angle `s` with the last side that is at least the angle
`ψ = κ − δ` between the last side and the chord to `S` (`ear_shortcut`): otherwise `Z` would lie strictly on the far
side of the chord `E S`, hence in one of the triangles `E c j c (j+1)` of the arc (`fan_far`), at distance less than
one from `E`. The phase bound (`phase_le`) gives `ψ ≥ t₁/2 + 3t₂/5`, `t₁, t₂` the turns at `c 1`, `c 2`.
-/

namespace IdealPrime

open Complex Finset FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn
open scoped Real

noncomputable section

/-- **A point of a fan triangle** is no farther from the apex `0` than the far corners: `z` left of `a`, right of
`b`, and left of the side `a b`. -/
theorem tri_norm_le {a b z : ℂ} (h1 : 0 < cross a z) (h2 : 0 ≤ cross z b) (h3 : 0 ≤ cross (b - a) (z - a)) :
    ‖z‖ ≤ max ‖a‖ ‖b‖ := by
  set α := cross z b
  set β := cross a z
  set D := cross a b
  have h3' : α + β ≤ D := by
    have : cross (b - a) (z - a) = D - α - β := by simp only [cross, α, β, D, Complex.sub_re, Complex.sub_im]; ring
    linarith
  have hD : 0 < D := by linarith
  have hcr : (D : ℂ) * z = (α : ℂ) * a + (β : ℂ) * b := by
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, α, β, D, cross] <;> ring
  have hM : ‖(D : ℂ) * z‖ ≤ D * max ‖a‖ ‖b‖ := by
    rw [hcr]
    calc ‖(α : ℂ) * a + (β : ℂ) * b‖ ≤ ‖(α : ℂ) * a‖ + ‖(β : ℂ) * b‖ := norm_add_le _ _
      _ = α * ‖a‖ + β * ‖b‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h2,
          Real.norm_of_nonneg h1.le]
      _ ≤ α * max ‖a‖ ‖b‖ + β * max ‖a‖ ‖b‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h2)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) h1.le)
      _ ≤ D * max ‖a‖ ‖b‖ := by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right h3' ((norm_nonneg _).trans (le_max_left _ _))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hD.le] at hM
  exact le_of_mul_le_mul_left hM hD

/-- **The triangle fan from `E`.** An arc `P 0, …, P e = E` with `Z` left of every side and strictly left of the
chord `E → P 0`: `Z` is no farther from `E` than some `P j`, `j < e`. -/
theorem fan_far {P : ℕ → ℂ} {E Z : ℂ} {e : ℕ} (hE : P e = E) (h0 : 0 < cross (P 0 - E) (Z - E))
    (hside : ∀ j < e, 0 ≤ orient (P j) (P (j + 1)) Z) : ∃ j < e, ‖Z - E‖ ≤ ‖P j - E‖ := by
  classical
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; rw [hE, sub_self] at h0; simp [cross] at h0
    · exact h
  have hex : ∃ j, j < e ∧ cross (P (j + 1) - E) (Z - E) ≤ 0 :=
    ⟨e - 1, by omega, by rw [Nat.sub_add_cancel he, hE, sub_self]; simp [cross]⟩
  set j := Nat.find hex with hj
  obtain ⟨hje, hj1⟩ := Nat.find_spec hex
  rw [← hj] at hje hj1
  have hj0 : 0 < cross (P j - E) (Z - E) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h]; exact h0
    · have hmin := Nat.find_min hex (show j - 1 < j by omega)
      push Not at hmin
      have := hmin (by omega)
      rwa [Nat.sub_add_cancel h] at this
  have hs := hside j hje
  rw [orient_eq_cross] at hs
  have ht := tri_norm_le (a := P j - E) (b := P (j + 1) - E) (z := Z - E) hj0
    (by have : cross (Z - E) (P (j + 1) - E) = -cross (P (j + 1) - E) (Z - E) := by simp only [cross]; ring
        linarith)
    (by rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]; exact hs)
  rcases le_total ‖P j - E‖ ‖P (j + 1) - E‖ with h | h
  · rw [max_eq_right h] at ht
    rcases Nat.lt_or_ge (j + 1) e with h' | h'
    · exact ⟨j + 1, h', ht⟩
    · rw [show j + 1 = e by omega, hE, sub_self, norm_zero] at ht
      exact ⟨j, hje, ht.trans (norm_nonneg _)⟩
  · rw [max_eq_left h] at ht
    exact ⟨j, hje, ht⟩

variable {ℓ m e₁ e₂ : Fin 4 → ℝ}

/-- **`physL` is the angle of the chart vectors.** In a cusp chart at `ℓ`, the angle at `z_v` between `z_w` and
`z_w'`, for any three vertices (not only consecutive corners). -/
theorem physL_eq_arccos (hF : CuspFrame ℓ m e₁ e₂) {v w w' : Fin 4 → ℝ} (hv0 : mink v v = 0) (hw0 : mink w w = 0)
    (hw'0 : mink w' w' = 0) (hv : 0 < ht ℓ v) (hw : 0 < ht ℓ w) (hw' : 0 < ht ℓ w')
    (hA : chart ℓ e₁ e₂ w ≠ chart ℓ e₁ e₂ v) (hB : chart ℓ e₁ e₂ w' ≠ chart ℓ e₁ e₂ v) :
    physL ℓ v w w' = Real.arccos (dot (chart ℓ e₁ e₂ w - chart ℓ e₁ e₂ v) (chart ℓ e₁ e₂ w' - chart ℓ e₁ e₂ v) /
      (‖chart ℓ e₁ e₂ w - chart ℓ e₁ e₂ v‖ * ‖chart ℓ e₁ e₂ w' - chart ℓ e₁ e₂ v‖)) := by
  set z := chart ℓ e₁ e₂
  have dA := chart_dist_sq hF hw0 hv0 hw hv
  have dB := chart_dist_sq hF hw'0 hv0 hw' hv
  have dC := chart_dist_sq hF hw0 hw'0 hw hw'
  have hA' : 0 < ‖z w - z v‖ := norm_pos_iff.2 (sub_ne_zero.2 hA)
  have hB' : 0 < ‖z w' - z v‖ := norm_pos_iff.2 (sub_ne_zero.2 hB)
  have hQA : -mink v w = ‖z w - z v‖ ^ 2 * (ht ℓ w * ht ℓ v) := by
    rw [dA, mink_comm]; field_simp
  have hQB : -mink v w' = ‖z w' - z v‖ ^ 2 * (ht ℓ w' * ht ℓ v) := by
    rw [dB, mink_comm]; field_simp
  have hQC : -mink w w' = ‖z w - z w'‖ ^ 2 * (ht ℓ w * ht ℓ w') := by
    rw [dC]; field_simp
  have hpq : ‖z w - z w'‖ ^ 2 = ‖z w - z v‖ ^ 2 + ‖z w' - z v‖ ^ 2 -
      2 * dot (z w - z v) (z w' - z v) := by
    rw [show z w - z w' = (z w - z v) - (z w' - z v) by ring]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, dot]; ring
  have hprod : ‖z w - z v‖ * ‖z w' - z v‖ * (ht ℓ v * ht ℓ w * ht ℓ w') =
      √(-mink v w * -mink v w' * ht ℓ w * ht ℓ w') := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by rw [hQA, hQB]; positivity) (by positivity), hQA, hQB]
    ring
  rw [physL, ← hprod, hQA, hQB, hQC, hpq]
  congr 1
  field_simp
  ring

/-- The cosine of `physL` in the chart. -/
theorem cos_physL (hF : CuspFrame ℓ m e₁ e₂) {v w w' : Fin 4 → ℝ} (hv0 : mink v v = 0) (hw0 : mink w w = 0)
    (hw'0 : mink w' w' = 0) (hv : 0 < ht ℓ v) (hw : 0 < ht ℓ w) (hw' : 0 < ht ℓ w')
    (hA : chart ℓ e₁ e₂ w ≠ chart ℓ e₁ e₂ v) (hB : chart ℓ e₁ e₂ w' ≠ chart ℓ e₁ e₂ v) :
    Real.cos (physL ℓ v w w') = dot (chart ℓ e₁ e₂ w - chart ℓ e₁ e₂ v) (chart ℓ e₁ e₂ w' - chart ℓ e₁ e₂ v) /
      (‖chart ℓ e₁ e₂ w - chart ℓ e₁ e₂ v‖ * ‖chart ℓ e₁ e₂ w' - chart ℓ e₁ e₂ v‖) := by
  rw [physL_eq_arccos hF hv0 hw0 hw'0 hv hw hw' hA hB]
  set p := chart ℓ e₁ e₂ w - chart ℓ e₁ e₂ v
  set q := chart ℓ e₁ e₂ w' - chart ℓ e₁ e₂ v
  have hp : 0 < ‖p‖ := norm_pos_iff.2 (sub_ne_zero.2 hA)
  have hq : 0 < ‖q‖ := norm_pos_iff.2 (sub_ne_zero.2 hB)
  have hl := lagrange p q
  have hd : |dot p q| ≤ ‖p‖ * ‖q‖ := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.elim (fun h1 h2 => abs_le.2 ⟨h1, h2⟩)
    nlinarith [sq_nonneg (cross p q)]
  have hpq : 0 < ‖p‖ * ‖q‖ := mul_pos hp hq
  rw [Real.cos_arccos (by rw [le_div_iff₀ hpq]; linarith [(abs_le.1 hd).1])
    (by rw [div_le_iff₀ hpq]; linarith [(abs_le.1 hd).2])]

/-- Rotation by a unit complex number keeps the dot product. -/
theorem dot_conj_mul (u p q : ℂ) (hu : ‖u‖ = 1) :
    dot ((starRingEnd ℂ) u * p) ((starRingEnd ℂ) u * q) = dot p q := by
  have h : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u; rw [hu, Complex.normSq_apply] at this; nlinarith
  simp only [dot, mul_re, mul_im, conj_re, conj_im]
  linear_combination (p.re * q.re + p.im * q.im) * h

/-- The angle identity `|a|² cross(y, x) = dot(a, y) cross(a, x) − cross(a, y) dot(a, x)`. -/
theorem cross_by_angles (a x y : ℂ) :
    ‖a‖ ^ 2 * cross y x = dot a y * cross a x - cross a y * dot a x := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp only [dot, cross]; ring

namespace SampleData

variable {c : ℕ → ℂ} {κ : ℕ → ℤ} {n M : ℕ} (hd : SampleData c κ n M)
include hd

set_option maxHeartbeats 800000 in
/-- **Lemma E in the corner polygon.** An ear arc `c 0, …, c e` with sides `1/2, 1/10` and the rest `2/5`, bent at
`c 1`. A point `Z` left of the arc's sides, at distance at least `1` from `E = c e`, makes with the last side at `E` an
angle `s ∈ (0, π]` of at least `t₁/2 + 3t₂/5`. -/
theorem ear_shortcut {e : ℕ} (he : 3 ≤ e) (hen : e < n) (h0 : ‖pside c 0‖ = 1 / 2) (h1 : ‖pside c 1‖ = 1 / 10)
    (hrest : ∑ k ∈ Ico 2 e, ‖pside c k‖ = 2 / 5) (ht1 : 0 < turnAt c 0) {Z : ℂ}
    (hZ : ∀ j < e, 0 ≤ orient (c j) (c (j + 1)) Z) (hfar : 1 ≤ ‖Z - c e‖) {s : ℝ} (hs0 : 0 < s) (hsπ : s ≤ π)
    (hcos : Real.cos s = dot (Z - c e) (c (e - 1) - c e) / (‖Z - c e‖ * ‖c (e - 1) - c e‖)) :
    turnAt c 0 / 2 + 3 * turnAt c 1 / 5 ≤ s := by
  set U := pside c 0 / (‖pside c 0‖ : ℂ) with hU
  have hU1 : ‖U‖ = 1 := hd.unit_side
  have hmono := hd.dirFrom_mono 0
  set t₁ := turnAt c 0 with ht₁
  set t₂ := turnAt c 1 with ht₂
  set K := dirFrom c 0 (e - 1) with hK
  have hd1 : dirFrom c 0 1 = t₁ := by rw [dirFrom_succ, dirFrom_zero]; simp [ht₁]
  have hd2 : dirFrom c 0 2 = t₁ + t₂ := by rw [dirFrom_succ, hd1]
  have hK2 : t₁ + t₂ ≤ K := by rw [← hd2]; exact hmono (by omega)
  have ht2 := (hd.turnAt_mem 1).1
  -- the chord `S → E` and back
  obtain ⟨δ, hδ0, hδK, hV⟩ := hd.chord_dir (i := 0) (k := e - 1) (by omega) (Or.inr (by omega))
  rw [show 0 + 1 + (e - 1) = e by omega, show 0 + (e - 1) = e - 1 by omega, dirFrom_zero] at *
  obtain ⟨δ', hδ'0, hδ'1, hV'⟩ := hd.chord_dir (i := e) (k := n - e - 1) (by omega) (Or.inl (by omega))
  rw [show e + 1 + (n - e - 1) = n by omega] at hV'
  rw [show e + (n - e - 1) = n - 1 by omega] at hδ'1
  have hcn : c n = c 0 := by simpa using hd.cper 0
  rw [hcn] at hV'
  have hne : c e ≠ c 0 := fun h => by have := hd.inj e 0 hen (by omega) h; omega
  set r := ‖c e - c 0‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [norm_sub_rev, ← hr] at hV'
  have hcis : cis δ' = -cis δ := by
    have e1 : (r : ℂ) * cis δ' = -((r : ℂ) * cis δ) := by
      rw [← hV', ← hV]; ring
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have := e1; rw [← mul_neg] at this; exact mul_left_cancel₀ hr' this
  have hcos' : Real.cos δ' = -Real.cos δ := by
    have := congrArg Complex.re hcis; simpa [cis] using this
  have hsin' : Real.sin δ' = -Real.sin δ := by
    have := congrArg Complex.im hcis; simpa [cis] using this
  have hKe : K ≤ dirFrom c 0 e := hmono (by omega)
  have hδ'2 : δ' ≤ 2 * π := hδ'1.trans (hd.dirFrom_le 0 (by omega))
  have hδδ' : δ' = δ + π := by
    have hc1 : Real.cos (δ' - δ - π) = 1 := by
      rw [Real.cos_sub_pi, Real.cos_sub, hcos', hsin']
      nlinarith [Real.sin_sq_add_cos_sq δ]
    have := (Real.cos_eq_one_iff_of_lt_of_lt (x := δ' - δ - π) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).1 hc1
    linarith
  have hδπ : δ ≤ π := by linarith
  have hψπ : K - δ ≤ π := by linarith
  -- the phase bound: `δ ≤ t₁/10 + 2K/5`
  have hargV : Complex.arg ((starRingEnd ℂ) U * (c e - c 0)) = δ := by
    rw [hV]; exact arg_polar hr0 (by linarith [Real.pi_pos]) hδπ
  obtain ⟨hre, him⟩ := hd.cap_form (e - 1)
  rw [show e - 1 + 1 = e by omega] at hre him
  have hw : ∑ k ∈ range (e - 1), ‖pside c (k + 1)‖ = 1 / 2 := by
    rw [show e - 1 = e - 2 + 1 by omega, sum_range_succ', sum_Ico_eq_sum_range] at *
    rw [show e - 2 + 1 = e - 1 by omega] at *
    have : ∑ k ∈ range (e - 2), ‖pside c (k + 1 + 1)‖ = ∑ k ∈ range (e - 2), ‖pside c (2 + k)‖ :=
      sum_congr rfl fun k _ => by rw [show k + 1 + 1 = 2 + k by omega]
    rw [this, hrest]; simp only [zero_add, h1]; norm_num
  have hph := phase_le (n := e - 1) (ℓ₀ := ‖pside c 0‖) (w := fun k => ‖pside c (k + 1)‖)
    (φ := fun k => dirFrom c 0 (k + 1)) (V := (starRingEnd ℂ) U * (c e - c 0))
    (fun k _ => norm_nonneg _) (fun k hk => ⟨hd.dirFrom_nonneg 0 _, hd.dirFrom_le 0 (by simp at hk; omega)⟩)
    (by rw [hw, h0]) hre him (by rw [hV]; exact mul_ne_zero (by exact_mod_cast hr0.ne') (by
      intro h; have := congrArg Complex.re h; have h2 := congrArg Complex.im h
      simp [cis] at this h2; nlinarith [Real.sin_sq_add_cos_sq δ]))
    (by rw [hV]; simp only [cis, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        exact mul_nonneg hr0.le (Real.sin_nonneg_of_nonneg_of_le_pi hδ0 hδπ))
  simp only at hph
  rw [hw, hargV] at hph
  have hsum : ∑ k ∈ range (e - 1), ‖pside c (k + 1)‖ * dirFrom c 0 (k + 1) ≤ t₁ / 10 + 2 / 5 * K := by
    rw [show e - 1 = e - 2 + 1 by omega, sum_range_succ']
    simp only [zero_add, h1, hd1]
    have hb : ∑ k ∈ range (e - 2), ‖pside c (k + 1 + 1)‖ * dirFrom c 0 (k + 1 + 1) ≤
        ∑ k ∈ range (e - 2), ‖pside c (k + 1 + 1)‖ * K :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hmono (by simp at hk; omega)) (norm_nonneg _)
    have hs2 : ∑ k ∈ range (e - 2), ‖pside c (k + 1 + 1)‖ = 2 / 5 := by
      rw [← hrest, sum_Ico_eq_sum_range]
      exact sum_congr rfl fun k _ => by rw [show k + 1 + 1 = 2 + k by omega]
    rw [← sum_mul, hs2] at hb
    linarith
  have hψ : t₁ / 2 + 3 * t₂ / 5 ≤ K - δ := by linarith
  -- suppose `s` is smaller
  by_contra hlt
  push Not at hlt
  set a := c (e - 1) - c e with ha
  set x := Z - c e with hx
  set y := c 0 - c e with hy
  set ℓ := ‖pside c (e - 1)‖ with hℓ
  have hℓ0 : 0 < ℓ := norm_pos_iff.2 (hd.pside_ne _)
  have hna : ‖a‖ = ℓ := by
    rw [ha, norm_sub_rev, hℓ, pside, show e - 1 + 1 = e by omega]
  have hx0 : 0 < ‖x‖ := by linarith
  -- the last side and the chord in the frame
  have hA : (starRingEnd ℂ) U * a = -((ℓ : ℂ) * cis K) := by
    have := hd.fr_chord (i := e - 1) (j := e - 1 + 1) (Nat.le_succ _)
    rw [Nat.Ico_succ_singleton, sum_singleton, show e - 1 + 1 = e by omega] at this
    rw [ha, show c (e - 1) - c e = -(c e - c (e - 1)) by ring, mul_neg, this]
  have hY : (starRingEnd ℂ) U * y = -((r : ℂ) * cis δ) := by
    rw [hy, show c 0 - c e = -(c e - c 0) by ring, mul_neg, hV]
  have hday : dot a y = ℓ * r * Real.cos (K - δ) := by
    rw [← dot_conj_mul U _ _ hU1, hA, hY]
    simp only [dot, cis, neg_re, neg_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero,
      Real.cos_sub]
    ring
  have hcay : cross a y = -(ℓ * r * Real.sin (K - δ)) := by
    rw [← cross_conj_mul U _ _ hU1, hA, hY]
    simp only [cross, cis, neg_re, neg_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero,
      Real.sin_sub]
    ring
  -- `Z` in the frame of the last side
  have hdax : dot a x = ‖x‖ * ℓ * Real.cos s := by
    rw [hcos, ← hna]
    have : dot x a = dot a x := by simp only [dot]; ring
    have ha0 : ‖a‖ ≠ 0 := by rw [hna]; exact hℓ0.ne'
    rw [← this]; field_simp
  have hcax0 : cross a x ≤ 0 := by
    have h := hZ (e - 1) (by omega)
    rw [show e - 1 + 1 = e by omega, orient_eq_cross] at h
    have : cross (c e - c (e - 1)) (Z - c (e - 1)) = -cross a x := by
      simp only [ha, hx, cross, Complex.sub_re, Complex.sub_im]; ring
    linarith
  have hcax : cross a x = -(‖x‖ * ℓ * Real.sin s) := by
    have hl := lagrange a x
    rw [hdax, hna] at hl
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hs0.le hsπ
    have hsq : cross a x ^ 2 = (‖x‖ * ℓ * Real.sin s) ^ 2 := by
      linear_combination hl - (‖x‖ * ℓ) ^ 2 * Real.sin_sq_add_cos_sq s
    have hp : 0 ≤ ‖x‖ * ℓ * Real.sin s := by positivity
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · linarith
    · exact h
  have hcyx : 0 < cross y x := by
    have hid := cross_by_angles a x y
    rw [hday, hcay, hdax, hcax, hna] at hid
    have hsin : 0 < Real.sin (K - δ - s) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have e : ℓ ^ 2 * cross y x = ℓ ^ 2 * (r * ‖x‖ * Real.sin (K - δ - s)) := by
      rw [hid, Real.sin_sub (K - δ) s, Real.sin_sub K δ, Real.cos_sub K δ]; ring
    have := mul_left_cancel₀ (by positivity : ℓ ^ 2 ≠ 0) e
    rw [this]; positivity
  -- the triangle fan
  obtain ⟨j, hje, hj⟩ := fan_far (P := c) (E := c e) (Z := Z) rfl hcyx hZ
  have hlt1 : ‖c j - c e‖ < 1 := by
    rw [norm_sub_rev]
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      have h20 : ‖c 2 - c 0‖ < 3 / 5 := by
        have := hd.fr_chord (show 0 ≤ 2 by omega)
        rw [show Ico 0 2 = {0, 1} by rfl, sum_pair (by norm_num), dirFrom_zero, hd1] at this
        rw [← norm_conj_mul U _ hU1, this, h0, h1]
        have hc : Real.cos t₁ < 1 := by
          have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (hd.turnAt_mem 0).2.le ht1
          rwa [Real.cos_zero] at this
        have hsq : ‖((1 / 2 : ℝ) : ℂ) * cis 0 + ((1 / 10 : ℝ) : ℂ) * cis t₁‖ ^ 2 < (3 / 5) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [cis, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, Real.cos_zero, Real.sin_zero]
          nlinarith [Real.sin_sq_add_cos_sq t₁]
        exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
      have he2 : ‖c e - c 2‖ ≤ 2 / 5 := by
        have := SampleData.arc_le (c := c) (show 2 ≤ e by omega); rwa [hrest] at this
      calc ‖c e - c 0‖ ≤ ‖c e - c 2‖ + ‖c 2 - c 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 1 := by linarith
    · have hle := SampleData.arc_le (c := c) (show j ≤ e by omega)
      have hsub : ∑ k ∈ Ico j e, ‖pside c k‖ ≤ ∑ k ∈ Ico 1 e, ‖pside c k‖ :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left hj0) fun _ _ _ => norm_nonneg _
      have h1e : ∑ k ∈ Ico 1 e, ‖pside c k‖ = 1 / 2 := by
        rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ 2 by norm_num) (show 2 ≤ e by omega), hrest,
          Nat.Ico_succ_singleton, sum_singleton, h1]; norm_num
      linarith
  linarith

end SampleData

end

end IdealPrime
