import IdealPrime.Fold
import IdealPrime.Polygon

/-!
# The cusp chart at a vertex

Step 3c, part 1 (G1 spec `notes/g1-specs/2026-11-05-idealprime-cusp.md`). A null vector `ℓ` (the decoration of a
vertex `x`) is put at infinity with its horosphere at height one: a frame `(ℓ, m, e₁, e₂)` and the chart
`v ↦ (⟨v,e₁⟩, ⟨v,e₂⟩) / ht v`, `ht v = -⟨v, ℓ⟩`. Then `-⟨v, w⟩ = ht v ht w ‖chart v - chart w‖²` for null `v, w`
(the hand proofs' `|z_a - z_b|² = L_ab² h_a h_b`), `det4 ℓ a b c` has the sign of `orient` of the chart points, and
the chart at the other end `m` is the inversion `u ↦ ū / (q |u|²)`.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Matrix

/-- A cusp frame at the null vector `ℓ`: `m` null with `⟨ℓ, m⟩ = -1`, and `e₁, e₂` orthogonal to both with
`⟨eᵢ, eⱼ⟩ = δᵢⱼ / 2`, positively oriented. -/
structure CuspFrame (ℓ m e₁ e₂ : Fin 4 → ℝ) : Prop where
  ll : mink ℓ ℓ = 0
  mm : mink m m = 0
  lm : mink ℓ m = -1
  l1 : mink ℓ e₁ = 0
  l2 : mink ℓ e₂ = 0
  m1 : mink m e₁ = 0
  m2 : mink m e₂ = 0
  e11 : mink e₁ e₁ = 1 / 2
  e22 : mink e₂ e₂ = 1 / 2
  e12 : mink e₁ e₂ = 0
  pos : 0 < det4 ℓ m e₁ e₂

/-- Height `-⟨v, ℓ⟩`: the squared lambda length from the decoration `ℓ` (`1/h` in the hand proofs). -/
def ht (ℓ v : Fin 4 → ℝ) : ℝ := -mink v ℓ

/-- The chart point of `v`, with `ℓ` at infinity. -/
noncomputable def chart (ℓ e₁ e₂ v : Fin 4 → ℝ) : ℂ := ⟨mink v e₁ / ht ℓ v, mink v e₂ / ht ℓ v⟩

theorem mink_add_l (x y z : Fin 4 → ℝ) : mink (x + y) z = mink x z + mink y z := by simp only [mink, Pi.add_apply]; ring

theorem mink_smul_l (c : ℝ) (x y : Fin 4 → ℝ) : mink (c • x) y = c * mink x y := by
  simp only [mink, Pi.smul_apply, smul_eq_mul]; ring

theorem mink_neg_r (x y : Fin 4 → ℝ) : mink x (-y) = -mink x y := by simp only [mink, Pi.neg_apply]; ring

theorem mink_neg_l (x y : Fin 4 → ℝ) : mink (-x) y = -mink x y := by simp only [mink, Pi.neg_apply]; ring

/-- A Gram determinant whose first row is that of `ℓ` against a frame. -/
theorem det4_gram_row (p1 p2 p3 q1 q2 q3 r1 r2 r3 s1 s2 s3 : ℝ) :
    det4 ![0, -1, 0, 0] ![p1, s1, p2, p3] ![q1, s2, q2, q3] ![r1, s3, r2, r3] =
      p1 * (q2 * r3 - q3 * r2) - p2 * (q1 * r3 - q3 * r1) + p3 * (q1 * r2 - q2 * r1) := by
  simp [det4_eq]

theorem det4_z1 (b c d : Fin 4 → ℝ) : det4 ![0, 0, 0, 0] b c d = 0 := by simp [det4_eq]
theorem det4_z2 (a c d : Fin 4 → ℝ) : det4 a ![0, 0, 0, 0] c d = 0 := by simp [det4_eq]
theorem det4_z3 (a b d : Fin 4 → ℝ) : det4 a b ![0, 0, 0, 0] d = 0 := by simp [det4_eq]
theorem det4_z4 (a b c : Fin 4 → ℝ) : det4 a b c ![0, 0, 0, 0] = 0 := by simp [det4_eq]

variable {ℓ m e₁ e₂ : Fin 4 → ℝ}

/-- Orthogonal to the frame means zero. -/
theorem CuspFrame.eq_zero (hF : CuspFrame ℓ m e₁ e₂) {r : Fin 4 → ℝ} (h0 : mink r ℓ = 0) (h1 : mink r m = 0)
    (h2 : mink r e₁ = 0) (h3 : mink r e₂ = 0) : r = 0 := by
  have hD := hF.pos.ne'
  have k1 : det4 r m e₁ e₂ = 0 := by
    have h := gram_det r m e₁ e₂ ℓ m e₁ e₂
    rw [h0, h1, h2, h3] at h
    rw [det4_z1, neg_zero] at h
    rcases mul_eq_zero.1 (h : det4 r m e₁ e₂ * det4 ℓ m e₁ e₂ = 0) with h | h
    · exact h
    · exact absurd h hD
  have k2 : det4 ℓ r e₁ e₂ = 0 := by
    have h := gram_det ℓ r e₁ e₂ ℓ m e₁ e₂
    rw [h0, h1, h2, h3] at h
    rw [det4_z2, neg_zero] at h
    rcases mul_eq_zero.1 (h : det4 ℓ r e₁ e₂ * det4 ℓ m e₁ e₂ = 0) with h | h
    · exact h
    · exact absurd h hD
  have k3 : det4 ℓ m r e₂ = 0 := by
    have h := gram_det ℓ m r e₂ ℓ m e₁ e₂
    rw [h0, h1, h2, h3] at h
    rw [det4_z3, neg_zero] at h
    rcases mul_eq_zero.1 (h : det4 ℓ m r e₂ * det4 ℓ m e₁ e₂ = 0) with h | h
    · exact h
    · exact absurd h hD
  have k4 : det4 ℓ m e₁ r = 0 := by
    have h := gram_det ℓ m e₁ r ℓ m e₁ e₂
    rw [h0, h1, h2, h3] at h
    rw [det4_z4, neg_zero] at h
    rcases mul_eq_zero.1 (h : det4 ℓ m e₁ r * det4 ℓ m e₁ e₂ = 0) with h | h
    · exact h
    · exact absurd h hD
  apply eq_zero_of_mink
  intro p
  have h := cramer ℓ m e₁ e₂ r p
  rw [k1, k2, k3, k4] at h
  rcases mul_eq_zero.1 (by rw [h]; ring : det4 ℓ m e₁ e₂ * mink p r = 0) with h | h
  · exact absurd h hD
  · exact h

/-- Coordinates in the frame. -/
theorem CuspFrame.decomp (hF : CuspFrame ℓ m e₁ e₂) (v : Fin 4 → ℝ) :
    v = (-mink v m) • ℓ + (-mink v ℓ) • m + (2 * mink v e₁) • e₁ + (2 * mink v e₂) • e₂ := by
  have hz := hF.eq_zero (r := v - ((-mink v m) • ℓ + (-mink v ℓ) • m + (2 * mink v e₁) • e₁ + (2 * mink v e₂) • e₂))
  have ll := hF.ll; have mm := hF.mm; have lm := hF.lm; have l1 := hF.l1; have l2 := hF.l2
  have m1 := hF.m1; have m2 := hF.m2; have e11 := hF.e11; have e22 := hF.e22; have e12 := hF.e12
  have ml : mink m ℓ = -1 := by rw [mink_comm]; exact lm
  have e1l : mink e₁ ℓ = 0 := by rw [mink_comm]; exact l1
  have e2l : mink e₂ ℓ = 0 := by rw [mink_comm]; exact l2
  have e1m : mink e₁ m = 0 := by rw [mink_comm]; exact m1
  have e2m : mink e₂ m = 0 := by rw [mink_comm]; exact m2
  have e21 : mink e₂ e₁ = 0 := by rw [mink_comm]; exact e12
  have hs : ∀ p, mink (v - ((-mink v m) • ℓ + (-mink v ℓ) • m + (2 * mink v e₁) • e₁ + (2 * mink v e₂) • e₂)) p =
      mink v p - ((-mink v m) * mink ℓ p + (-mink v ℓ) * mink m p + (2 * mink v e₁) * mink e₁ p +
        (2 * mink v e₂) * mink e₂ p) := fun p => by
    simp only [mink, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have := hz (by rw [hs, ll, ml, e1l, e2l]; ring) (by rw [hs, lm, mm, e1m, e2m]; ring)
    (by rw [hs, l1, m1, e11, e21]; ring) (by rw [hs, l2, m2, e12, e22]; ring)
  exact (sub_eq_zero.1 this)

/-- The Minkowski product in frame coordinates. -/
theorem CuspFrame.mink_eq (hF : CuspFrame ℓ m e₁ e₂) (v w : Fin 4 → ℝ) :
    mink v w = -(mink v m * mink w ℓ + mink w m * mink v ℓ) + 2 * (mink v e₁ * mink w e₁ + mink v e₂ * mink w e₂) := by
  conv_lhs => rw [hF.decomp v]
  simp only [mink_add_l, mink_smul_l]
  rw [mink_comm ℓ w, mink_comm m w, mink_comm e₁ w, mink_comm e₂ w]; ring

theorem chart_re {ℓ e₁ e₂ v : Fin 4 → ℝ} (hv : ht ℓ v ≠ 0) : mink v e₁ = ht ℓ v * (chart ℓ e₁ e₂ v).re := by
  simp only [chart]; field_simp

theorem chart_im {ℓ e₁ e₂ v : Fin 4 → ℝ} (hv : ht ℓ v ≠ 0) : mink v e₂ = ht ℓ v * (chart ℓ e₁ e₂ v).im := by
  simp only [chart]; field_simp

/-- For null `v`, the product with `m` from the chart. -/
theorem CuspFrame.mink_m (hF : CuspFrame ℓ m e₁ e₂) {v : Fin 4 → ℝ} (hv0 : mink v v = 0) (hv : ht ℓ v ≠ 0) :
    mink v m = -ht ℓ v * ((chart ℓ e₁ e₂ v).re ^ 2 + (chart ℓ e₁ e₂ v).im ^ 2) := by
  have ev := hF.mink_eq v v
  have hl : mink v ℓ = -ht ℓ v := by simp [ht]
  rw [chart_re (e₁ := e₁) (e₂ := e₂) hv, chart_im (e₁ := e₁) (e₂ := e₂) hv, hl, hv0] at ev
  have : ht ℓ v * (2 * (mink v m + ht ℓ v * ((chart ℓ e₁ e₂ v).re ^ 2 + (chart ℓ e₁ e₂ v).im ^ 2))) = 0 := by
    linear_combination -ev
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hv
  · linarith

/-- **The chart distance** (two-cusp theorems, eq. (1)). -/
theorem CuspFrame.neg_mink_chart (hF : CuspFrame ℓ m e₁ e₂) {v w : Fin 4 → ℝ} (hv0 : mink v v = 0)
    (hw0 : mink w w = 0) (hv : ht ℓ v ≠ 0) (hw : ht ℓ w ≠ 0) :
    -mink v w = ht ℓ v * ht ℓ w * ‖chart ℓ e₁ e₂ v - chart ℓ e₁ e₂ w‖ ^ 2 := by
  have e := hF.mink_eq v w
  have hvl : mink v ℓ = -ht ℓ v := by simp [ht]
  have hwl : mink w ℓ = -ht ℓ w := by simp [ht]
  rw [hF.mink_m hv0 hv, hF.mink_m hw0 hw, hvl, hwl, chart_re (e₁ := e₁) (e₂ := e₂) hv, chart_im (e₁ := e₁) (e₂ := e₂) hv, chart_re (e₁ := e₁) (e₂ := e₂) hw, chart_im (e₁ := e₁) (e₂ := e₂) hw] at e
  rw [e, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring

/-- **Orientation in the chart.** -/
theorem CuspFrame.det4_chart (hF : CuspFrame ℓ m e₁ e₂) {a b c : Fin 4 → ℝ} (ha : ht ℓ a ≠ 0) (hb : ht ℓ b ≠ 0)
    (hc : ht ℓ c ≠ 0) :
    det4 ℓ a b c * det4 ℓ m e₁ e₂ =
      ht ℓ a * ht ℓ b * ht ℓ c * orient (chart ℓ e₁ e₂ a) (chart ℓ e₁ e₂ b) (chart ℓ e₁ e₂ c) := by
  have hal : mink a ℓ = -ht ℓ a := by simp [ht]
  have hbl : mink b ℓ = -ht ℓ b := by simp [ht]
  have hcl : mink c ℓ = -ht ℓ c := by simp [ht]
  rw [gram_det, hF.ll, hF.lm, hF.l1, hF.l2, hal, hbl, hcl, chart_re (e₁ := e₁) (e₂ := e₂) ha, chart_im (e₁ := e₁) (e₂ := e₂) ha, chart_re (e₁ := e₁) (e₂ := e₂) hb, chart_im (e₁ := e₁) (e₂ := e₂) hb,
    chart_re (e₁ := e₁) (e₂ := e₂) hc, chart_im (e₁ := e₁) (e₂ := e₂) hc]
  rw [det4_gram_row]
  simp only [orient, Complex.sub_re, Complex.sub_im]
  ring

theorem CuspFrame.ht_m (hF : CuspFrame ℓ m e₁ e₂) : ht ℓ m = 1 := by
  simp only [ht]; rw [mink_comm, hF.lm]; norm_num

theorem CuspFrame.chart_m (hF : CuspFrame ℓ m e₁ e₂) : chart ℓ e₁ e₂ m = 0 := by
  simp only [chart, hF.m1, hF.m2, zero_div]; rfl

/-- The frame at the other end: decoration `q • m`. -/
theorem CuspFrame.swap (hF : CuspFrame ℓ m e₁ e₂) {q : ℝ} (hq : 0 < q) :
    CuspFrame (q • m) (q⁻¹ • ℓ) e₁ (-e₂) := by
  have hq0 := hq.ne'
  have hD : det4 (q • m) (q⁻¹ • ℓ) e₁ (-e₂) = (q * q⁻¹) * det4 ℓ m e₁ e₂ := by
    simp only [det4_eq, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  have ml : mink m ℓ = -1 := by rw [mink_comm]; exact hF.lm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hD, mul_inv_cancel₀ hq0, one_mul]; exact hF.pos⟩ <;>
    simp only [mink_smul_l, mink_smul_right, mink_neg_r, mink_neg_l, hF.ll, hF.mm, ml, hF.l1, hF.l2,
      hF.m1, hF.m2, hF.e11, hF.e22, hF.e12] <;> field_simp <;> ring

/-- **The change of chart** (Lemma A step 4): at the other end the chart is `u ↦ ū / (q |u|²)`. -/
theorem CuspFrame.chart_swap (hF : CuspFrame ℓ m e₁ e₂) {q : ℝ} (hq : 0 < q) {v : Fin 4 → ℝ} (hv0 : mink v v = 0)
    (hv : ht ℓ v ≠ 0) (hu : chart ℓ e₁ e₂ v ≠ 0) :
    chart (q • m) e₁ (-e₂) v = inv (starRingEnd ℂ (chart ℓ e₁ e₂ v)) / (q : ℂ) := by
  have hm := hF.mink_m hv0 hv
  have h1 := chart_re (e₁ := e₁) (e₂ := e₂) hv
  have h2 := chart_im (e₁ := e₁) (e₂ := e₂) hv
  set u := chart ℓ e₁ e₂ v
  have hn : u.re ^ 2 + u.im ^ 2 ≠ 0 := by
    intro h0; apply hu
    apply Complex.ext <;> simp <;> nlinarith [sq_nonneg u.re, sq_nonneg u.im]
  have hht : ht (q • m) v = q * ht ℓ v * (u.re ^ 2 + u.im ^ 2) := by
    simp only [ht, mink_smul_right]; rw [hm]; simp only [ht]; ring
  have hq0 := hq.ne'
  apply Complex.ext
  · simp only [chart, hht, inv, Complex.conj_re, Complex.div_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.norm_conj, Complex.sq_norm, Complex.normSq_apply]
    rw [h1]; field_simp; ring
  · simp only [chart, hht, inv, Complex.conj_im, Complex.div_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.norm_conj, Complex.sq_norm, Complex.normSq_apply,
      mink_neg_r]
    rw [h2]; field_simp; ring

/-- A nonzero vector orthogonal to a null pair `ℓ, m` with `⟨ℓ, m⟩ = -1` is spacelike. -/
theorem spacelike {ℓ m w : Fin 4 → ℝ} (hl : mink ℓ ℓ = 0) (hlm : mink ℓ m = -1) (h1 : mink w ℓ = 0)
    (h2 : mink w m = 0) (hw : w ≠ 0) : 0 < mink w w := by
  by_contra hneg
  push Not at hneg
  apply hw
  simp only [mink] at hl hlm h1 h2 hneg
  have hl3 : ℓ 3 ≠ 0 := by
    intro h0
    rw [h0] at hl
    have a0 : ℓ 0 = 0 := by nlinarith [sq_nonneg (ℓ 0), sq_nonneg (ℓ 1), sq_nonneg (ℓ 2)]
    have a1 : ℓ 1 = 0 := by nlinarith [sq_nonneg (ℓ 0), sq_nonneg (ℓ 1), sq_nonneg (ℓ 2)]
    have a2 : ℓ 2 = 0 := by nlinarith [sq_nonneg (ℓ 0), sq_nonneg (ℓ 1), sq_nonneg (ℓ 2)]
    rw [a0, a1, a2, h0] at hlm; linarith
  have lag : (w 0 * ℓ 1 - w 1 * ℓ 0) ^ 2 + (w 0 * ℓ 2 - w 2 * ℓ 0) ^ 2 + (w 1 * ℓ 2 - w 2 * ℓ 1) ^ 2 =
      (w 0 * w 0 + w 1 * w 1 + w 2 * w 2 - w 3 * w 3) * ℓ 3 ^ 2 := by
    linear_combination (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * hl -
      (w 0 * ℓ 0 + w 1 * ℓ 1 + w 2 * ℓ 2 + w 3 * ℓ 3) * h1
  have hr : (w 0 * w 0 + w 1 * w 1 + w 2 * w 2 - w 3 * w 3) * ℓ 3 ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  rw [← lag] at hr
  have c01 : w 0 * ℓ 1 - w 1 * ℓ 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 <|
    le_antisymm (by linarith [sq_nonneg (w 0 * ℓ 2 - w 2 * ℓ 0), sq_nonneg (w 1 * ℓ 2 - w 2 * ℓ 1)]) (sq_nonneg _)
  have c02 : w 0 * ℓ 2 - w 2 * ℓ 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 <|
    le_antisymm (by linarith [sq_nonneg (w 0 * ℓ 1 - w 1 * ℓ 0), sq_nonneg (w 1 * ℓ 2 - w 2 * ℓ 1)]) (sq_nonneg _)
  have c12 : w 1 * ℓ 2 - w 2 * ℓ 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 <|
    le_antisymm (by linarith [sq_nonneg (w 0 * ℓ 1 - w 1 * ℓ 0), sq_nonneg (w 0 * ℓ 2 - w 2 * ℓ 0)]) (sq_nonneg _)
  have d0 : w 0 * ℓ 3 - ℓ 0 * w 3 = 0 := by
    have : ℓ 3 * (w 0 * ℓ 3 - ℓ 0 * w 3) = 0 := by
      linear_combination (-w 0) * hl + ℓ 0 * h1 + ℓ 1 * c01 + ℓ 2 * c02
    exact (mul_eq_zero.1 this).resolve_left hl3
  have d1 : w 1 * ℓ 3 - ℓ 1 * w 3 = 0 := by
    have : ℓ 3 * (w 1 * ℓ 3 - ℓ 1 * w 3) = 0 := by
      linear_combination (-w 1) * hl + ℓ 1 * h1 - ℓ 0 * c01 + ℓ 2 * c12
    exact (mul_eq_zero.1 this).resolve_left hl3
  have d2 : w 2 * ℓ 3 - ℓ 2 * w 3 = 0 := by
    have : ℓ 3 * (w 2 * ℓ 3 - ℓ 2 * w 3) = 0 := by
      linear_combination (-w 2) * hl + ℓ 2 * h1 - ℓ 0 * c02 - ℓ 1 * c12
    exact (mul_eq_zero.1 this).resolve_left hl3
  have w3 : w 3 = 0 := by
    linear_combination -ℓ 3 * h2 + m 0 * d0 + m 1 * d1 + m 2 * d2 + w 3 * hlm
  rw [w3, mul_zero, sub_zero] at d0 d1 d2
  have w0 := (mul_eq_zero.1 d0).resolve_right hl3
  have w1 := (mul_eq_zero.1 d1).resolve_right hl3
  have w2 := (mul_eq_zero.1 d2).resolve_right hl3
  funext i; fin_cases i <;> simp [w0, w1, w2, w3]

/-- Four vectors in the span of two have zero determinant. -/
theorem det4_span2 (ℓ m : Fin 4 → ℝ) (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) :
    det4 (a₁ • ℓ + b₁ • m) (a₂ • ℓ + b₂ • m) (a₃ • ℓ + b₃ • m) (a₄ • ℓ + b₄ • m) = 0 := by
  simp only [det4_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Cusp frames exist.** -/
theorem exists_frame {ℓ m : Fin 4 → ℝ} (hl : mink ℓ ℓ = 0) (hm : mink m m = 0) (hlm : mink ℓ m = -1) :
    ∃ e₁ e₂, CuspFrame ℓ m e₁ e₂ := by
  have ml : mink m ℓ = -1 := by rw [mink_comm]; exact hlm
  set proj : (Fin 4 → ℝ) → Fin 4 → ℝ := fun f => f + mink f m • ℓ + mink f ℓ • m
  have pl : ∀ f, mink (proj f) ℓ = 0 := fun f => by
    simp only [proj, mink_add_l, mink_smul_l, hl, ml]; ring
  have pm : ∀ f, mink (proj f) m = 0 := fun f => by
    simp only [proj, mink_add_l, mink_smul_l, hm, hlm]; ring
  have span : ∀ f, proj f = 0 → f = (-mink f m) • ℓ + (-mink f ℓ) • m := fun f h => by
    funext i
    have := congrFun h i
    simp only [proj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    linarith
  obtain ⟨f, hf⟩ : ∃ f, proj f ≠ 0 := by
    by_contra hall
    push Not at hall
    have h := det4_span2 ℓ m (-mink ![1, 0, 0, 0] m) (-mink ![1, 0, 0, 0] ℓ) (-mink ![0, 1, 0, 0] m)
      (-mink ![0, 1, 0, 0] ℓ) (-mink ![0, 0, 1, 0] m) (-mink ![0, 0, 1, 0] ℓ) (-mink ![0, 0, 0, 1] m)
      (-mink ![0, 0, 0, 1] ℓ)
    rw [← span _ (hall _), ← span _ (hall _), ← span _ (hall _), ← span _ (hall _)] at h
    simp [det4_eq] at h
  have hpos := spacelike hl hlm (pl f) (pm f) hf
  set p := proj f
  set k := Real.sqrt (2 * mink p p)
  have hk : 0 < k := Real.sqrt_pos.2 (by linarith)
  have hk2 : k ^ 2 = 2 * mink p p := Real.sq_sqrt (by linarith)
  set e₁ := k⁻¹ • p
  have l1 : mink ℓ e₁ = 0 := by simp only [e₁, mink_smul_right]; rw [mink_comm, pl f, mul_zero]
  have m1 : mink m e₁ = 0 := by simp only [e₁, mink_smul_right]; rw [mink_comm, pm f, mul_zero]
  have e11 : mink e₁ e₁ = 1 / 2 := by
    simp only [e₁, mink_smul_right, mink_smul_l]; field_simp; linarith
  set n := normal ℓ m e₁
  have nn : mink n n = 1 / 2 := by
    simp only [n]; rw [mink_normal_self, hl, hm, hlm, l1, m1, e11]; ring
  refine ⟨e₁, n, hl, hm, hlm, l1, ?_, m1, ?_, e11, nn, ?_, ?_⟩
  · rw [mink_comm, mink_normal]; simp [det4_eq]; ring
  · rw [mink_comm, mink_normal]; simp [det4_eq]; ring
  · rw [mink_comm, mink_normal]; simp [det4_eq]; ring
  · have : det4 ℓ m e₁ n = mink n n := (mink_normal ℓ m e₁ n).symm
    rw [this, nn]; norm_num

/-! ## Bridge lemmas (G1 fixes 2 and 4) -/

theorem ht_smul (ℓ v : Fin 4 → ℝ) (c : ℝ) : ht ℓ (c • v) = c * ht ℓ v := by
  simp only [ht, mink_smul_l]; ring

theorem chart_smul (ℓ e₁ e₂ v : Fin 4 → ℝ) {c : ℝ} (hc : c ≠ 0) : chart ℓ e₁ e₂ (c • v) = chart ℓ e₁ e₂ v := by
  simp only [chart, ht_smul, mink_smul_l]
  apply Complex.ext <;> simp only <;> rw [mul_div_mul_left _ _ hc]

/-- A null vector from its height and chart point. -/
theorem CuspFrame.null_decomp (hF : CuspFrame ℓ m e₁ e₂) {v : Fin 4 → ℝ} (hv0 : mink v v = 0) (hv : ht ℓ v ≠ 0) :
    v = ht ℓ v • (((chart ℓ e₁ e₂ v).re ^ 2 + (chart ℓ e₁ e₂ v).im ^ 2) • ℓ + m +
      (2 * (chart ℓ e₁ e₂ v).re) • e₁ + (2 * (chart ℓ e₁ e₂ v).im) • e₂) := by
  conv_lhs => rw [hF.decomp v]
  rw [hF.mink_m hv0 hv, chart_re (e₁ := e₁) (e₂ := e₂) hv, chart_im (e₁ := e₁) (e₂ := e₂) hv]
  have hl : mink v ℓ = -ht ℓ v := by simp [ht]
  rw [hl]
  simp only [smul_add, smul_smul]
  congr 1; congr 1; congr 1
  · congr 1; ring
  · congr 1; ring
  · congr 1; ring
  · congr 1; ring

/-- The height at the other end. -/
theorem CuspFrame.ht_swap (hF : CuspFrame ℓ m e₁ e₂) {v : Fin 4 → ℝ} (hv0 : mink v v = 0) (hv : ht ℓ v ≠ 0)
    (q : ℝ) : ht (q • m) v = q * ht ℓ v * ((chart ℓ e₁ e₂ v).re ^ 2 + (chart ℓ e₁ e₂ v).im ^ 2) := by
  simp only [ht, mink_smul_right]; rw [hF.mink_m hv0 hv]; simp only [ht]; ring

/-- With positive heights, the support sign is the chart orientation. -/
theorem CuspFrame.det4_nonneg_iff (hF : CuspFrame ℓ m e₁ e₂) {a b c : Fin 4 → ℝ} (ha : 0 < ht ℓ a)
    (hb : 0 < ht ℓ b) (hc : 0 < ht ℓ c) :
    0 ≤ det4 ℓ a b c ↔ 0 ≤ orient (chart ℓ e₁ e₂ a) (chart ℓ e₁ e₂ b) (chart ℓ e₁ e₂ c) := by
  have h := hF.det4_chart ha.ne' hb.ne' hc.ne'
  have hD := hF.pos
  have hh : 0 < ht ℓ a * ht ℓ b * ht ℓ c := by positivity
  constructor
  · intro h0
    by_contra hn; push Not at hn
    have : ht ℓ a * ht ℓ b * ht ℓ c * orient (chart ℓ e₁ e₂ a) (chart ℓ e₁ e₂ b) (chart ℓ e₁ e₂ c) < 0 :=
      mul_neg_of_pos_of_neg hh hn
    nlinarith
  · intro h0
    by_contra hn; push Not at hn
    have : det4 ℓ a b c * det4 ℓ m e₁ e₂ < 0 := mul_neg_of_neg_of_pos hn hD
    nlinarith [mul_nonneg hh.le h0]

/-- Strict version. -/
theorem CuspFrame.det4_pos_iff (hF : CuspFrame ℓ m e₁ e₂) {a b c : Fin 4 → ℝ} (ha : 0 < ht ℓ a)
    (hb : 0 < ht ℓ b) (hc : 0 < ht ℓ c) :
    0 < det4 ℓ a b c ↔ 0 < orient (chart ℓ e₁ e₂ a) (chart ℓ e₁ e₂ b) (chart ℓ e₁ e₂ c) := by
  have h := hF.det4_chart ha.ne' hb.ne' hc.ne'
  have hD := hF.pos
  have hh : 0 < ht ℓ a * ht ℓ b * ht ℓ c := by positivity
  constructor
  · intro h0
    have : 0 < ht ℓ a * ht ℓ b * ht ℓ c * orient (chart ℓ e₁ e₂ a) (chart ℓ e₁ e₂ b) (chart ℓ e₁ e₂ c) := by
      rw [← h]; positivity
    exact pos_of_mul_pos_right this hh.le
  · intro h0
    have : 0 < det4 ℓ a b c * det4 ℓ m e₁ e₂ := by rw [h]; positivity
    exact pos_of_mul_pos_left this hD.le

end IdealPrime
