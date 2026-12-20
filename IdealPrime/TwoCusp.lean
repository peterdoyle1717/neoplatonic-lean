import IdealPrime.FlatCharts

/-!
# The two-cusp inequality (IdealPrime, the flat-edge theorem)

The planar core of "every flat supplied edge forces a separating triangle"
(`two-cusp-theorems-corrected.md`, equations (2) and (4) at `t = 0`): four unit vectors, two in each closed
half-plane, packed against the two cusps and against each other, with both chains of length at most 2, form the
rigid family `γ = α`, `β = δ = −α`. Proof by half-angle coordinates.
-/

namespace IdealPrime

/-- Half-angle coordinates of a unit vector in the closed upper half-plane. -/
theorem half_angle {a₁ a₂ : ℝ} (h : a₁ ^ 2 + a₂ ^ 2 = 1) (h₂ : 0 ≤ a₂) :
    ∃ m₁ m₂ : ℝ, 0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 1 + a₁ = 2 * m₁ ^ 2 ∧ 1 - a₁ = 2 * m₂ ^ 2 ∧ a₂ = 2 * m₁ * m₂ := by
  have h1 : 0 ≤ 1 + a₁ := by nlinarith [sq_nonneg (a₁ + 1), sq_nonneg a₂]
  have h2 : 0 ≤ 1 - a₁ := by nlinarith [sq_nonneg (a₁ - 1), sq_nonneg a₂]
  refine ⟨Real.sqrt ((1 + a₁) / 2), Real.sqrt ((1 - a₁) / 2), Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_, ?_, ?_⟩
  · rw [Real.sq_sqrt (by linarith)]; ring
  · rw [Real.sq_sqrt (by linarith)]; ring
  · rw [mul_assoc, ← Real.sqrt_mul (by linarith)]
    have : (1 + a₁) / 2 * ((1 - a₁) / 2) = (a₂ / 2) ^ 2 := by nlinarith
    rw [this, Real.sqrt_sq (by linarith)]; ring

theorem eq_of_sq_add_sq {a b c d : ℝ} (h : (a - b) ^ 2 + (c - d) ^ 2 = 0) : a = b ∧ c = d := by
  have h1 : (a - b) ^ 2 = 0 := by linarith [sq_nonneg (a - b), sq_nonneg (c - d)]
  have h2 : (c - d) ^ 2 = 0 := by linarith [sq_nonneg (a - b), sq_nonneg (c - d)]
  exact ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1), sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)⟩

/-- The polynomial core of the two-cusp lemma, in half-angle coordinates. -/
theorem two_cusp_core {m₁ m₂ n₁ n₂ p₁ p₂ r₁ r₂ : ℝ} (hm : m₁ ^ 2 + m₂ ^ 2 = 1) (hn : n₁ ^ 2 + n₂ ^ 2 = 1)
    (hp : p₁ ^ 2 + p₂ ^ 2 = 1) (hr : r₁ ^ 2 + r₂ ^ 2 = 1) (m1 : 1 / 2 ≤ m₁) (n1 : 1 / 2 ≤ n₁) (p1 : 1 / 2 ≤ p₁)
    (r1 : 1 / 2 ≤ r₁) (m2 : 0 ≤ m₂) (n2 : 0 ≤ n₂) (p2 : 0 ≤ p₂) (r2 : 0 ≤ r₂)
    (E1 : m₂ * n₂ ≤ m₁ * n₁) (E2 : p₂ * r₂ ≤ p₁ * r₁) (E3 : m₁ * p₁ ≤ m₂ * p₂) (E4 : n₁ * r₁ ≤ n₂ * r₂) :
    n₁ = m₂ ∧ n₂ = m₁ ∧ p₁ = m₂ ∧ p₂ = m₁ ∧ r₁ = m₁ ∧ r₂ = m₂ := by
  have hA : m₁ * n₁ * (p₁ * r₁) = m₂ * n₂ * (p₂ * r₂) := by
    have u : m₂ * n₂ * (p₂ * r₂) ≤ m₁ * n₁ * (p₁ * r₁) :=
      mul_le_mul E1 E2 (by positivity) (by nlinarith)
    have w : m₁ * p₁ * (n₁ * r₁) ≤ m₂ * p₂ * (n₂ * r₂) :=
      mul_le_mul E3 E4 (by nlinarith) (by positivity)
    have q1 : m₁ * n₁ * (p₁ * r₁) = m₁ * p₁ * (n₁ * r₁) := by ring
    have q2 : m₂ * n₂ * (p₂ * r₂) = m₂ * p₂ * (n₂ * r₂) := by ring
    linarith
  have pos : 0 < p₁ * r₁ := mul_pos (by linarith) (by linarith)
  have pos2 : 0 < n₁ * r₁ := mul_pos (by linarith) (by linarith)
  have pos3 : 0 < m₁ * p₁ := mul_pos (by linarith) (by linarith)
  have e1 : m₁ * n₁ = m₂ * n₂ := by
    by_contra hne
    have hlt : m₂ * n₂ < m₁ * n₁ := lt_of_le_of_ne E1 (Ne.symm hne)
    have a1 := mul_lt_mul_of_pos_right hlt pos
    have a2 := mul_le_mul_of_nonneg_left E2 (mul_nonneg m2 n2)
    linarith
  have hB : m₁ * p₁ * (n₁ * r₁) = m₂ * p₂ * (n₂ * r₂) := by linear_combination hA
  have e3 : m₁ * p₁ = m₂ * p₂ := by
    by_contra hne
    have hlt : m₁ * p₁ < m₂ * p₂ := lt_of_le_of_ne E3 hne
    have a1 := mul_lt_mul_of_pos_right hlt pos2
    have a2 := mul_le_mul_of_nonneg_left E4 (mul_nonneg m2 p2)
    linarith
  have e4 : n₁ * r₁ = n₂ * r₂ := by
    rw [e3] at hB
    have : m₂ * p₂ ≠ 0 := by rw [← e3]; exact pos3.ne'
    exact mul_left_cancel₀ this hB
  -- unit vectors orthogonal to a common one are equal up to sign; the signs are fixed by positivity
  have k1 : n₁ * m₂ + n₂ * m₁ = 1 := by
    have h : (n₁ * m₂ + n₂ * m₁) ^ 2 = 1 := by
      linear_combination (m₁ ^ 2 + m₂ ^ 2) * hn + hm - (n₁ * m₁ - n₂ * m₂) * e1
    exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h
  have k3 : p₁ * m₂ + p₂ * m₁ = 1 := by
    have h : (p₁ * m₂ + p₂ * m₁) ^ 2 = 1 := by
      linear_combination (m₁ ^ 2 + m₂ ^ 2) * hp + hm - (p₁ * m₁ - p₂ * m₂) * e3
    exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h
  have z1 : (n₁ - m₂) ^ 2 + (n₂ - m₁) ^ 2 = 0 := by linear_combination hn + hm - 2 * k1
  have z3 : (p₁ - m₂) ^ 2 + (p₂ - m₁) ^ 2 = 0 := by linear_combination hp + hm - 2 * k3
  obtain ⟨hn1, hn2⟩ := eq_of_sq_add_sq z1
  obtain ⟨hp1, hp2⟩ := eq_of_sq_add_sq z3
  rw [hn1, hn2] at e4
  have k4 : r₁ * m₁ + r₂ * m₂ = 1 := by
    have h : (r₁ * m₁ + r₂ * m₂) ^ 2 = 1 := by
      linear_combination (m₁ ^ 2 + m₂ ^ 2) * hr + hm - (r₁ * m₂ - r₂ * m₁) * e4
    exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h
  have z4 : (r₁ - m₁) ^ 2 + (r₂ - m₂) ^ 2 = 0 := by linear_combination hr + hm - 2 * k4
  obtain ⟨hr1, hr2⟩ := eq_of_sq_add_sq z4
  exact ⟨hn1, hn2, hp1, hp2, hr1, hr2⟩

/-- `|a + b + ab|² − 1` for `a = μ²`, `b = conj ν ²` (half-angle form of the hand proof's (6) at `t = 0`). -/
theorem id_cross (m₁ m₂ n₁ n₂ : ℝ) (hm : m₁ ^ 2 + m₂ ^ 2 = 1) (hn : n₁ ^ 2 + n₂ ^ 2 = 1) :
    ((m₁ ^ 2 - m₂ ^ 2) + (n₁ ^ 2 - n₂ ^ 2) + ((m₁ ^ 2 - m₂ ^ 2) * (n₁ ^ 2 - n₂ ^ 2) - 2 * m₁ * m₂ * (-2 * n₁ * n₂))) ^ 2 +
      (2 * m₁ * m₂ + (-2 * n₁ * n₂) + ((m₁ ^ 2 - m₂ ^ 2) * (-2 * n₁ * n₂) + 2 * m₁ * m₂ * (n₁ ^ 2 - n₂ ^ 2))) ^ 2 - 1 =
    8 * m₁ * n₁ * (m₁ * n₁ - m₂ * n₂) := by
  linear_combination ((n₁ ^ 2 + n₂ ^ 2 - 1) * ((n₁ ^ 2 + n₂ ^ 2 - 1) * (m₁ ^ 2 + m₂ ^ 2) - (n₁ ^ 2 + n₂ ^ 2) - 1) +
    4 * n₁ ^ 2 * (m₁ ^ 2 + m₂ ^ 2)) * hm + 4 * m₁ ^ 2 * (n₁ ^ 2 + n₂ ^ 2) * hn

/-- `|2 + a − c|² − 4` for `a = μ²`, `c = −conj π ²` (half-angle form of the hand proof's (2)). -/
theorem id_chain (m₁ m₂ p₁ p₂ : ℝ) (hm : m₁ ^ 2 + m₂ ^ 2 = 1) (hp : p₁ ^ 2 + p₂ ^ 2 = 1) :
    (2 + (m₁ ^ 2 - m₂ ^ 2) - (p₂ ^ 2 - p₁ ^ 2)) ^ 2 + (2 * m₁ * m₂ - 2 * p₁ * p₂) ^ 2 - 4 =
    4 * (m₁ * p₁ - m₂ * p₂) * (3 * m₁ * p₁ + m₂ * p₂) := by
  linear_combination ((m₁ ^ 2 + m₂ ^ 2) + 6 * (p₁ ^ 2 + p₂ ^ 2) - 3 - 8 * p₁ ^ 2) * hm +
    ((p₁ ^ 2 + p₂ ^ 2) + 3 - 8 * m₁ ^ 2) * hp

theorem norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := norm_sq_eq_re_im z

theorem one_le_norm_sq {z : ℂ} (h : 1 ≤ ‖z‖) : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
  rw [← norm_sq_re_im]; nlinarith [norm_nonneg z]

theorem half_ge {a m : ℝ} (hm : 0 ≤ m) (h : 1 + a = 2 * m ^ 2) (ha : -1 / 2 ≤ a) : 1 / 2 ≤ m := by
  nlinarith

theorem re_ge_of_pack {a b : ℝ} (hu : a ^ 2 + b ^ 2 = 1) (h : 1 ≤ (1 + a) ^ 2 + b ^ 2) : -1 / 2 ≤ a := by
  nlinarith

theorem re_le_of_pack {a b : ℝ} (hu : a ^ 2 + b ^ 2 = 1) (h : 1 ≤ (a - 1) ^ 2 + b ^ 2) : a ≤ 1 / 2 := by
  nlinarith

theorem le_of_cross {m₁ m₂ n₁ n₂ : ℝ} (M1 : 1 / 2 ≤ m₁) (N1 : 1 / 2 ≤ n₁)
    (h : 0 ≤ 8 * m₁ * n₁ * (m₁ * n₁ - m₂ * n₂)) : m₂ * n₂ ≤ m₁ * n₁ := by
  have : 0 < 8 * m₁ * n₁ := by positivity
  by_contra hc; push Not at hc
  nlinarith [mul_neg_of_pos_of_neg this (sub_neg.2 hc)]

theorem le_of_chain {m₁ m₂ p₁ p₂ : ℝ} (M1 : 1 / 2 ≤ m₁) (P1 : 1 / 2 ≤ p₁) (m2 : 0 ≤ m₂) (p2 : 0 ≤ p₂)
    (h : 4 * (m₁ * p₁ - m₂ * p₂) * (3 * m₁ * p₁ + m₂ * p₂) ≤ 0) : m₁ * p₁ ≤ m₂ * p₂ := by
  have : 0 < 3 * m₁ * p₁ + m₂ * p₂ := by nlinarith
  by_contra hc; push Not at hc
  nlinarith [mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) (sub_pos.2 hc)) this]

/-- **The two-cusp lemma** (the hand proof's (2) at both cusps and (4) at both ends, `t = 0`). In the chart at `v`
the polygon `Q_v` leaves `a = 1` along `α` and reaches `c = −1` along `γ`; in the chart at `b` (the inversion) `Q_b`
leaves `c = −1` along `δ` and reaches `a = 1` along `β`. Under the chain bounds, packing, and cross packing, all four
directions are determined by `α`. -/
theorem two_cusp {α β γ δ : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1) (hδ : ‖δ‖ = 1)
    (iα : 0 ≤ α.im) (iγ : 0 ≤ γ.im) (iβ : β.im ≤ 0) (iδ : δ.im ≤ 0)
    (pα : 1 ≤ ‖1 + α‖) (pγ : 1 ≤ ‖γ - 1‖) (pβ : 1 ≤ ‖1 + β‖) (pδ : 1 ≤ ‖δ - 1‖)
    (cv : ‖2 + α - γ‖ ≤ 2) (cb : ‖2 + β - δ‖ ≤ 2)
    (xa : 1 ≤ ‖α + β + α * β‖) (xc : 1 ≤ ‖γ * δ - γ - δ‖) : γ = α ∧ β = -α ∧ δ = -α := by
  have uα := unit_re_im hα
  have uβ := unit_re_im hβ
  have uγ := unit_re_im hγ
  have uδ := unit_re_im hδ
  obtain ⟨m₁, m₂, m1, m2, hm1, hm2, hm3⟩ := half_angle uα iα
  obtain ⟨n₁, n₂, n1, n2, hn1, hn2, hn3⟩ := half_angle (a₁ := β.re) (a₂ := -β.im) (by linear_combination uβ)
    (by linarith)
  obtain ⟨p₁, p₂, p1, p2, hp1, hp2, hp3⟩ := half_angle (a₁ := -γ.re) (a₂ := γ.im) (by linear_combination uγ) iγ
  obtain ⟨r₁, r₂, r1, r2, hr1, hr2, hr3⟩ := half_angle (a₁ := -δ.re) (a₂ := -δ.im) (by linear_combination uδ)
    (by linarith)
  have hm : m₁ ^ 2 + m₂ ^ 2 = 1 := by linarith
  have hn : n₁ ^ 2 + n₂ ^ 2 = 1 := by linarith
  have hp : p₁ ^ 2 + p₂ ^ 2 = 1 := by linarith
  have hr : r₁ ^ 2 + r₂ ^ 2 = 1 := by linarith
  have eα : α = ⟨m₁ ^ 2 - m₂ ^ 2, 2 * m₁ * m₂⟩ := Complex.ext (by simp; linarith) (by simp; linarith)
  have eβ : β = ⟨n₁ ^ 2 - n₂ ^ 2, -2 * n₁ * n₂⟩ := Complex.ext (by simp; linarith) (by simp; linarith)
  have eγ : γ = ⟨p₂ ^ 2 - p₁ ^ 2, 2 * p₁ * p₂⟩ := Complex.ext (by simp; linarith) (by simp; linarith)
  have eδ : δ = ⟨r₂ ^ 2 - r₁ ^ 2, -2 * r₁ * r₂⟩ := Complex.ext (by simp; linarith) (by simp; linarith)
  -- the packing bounds put every half-angle below `π/3`
  have qα := one_le_norm_sq pα
  have qβ := one_le_norm_sq pβ
  have qγ := one_le_norm_sq pγ
  have qδ := one_le_norm_sq pδ
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_add, sub_zero] at qα qβ qγ qδ
  have M1 : 1 / 2 ≤ m₁ := half_ge m1 hm1 (re_ge_of_pack uα qα)
  have N1 : 1 / 2 ≤ n₁ := half_ge n1 hn1 (re_ge_of_pack uβ qβ)
  have P1 : 1 / 2 ≤ p₁ := half_ge p1 hp1 (by linarith [re_le_of_pack uγ qγ])
  have R1 : 1 / 2 ≤ r₁ := half_ge r1 hr1 (by linarith [re_le_of_pack uδ qδ])
  -- the four inequalities
  have xa' := one_le_norm_sq xa
  have xc' := one_le_norm_sq xc
  have cv' : ‖2 + α - γ‖ ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) cv 2; norm_num at this; exact this
  have cb' : ‖2 + β - δ‖ ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) cb 2; norm_num at this; exact this
  rw [norm_sq_re_im] at cv' cb'
  rw [eα, eβ] at xa'
  rw [eγ, eδ] at xc'
  rw [eα, eγ] at cv'
  rw [eβ, eδ] at cb'
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat] at xa' xc' cv' cb'
  have I1 := id_cross m₁ m₂ n₁ n₂ hm hn
  have I2 := id_cross r₁ r₂ p₁ p₂ hr hp
  have I3 := id_chain m₁ m₂ p₁ p₂ hm hp
  have I4 := id_chain n₁ n₂ r₁ r₂ hn hr
  have E1 : m₂ * n₂ ≤ m₁ * n₁ := le_of_cross M1 N1 (by linarith)
  have E2' : r₂ * p₂ ≤ r₁ * p₁ := le_of_cross R1 P1 (by linarith)
  have E2 : p₂ * r₂ ≤ p₁ * r₁ := by linarith [mul_comm r₂ p₂, mul_comm r₁ p₁]
  have E3 : m₁ * p₁ ≤ m₂ * p₂ := le_of_chain M1 P1 m2 p2 (by linarith)
  have E4 : n₁ * r₁ ≤ n₂ * r₂ := le_of_chain N1 R1 n2 r2 (by linarith)
  obtain ⟨a1, a2, b1, b2, c1, c2⟩ := two_cusp_core hm hn hp hr M1 N1 P1 R1 m2 n2 p2 r2 E1 E2 E3 E4
  rw [eα, eβ, eγ, eδ, a1, a2, b1, b2, c1, c2]
  refine ⟨?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp <;> ring

end IdealPrime

