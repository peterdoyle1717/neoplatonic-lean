import IdealPrime.RowWindow

/-!
# A quadrilateral at a long cap has a small half-bend

Second proof, nw3000 §1. At a head `x` whose cap (length `3`, long first side `h ≥ 5/2`) is followed by a face
`(1, 1, 2)` with apex `x` (a corner of length `2` from the cap end `V` to the unit neighbour `W`), let `Z` be the
other apex of the quadrilateral: `λ(V, Z) = λ(W, Z) = 1`. Write `b = λ(x, Z)`. In the cusp chart at `x`, in the frame
of the long side, `|Z − V| = |Z − W| = 1/b`, so `Z = (V + W)/2 − i t e` with `e = (V − W)/2`, `t² = 1/b² − 1`; the sign
is fixed because `Z`, like every vertex, lies in the cusp polygon. The arm bounds at the dropped marks `1, 2` give
`q (1 + t²) ≤ |Z − j|²`, and `quad_q_le` turns `t ≥ 1/4` into `q ≤ 13/25`. So `t < 1/4`, `17 b² > 16`.
-/

namespace IdealPrime

open Complex Finset FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn
open scoped Real

noncomputable section

/-- The window of the other apex, `Z = M − i t e`. -/
theorem quad_window {t e₁ e₂ x y M₁ M₂ : ℝ} (hx : x = M₁ + t * e₂) (hy : y = M₂ - t * e₁) (ht0 : 0 ≤ t)
    (ht1 : t < 1) (he₂a : -1 / 2 ≤ e₂) (he₂b : e₂ ≤ 1 / 4) (he₁ : 4 / 5 < e₁) (hM₁ : 1 ≤ M₁) (hM₁' : M₁ ≤ 2)
    (hM₂ : M₂ ≤ 3 / 4) : 1 / 2 < x ∧ x < 5 / 2 ∧ y ≤ 3 / 4 - 4 / 5 * t := by
  have a := mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ e₂ + 1 / 2)
  have b := mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ 1 / 4 - e₂)
  have c := mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ e₁ - 4 / 5)
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- §1 in coordinates: `V = (v₁, v₂)` the cap end, `W = (w₁, w₂)` the far unit neighbour, `Z = (x, y)` the other
apex, in the frame with the tail at `0` and the long side `[0, h]` real. -/
theorem quad_plane {h v₁ v₂ w₁ w₂ x y b q : ℝ} (hh : 5 / 2 ≤ h) (hh3 : h ≤ 3)
    (hV : (v₁ - h) ^ 2 + v₂ ^ 2 ≤ (3 - h) ^ 2) (hv₂ : 0 ≤ v₂) (hw₂ : 0 ≤ w₂) (hW : w₁ ^ 2 + w₂ ^ 2 ≤ 1)
    (hWh : (w₁ - h) ^ 2 + w₂ ^ 2 ≤ (5 - h) ^ 2) (hVW : (v₁ - w₁) ^ 2 + (v₂ - w₂) ^ 2 = 4)
    (hZV : ((x - v₁) ^ 2 + (y - v₂) ^ 2) * b ^ 2 = 1) (hZW : ((x - w₁) ^ 2 + (y - w₂) ^ 2) * b ^ 2 = 1)
    (hcr : 0 ≤ (w₁ - v₁) * (y - v₂) - (w₂ - v₂) * (x - v₁)) (hy : 0 ≤ y) (hb : 0 < b) (hqb : q ≤ b ^ 2)
    (hq : 543 / 1000 < q) (h1 : q ≤ b ^ 2 * ((x - 1) ^ 2 + y ^ 2)) (h2 : q ≤ b ^ 2 * ((x - 2) ^ 2 + y ^ 2)) :
    16 < 17 * b ^ 2 := by
  -- the ends
  have hvh := abs_le_of_sq_le_sq' (show (v₁ - h) ^ 2 ≤ (3 - h) ^ 2 by linarith [sq_nonneg v₂]) (by linarith)
  have h3h : (3 - h) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hv₂s : v₂ ^ 2 ≤ (1 / 2) ^ 2 := by linarith [sq_nonneg (v₁ - h)]
  have hv₂' : v₂ ≤ 1 / 2 := (abs_le_of_sq_le_sq' hv₂s (by norm_num)).2
  have hv₁ : 2 ≤ v₁ := by linarith [hvh.1]
  have hv₁' : v₁ ≤ 3 := by linarith [hvh.2]
  have hw₁h : 0 ≤ 2 * h * w₁ := by nlinarith [sq_nonneg w₁, sq_nonneg w₂]
  have hw₁ : 0 ≤ w₁ := (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 2 * h)).1 hw₁h
  have hw₁' : w₁ ≤ 1 :=
    (abs_le_of_sq_le_sq' (show w₁ ^ 2 ≤ 1 ^ 2 by linarith [sq_nonneg w₂]) (by norm_num)).2
  have hw₂' : w₂ ≤ 1 :=
    (abs_le_of_sq_le_sq' (show w₂ ^ 2 ≤ 1 ^ 2 by linarith [sq_nonneg w₁]) (by norm_num)).2
  -- the half-chord `e` and the offset `D` of `Z` from the midpoint
  obtain ⟨e₁, he₁⟩ : ∃ e, e = (v₁ - w₁) / 2 := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e, e = (v₂ - w₂) / 2 := ⟨_, rfl⟩
  obtain ⟨D₁, hD₁⟩ : ∃ D, D = x - (v₁ + w₁) / 2 := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂⟩ : ∃ D, D = y - (v₂ + w₂) / 2 := ⟨_, rfl⟩
  have he : e₁ ^ 2 + e₂ ^ 2 = 1 := by rw [he₁, he₂]; linear_combination hVW / 4
  have hE : (x - v₁) ^ 2 + (y - v₂) ^ 2 = (x - w₁) ^ 2 + (y - w₂) ^ 2 :=
    mul_right_cancel₀ (pow_ne_zero 2 hb.ne') (hZV.trans hZW.symm)
  have hdot : D₁ * e₁ + D₂ * e₂ = 0 := by rw [hD₁, hD₂, he₁, he₂]; linear_combination (-1 / 4) * hE
  obtain ⟨t, ht⟩ : ∃ t, t = -(e₁ * D₂ - e₂ * D₁) := ⟨_, rfl⟩
  have hx : D₁ = t * e₂ := by rw [ht]; linear_combination e₁ * hdot - D₁ * he
  have hy' : D₂ = -t * e₁ := by rw [ht]; linear_combination e₂ * hdot - D₂ * he
  have ht0 : 0 ≤ t := by
    have : (w₁ - v₁) * (y - v₂) - (w₂ - v₂) * (x - v₁) = 2 * t := by
      rw [ht, hD₁, hD₂, he₁, he₂]; ring
    linarith
  have hZV' : (t ^ 2 + 1) * b ^ 2 = 1 := by
    have : (x - v₁) ^ 2 + (y - v₂) ^ 2 = t ^ 2 + 1 := by
      have e1 : x - v₁ = D₁ - e₁ := by rw [hD₁, he₁]; ring
      have e2 : y - v₂ = D₂ - e₂ := by rw [hD₂, he₂]; ring
      rw [e1, e2, hx, hy']; linear_combination (t ^ 2 + 1) * he
    rw [← this]; exact hZV
  have hb2 : 1 / 2 < b ^ 2 := by linarith
  have ht1 : t < 1 := by
    have e : (t ^ 2 - 1) * b ^ 2 = 1 - 2 * b ^ 2 := by linear_combination hZV'
    have : (t ^ 2 - 1) * b ^ 2 < 0 * b ^ 2 := by rw [e]; linarith
    have := lt_of_mul_lt_mul_right this (sq_nonneg b)
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith : t ^ 2 < 1 ^ 2)
  have he₂a : -1 / 2 ≤ e₂ := by rw [he₂]; linarith
  have he₂b : e₂ ≤ 1 / 4 := by rw [he₂]; linarith
  have he₁0 : 1 / 2 ≤ e₁ := by rw [he₁]; linarith
  have he₂s : e₂ ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have he₁' : 4 / 5 < e₁ :=
    lt_of_pow_lt_pow_left₀ 2 (by linarith) (by linarith : (4 / 5 : ℝ) ^ 2 < e₁ ^ 2)
  by_contra hc
  push Not at hc
  have ht4 : 1 / 4 ≤ t := by
    have : (1 / 4 : ℝ) ^ 2 ≤ t ^ 2 := by
      by_contra h; push Not at h
      have : (t ^ 2 + 1) * b ^ 2 < 17 / 16 * b ^ 2 := mul_lt_mul_of_pos_right (by linarith) (by linarith)
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero ht0 this
  have hxe : x = (v₁ + w₁) / 2 + t * e₂ := by linarith
  have hye : y = (v₂ + w₂) / 2 - t * e₁ := by linarith
  have hq1 : q * (1 + t ^ 2) ≤ (x - 1) ^ 2 + y ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 + t ^ 2)
    have e : b ^ 2 * ((x - 1) ^ 2 + y ^ 2) * (1 + t ^ 2) = (x - 1) ^ 2 + y ^ 2 := by
      linear_combination ((x - 1) ^ 2 + y ^ 2) * hZV'
    linarith
  have hq2 : q * (1 + t ^ 2) ≤ (x - 2) ^ 2 + y ^ 2 := by
    have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1 + t ^ 2)
    have e : b ^ 2 * ((x - 2) ^ 2 + y ^ 2) * (1 + t ^ 2) = (x - 2) ^ 2 + y ^ 2 := by
      linear_combination ((x - 2) ^ 2 + y ^ 2) * hZV'
    linarith
  obtain ⟨hx1, hx2, hy2⟩ := quad_window hxe hye ht0 ht1 he₂a he₂b he₁' (by linarith) (by linarith) (by linarith)
  have := quad_q_le hx1 hx2 hy hy2 ht4 hq1 hq2
  linarith

namespace SampleData

variable {c : ℕ → ℂ} {κ : ℕ → ℤ} {n M : ℕ} (hd : SampleData c κ n M)
include hd

/-- **§1 in the corner polygon.** -/
theorem small_quad_poly {m : ℕ} {q b : ℝ} {z : ℂ} (hmn : m + 2 ≤ n) (hh : 5 / 2 ≤ ‖pside c 0‖)
    (hcap : ∑ k ∈ range (m + 1), ‖pside c k‖ = 3) (htwo : ‖pside c (m + 1)‖ = 2)
    (hrest : ∑ k ∈ Ico (m + 2) n, ‖pside c k‖ ≤ 1)
    (hz0 : 0 ≤ cross (c 1 - c 0) (z - c 0)) (hzm : 0 ≤ cross (c (m + 2) - c (m + 1)) (z - c (m + 1)))
    (hb : 0 < b) (hzV : ‖z - c (m + 1)‖ ^ 2 * b ^ 2 = 1) (hzW : ‖z - c (m + 2)‖ ^ 2 * b ^ 2 = 1)
    (hqb : q ≤ b ^ 2) (hq : 543 / 1000 < q)
    (h1 : q ≤ b ^ 2 * ‖c 0 + pside c 0 / (‖pside c 0‖ : ℂ) - z‖ ^ 2)
    (h2 : q ≤ b ^ 2 * ‖c 0 + 2 * (pside c 0 / (‖pside c 0‖ : ℂ)) - z‖ ^ 2) :
    16 < 17 * b ^ 2 := by
  set h := ‖pside c 0‖ with hhd
  set U := pside c 0 / (h : ℂ) with hU
  have hU1 : ‖U‖ = 1 := hd.unit_side
  have hh0 : (h : ℂ) ≠ 0 := by rw [hhd]; exact_mod_cast norm_ne_zero_iff.2 (hd.pside_ne 0)
  have huu : (starRingEnd ℂ) U * U = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hU1]; simp
  set ρ : ℂ → ℂ := fun p => (starRingEnd ℂ) U * (p - c 0) with hρ
  have hH : ρ (c 1) = (h : ℂ) := by
    have e : c 1 - c 0 = U * h := by rw [hU, div_mul_cancel₀ _ hh0]; rfl
    simp only [hρ, e, ← mul_assoc, huu, one_mul]
  have hnorm : ∀ p p', ‖ρ p - ρ p'‖ = ‖p - p'‖ := fun p p' => by
    rw [show ρ p - ρ p' = (starRingEnd ℂ) U * (p - p') by simp only [hρ]; ring, norm_conj_mul U _ hU1]
  have hcross : ∀ a p p', cross (ρ p - ρ a) (ρ p' - ρ a) = cross (p - a) (p' - a) := fun a p p' => by
    rw [show ρ p - ρ a = (starRingEnd ℂ) U * (p - a) by simp only [hρ]; ring,
      show ρ p' - ρ a = (starRingEnd ℂ) U * (p' - a) by simp only [hρ]; ring, cross_conj_mul _ _ _ hU1]
  have hρ0 : ρ (c 0) = 0 := by simp [hρ]
  set V := ρ (c (m + 1)) with hV
  set W := ρ (c (m + 2)) with hW
  set Z := ρ z with hZ
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hcr0 : ∀ p, cross (c 1 - c 0) (p - c 0) = h * (ρ p).im := fun p => by
    rw [← hcross, hH, hρ0, sub_zero, sub_zero]; simp [cross]
  -- lengths along the polygon
  have hs1 : ∑ k ∈ Ico 1 (m + 1), ‖pside c k‖ = 3 - h := by
    have e := sum_Ico_consecutive (fun k => ‖pside c k‖) (Nat.zero_le 1) (show 1 ≤ m + 1 by omega)
    rw [← range_eq_Ico, hcap, sum_range_one] at e
    linarith
  have hs2 : ∑ k ∈ Ico 1 (m + 2), ‖pside c k‖ = 5 - h := by
    rw [sum_Ico_succ_top (show 1 ≤ m + 1 by omega), hs1, htwo]; ring
  have hh3 : h ≤ 3 := by
    have : 0 ≤ ∑ k ∈ Ico 1 (m + 1), ‖pside c k‖ := sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hVh : ‖V - h‖ ≤ 3 - h := by
    rw [← hH, hnorm, ← hs1]; exact SampleData.arc_le (c := c) (by omega)
  have hWh : ‖W - h‖ ≤ 5 - h := by
    rw [← hH, hnorm, ← hs2]; exact SampleData.arc_le (c := c) (by omega)
  have hW1 : ‖W‖ ≤ 1 := by
    have hcn : c n = c 0 := by simpa using hd.cper 0
    rw [show W = ρ (c (m + 2)) - ρ (c 0) by rw [hρ0, sub_zero], hnorm, ← hcn, norm_sub_rev]
    exact (SampleData.arc_le (c := c) hmn).trans hrest
  have hVW : ‖V - W‖ = 2 := by rw [hnorm, norm_sub_rev]; exact htwo
  have hv2 : 0 ≤ V.im := by
    have := hd.cv 0 (m + 1)
    rw [show orient (c 0) (c (0 + 1)) (c (m + 1)) = cross (c 1 - c 0) (c (m + 1) - c 0) by rfl, hcr0] at this
    exact (mul_nonneg_iff_of_pos_left (by linarith)).1 this
  have hw2 : 0 ≤ W.im := by
    have := hd.cv 0 (m + 2)
    rw [show orient (c 0) (c (0 + 1)) (c (m + 2)) = cross (c 1 - c 0) (c (m + 2) - c 0) by rfl, hcr0] at this
    exact (mul_nonneg_iff_of_pos_left (by linarith)).1 this
  have hy0 : 0 ≤ Z.im := by
    rw [hcr0] at hz0; exact (mul_nonneg_iff_of_pos_left (by linarith)).1 hz0
  have hmk : ∀ j : ℝ, ‖c 0 + (j : ℂ) * U - z‖ = ‖(j : ℂ) - Z‖ := fun j => by
    rw [← norm_neg, show -(c 0 + (j : ℂ) * U - z) = z - (c 0 + (j : ℂ) * U) by ring, ← hnorm,
      show ρ (c 0 + (j : ℂ) * U) = j by simp only [hρ]; rw [add_sub_cancel_left, mul_left_comm, huu, mul_one],
      norm_sub_rev]
  have h1' := hmk 1
  have h2' := hmk 2
  rw [Complex.ofReal_one, one_mul] at h1'
  push_cast at h2'
  rw [h1', hsq] at h1
  rw [h2', hsq] at h2
  rw [← hnorm, hsq] at hzV hzW
  rw [← hcross] at hzm
  simp only [cross, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero] at h1 h2 hzV hzW hzm
  have hVh' := pow_le_pow_left₀ (norm_nonneg _) hVh 2
  have hWh' := pow_le_pow_left₀ (norm_nonneg _) hWh 2
  rw [hsq] at hVh' hWh'
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hVh' hWh'
  have hW1' : W.re ^ 2 + W.im ^ 2 ≤ 1 := by
    rw [← hsq]; exact pow_le_one₀ (norm_nonneg W) hW1
  have hVW' : (V.re - W.re) ^ 2 + (V.im - W.im) ^ 2 = 4 := by
    have := congrArg (· ^ 2) hVW; simp only at this; rw [hsq] at this
    simp only [Complex.sub_re, Complex.sub_im] at this; linarith
  exact quad_plane hh hh3 hVh' hv2 hw2 hW1' hWh' hVW' hzV hzW (by linarith [hzm]) hy0 hb hqb hq
    (by rw [show (Z.re - 1) ^ 2 = (1 - Z.re) ^ 2 by ring]; simpa using h1)
    (by rw [show (Z.re - 2) ^ 2 = (2 - Z.re) ^ 2 by ring]; simpa using h2)

end SampleData

section Net

variable {N : Net} {R : RivinWitness N}

/-- **§1 at a head** (nw3000 §1, nw2970). A head at `x` (tail at `0`, first drop `≥ 5/2`, cap end at `−3`) followed
by a face `(1, 1, 2)` with apex `x` (next unit spoke at `−5`), and a vertex `z` at lambda length `1` from both ends of
that face's edge `2`, other than the dropped marks `1, 2`: then `17 λ(x, z)² > 16`. -/
theorem small_quad (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hM : N.maxDeg ≤ 6) {q : ℝ}
    (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 543 / 1000 < q)
    (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (h0 : fanB F₀ Y₀ 0 = 0)
    (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) {m : ℕ} (hcap : fanB F₀ Y₀ (m + 1) = -3)
    (hfive : fanB F₀ Y₀ (m + 2) = -5) {z : Fin N.V} (hzx : z ≠ F₀.labs.1)
    (hzV : -mink (R.vec (ell F₀ (m + 1))) (R.vec z) = 1) (hzW : -mink (R.vec (ell F₀ (m + 2))) (R.vec z) = 1)
    (hz1 : N.linkIter F₀.labs.1 (R.lab Y₀) 1 ≠ z) (hz2 : N.linkIter F₀.labs.1 (R.lab Y₀) 2 ≠ z) :
    16 < 17 * -mink (R.vec F₀.labs.1) (R.vec z) := by
  set X := F₀.labs.1 with hXdef
  set d := N.deg X with hddef
  have hvx : ell F₀ 0 ≠ X := (ell_ne_x F₀ 0).symm
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hvx
  obtain ⟨g, hd, hside, -, -, hcont, harm⟩ := cusp_from hN hP hF F₀ Y₀ rfl hXY (by rw [h0])
  set c : ℕ → ℂ := fun j => cpt F₀ e₁ e₂ j - g with hc
  have hcj : ∀ j, c j = chart (R.vec X) e₁ e₂ (R.vec (ell F₀ j)) - g := fun j => rfl
  have hsd : ∀ i, ‖pside c i‖ = fanB F₀ Y₀ i - fanB F₀ Y₀ (i + 1) := fun i => by
    show ‖(cpt F₀ e₁ e₂ (i + 1) - g) - (cpt F₀ e₁ e₂ i - g)‖ = _
    rw [sub_sub_sub_cancel_right, hside i, fanB_drop F₀ hXY i]
  have hper := fanB_period F₀ hXY 0
  rw [zero_add, h0] at hper
  have hdeg : (d : ℝ) ≤ 6 := by exact_mod_cast (deg_le_maxDeg _).trans hM
  have hdeg5 : (5 : ℝ) ≤ d := by exact_mod_cast head_deg hN hP F₀ hXY h0 hlong
  have hanti := (strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)).antitone
  have hmn : m + 2 ≤ nper R X := by
    by_contra hc
    push Not at hc
    have := (strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)) hc
    rw [hper, hfive] at this; linarith
  have hh : 5 / 2 ≤ ‖pside c 0‖ := by rw [hsd]; exact hlong
  have hcap' : ∑ k ∈ range (m + 1), ‖pside c k‖ = 3 := by
    rw [range_eq_Ico, sum_congr rfl fun k _ => hsd k, sum_Ico_drop _ (Nat.zero_le _), h0, hcap]; norm_num
  have htwo : ‖pside c (m + 1)‖ = 2 := by rw [hsd, hcap, hfive]; norm_num
  have hrest : ∑ k ∈ Ico (m + 2) (nper R X), ‖pside c k‖ ≤ 1 := by
    rw [sum_congr rfl fun k _ => hsd k, sum_Ico_drop _ hmn, hfive, hper]; linarith
  -- the site of `z`
  set zc := chart (R.vec X) e₁ e₂ (R.vec z) - g with hzc
  have hκ := kposD_eq F₀ hXY
  have hρ : (0 : ℝ) < rhoF F₀ := by exact_mod_cast rhoF_pos F₀ hXY
  have hκ0 : ∀ i, 0 ≤ kposD F₀ Y₀ i := fun i => by
    have : (0 : ℝ) ≤ kposD F₀ Y₀ i := by
      rw [hκ]; have := hanti (Nat.zero_le i); rw [h0] at this; nlinarith
    exact_mod_cast this
  have hz0 := hd.left_side (hcont z hzx) (hκ0 0)
  have hzm := hd.left_side (hcont z hzx) (hκ0 (m + 1))
  rw [zero_add] at hz0
  have hzX : 0 < ht (R.vec X) (R.vec z) := ht_pos R hzx
  set b := Real.sqrt (ht (R.vec X) (R.vec z)) with hb
  have hb2 : b ^ 2 = ht (R.vec X) (R.vec z) := Real.sq_sqrt hzX.le
  have hb0 : 0 < b := Real.sqrt_pos.2 hzX
  have hunit : ∀ j : ℕ, ∀ k : ℤ, fanB F₀ Y₀ j = -k → ht (R.vec X) (R.vec (ell F₀ j)) = 1 :=
    fun j k h => ht_unit F₀ hXY h
  have hdist : ∀ j : ℕ, ∀ k : ℤ, fanB F₀ Y₀ j = -k → -mink (R.vec (ell F₀ j)) (R.vec z) = 1 →
      ‖zc - c j‖ ^ 2 * b ^ 2 = 1 := fun j k h hj => by
    rw [hzc, hcj, sub_sub_sub_cancel_right,
      chart_dist_sq hF (R.null _) (R.null _) hzX (ht_pos R (ell_ne_x F₀ j).symm), hunit j k h, mink_comm, hj,
      hb2, mul_one]
    field_simp
  have hzV' := hdist (m + 1) 3 (by rw [hcap]; norm_num) hzV
  have hzW' := hdist (m + 2) 5 (by rw [hfive]; norm_num) hzW
  have hqb : q ≤ b ^ 2 := by rw [hb2]; exact hmin _ _ hzx
  -- the dropped marks `1, 2` on the long side
  set U := pside c 0 / (‖pside c 0‖ : ℂ) with hU
  have hmark : ∀ j : ℕ, (j : ℝ) ≤ ‖pside c 0‖ →
      sample c (kposD F₀ Y₀) (rhoF F₀ * j) = c 0 + (j : ℂ) * U := by
    intro j hj
    have k0 : (kposD F₀ Y₀ 0 : ℝ) = 0 := by rw [hκ, h0, mul_zero]
    have k1 : (kposD F₀ Y₀ 1 : ℝ) = rhoF F₀ * ‖pside c 0‖ := by
      rw [hκ, hsd 0, h0]; ring
    rw [hd.sample_eq 0 _ (by exact_mod_cast (show (kposD F₀ Y₀ 0 : ℝ) ≤ ((rhoF F₀ * j : ℕ) : ℤ) by
        rw [k0]; push_cast; positivity))
      (by exact_mod_cast (show (((rhoF F₀ * j : ℕ) : ℤ) : ℝ) ≤ kposD F₀ Y₀ (0 + 1) by
        rw [zero_add, k1]; push_cast; exact mul_le_mul_of_nonneg_left hj hρ.le))]
    have hn0 : (‖pside c 0‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 (hd.pside_ne 0)
    have htp : tpar (kposD F₀ Y₀) 0 ((rhoF F₀ * j : ℕ) : ℤ) = j / ‖pside c 0‖ := by
      simp only [tpar]; push_cast; rw [k0, k1]; field_simp; ring
    rw [onSide, htp, hU]
    simp only [pside, zero_add]
    push_cast; ring
  have hA : ∀ j : ℕ, (j : ℝ) ≤ ‖pside c 0‖ → N.linkIter X (R.lab Y₀) j ≠ z →
      q ≤ b ^ 2 * ‖c 0 + (j : ℂ) * U - zc‖ ^ 2 := fun j hj hjz => by
    have := harm j z hzx
    rw [hmark j hj, ← hb2] at this
    exact (hmin _ _ hjz).trans this
  have h1 := hA 1 (by push_cast; linarith) hz1
  have h2 := hA 2 (by push_cast; linarith) hz2
  rw [Nat.cast_one, one_mul] at h1
  push_cast at h2
  have := hd.small_quad_poly hmn hh hcap' htwo hrest hz0 hzm hb0 hzV' hzW' hqb hq h1 h2
  rw [hb2, ht, mink_comm] at this
  exact this

end Net

end

end IdealPrime
