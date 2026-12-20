import FixedSep.DiscreteExp

/-!
# Validation tests for Lemma P (blueprint E2)

Controls of the G1 spec `notes/g1-specs/2026-10-17-fixedsep-discrete-exp.md` §3 (revised after the
audit): those of `Lattice.lean`, and those of Lemma P itself in `DiscreteExp.lean` (closeness in
items 8 and 9, locality of uniqueness in item 7, and a non-vacuity control for items 8–10).

Positive controls: `Net.angle` is `rowAngle`; the star of the origin; the zero row is flat
(independently of item 3); the lattice vector `3 + 5ω` (`ℓ = 7`, `‖A_E‖ = κ`, the slope of `E` is
normal to `c`); the exact solution for `nc = 0`, `2 ≤ mc`. Negative controls each satisfy every
hypothesis of the theorem they test but one, and fail its conclusion: a half winding (periodicity),
`A = 1, B = 0` (chord = product-length angles needs `ModulusEq`), `A = B = 0` (it needs
`0 < sinhSq (A/2)`); for `c = 102`, `A = B = 2 log 2` (item 8 needs closeness to `E`), `A' = 1, B' = 0`
against Lemma P's pair (item 9 needs closeness to `P`), and `(A, B + 2πi)` (item 7's uniqueness is
local).
-/

set_option autoImplicit false

namespace FixedSep.DiscreteExpTests

open FixedSep Complex

open scoped Real

noncomputable section

/-! ## Positive controls -/

/-- `Net.angle` is `rowAngle`, definitionally. -/
example (N : Net) (q : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    N.angle q f j = rowAngle q f j := rfl

/-- The star of the origin: six pairs, each with corner `(0, 0)`, on six distinct faces. -/
example : (latStar (0, 0)).length = 6 := rfl

example : ∀ p ∈ latStar (0, 0), corner p.1 p.2 = (0, 0) := by decide

example : ((latStar (0, 0)).map Prod.fst).Nodup := by decide

/-- The zero row: every angle is `π/3` (`triAngle_one`). -/
theorem rowAngle_rowX_zero (F : LatFace) (j : Fin 3) : rowAngle (rowX 0 0) F j = π / 3 := by
  simp only [rowAngle, rowX, Complex.zero_re, mul_zero, add_zero, zero_div, Real.exp_zero]
  exact triAngle_one

/-- The zero row is flat, independently of item 3. -/
example (v : ℤ × ℤ) : latExcess (rowX 0 0) v = 0 := by
  simp only [latExcess, starSum, latStar, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, rowAngle_rowX_zero]
  ring

/-- The lattice vector `c = 3 + 5ω` has `ℓ = 7`. -/
theorem norm_latPt_three_five : ‖latPt 3 5‖ = 7 := by
  have h : ‖latPt 3 5‖ ^ 2 = 7 ^ 2 := by
    rw [norm_latPt_sq]
    norm_num
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h

theorem latPt_three_five_ne_zero : latPt 3 5 ≠ 0 := by
  intro h
  have := norm_latPt_three_five
  rw [h, norm_zero] at this
  norm_num at this

example : ‖expE 3 5 1‖ = kappaOf 3 5 := norm_expE (Or.inl rfl)

example : ‖expE 3 5 (-1)‖ = 2 * π / 7 := by
  rw [norm_expE (Or.inr rfl), kappaOf, ellOf, norm_latPt_three_five]

example : ‖(starRingEnd ℂ) (expE 3 5 1) / 2‖ = π / 7 := by
  rw [norm_conj_expE_half (Or.inl rfl), ellOf, norm_latPt_three_five]

example : dotC ((starRingEnd ℂ) (expE 3 5 (-1)) / 2) (latPt 3 5) = 0 :=
  dotC_conj_expE_half latPt_three_five_ne_zero _

example : slopeG (expE 3 5 1) (ω * expE 3 5 1) = (starRingEnd ℂ) (expE 3 5 1) / 2 :=
  slopeG_omega_mul _

/-- The radicand of the closed form for `nc = 0`. -/
def closedR (mc : ℤ) : ℝ := Real.sin (π / mc) ^ 2 - Real.sin (π / (2 * mc)) ^ 2

theorem closedR_nonneg {mc : ℤ} (h : 2 ≤ mc) : 0 ≤ closedR mc := by
  have hm : (2 : ℝ) ≤ mc := by exact_mod_cast h
  have hm0 : (0 : ℝ) < mc := by linarith
  have hpi := Real.pi_pos
  have h1 : 0 ≤ π / (2 * mc) := by positivity
  have h2 : π / (2 * mc) ≤ π / mc := div_le_div_of_nonneg_left hpi.le hm0 (by linarith)
  have h3 : π / mc ≤ π / 2 := div_le_div_of_nonneg_left hpi.le two_pos hm
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h3 h2
  have hs0 : 0 ≤ Real.sin (π / (2 * mc)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith)
  unfold closedR
  nlinarith

/-- The exact solution for `c = mc` (`nc = 0`): `A = 2πi/mc`, `B = −2 arsinh √R + iπ/mc`. -/
def closedA (mc : ℤ) : ℂ := ⟨0, 2 * π / mc⟩

def closedB (mc : ℤ) : ℂ := ⟨-2 * Real.arsinh √(closedR mc), π / mc⟩

theorem closed_closing {mc : ℤ} (h : 2 ≤ mc) :
    (mc : ℂ) * closedA mc + ((0 : ℤ) : ℂ) * closedB mc = 2 * π * I * (1 : ℝ) := by
  have hm : (mc : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ mc := by exact_mod_cast h
    positivity
  apply Complex.ext
  · simp [closedA]
  · simp [closedA]
    field_simp

theorem closed_modulusEq {mc : ℤ} (h : 2 ≤ mc) : ModulusEq (closedA mc) (closedB mc) := by
  have hR := closedR_nonneg h
  have hm : (mc : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ mc := by exact_mod_cast h
    positivity
  have hs : Real.sinh (-Real.arsinh √(closedR mc)) ^ 2 = closedR mc := by
    rw [Real.sinh_neg, neg_sq, Real.sinh_arsinh, Real.sq_sqrt hR]
  have hsA : sinhSq (closedA mc / 2) = Real.sin (π / mc) ^ 2 := by
    simp only [sinhSq, closedA, Complex.div_ofNat_re, Complex.div_ofNat_im, zero_div,
      Real.sinh_zero]
    rw [show 2 * π / (mc : ℝ) / 2 = π / mc by ring]
    ring
  have hsB : sinhSq (closedB mc / 2) = Real.sin (π / mc) ^ 2 := by
    simp only [sinhSq, closedB, Complex.div_ofNat_re, Complex.div_ofNat_im]
    rw [show -2 * Real.arsinh √(closedR mc) / 2 = -Real.arsinh √(closedR mc) by ring, hs,
      show π / (mc : ℝ) / 2 = π / (2 * mc) by field_simp]
    unfold closedR
    ring
  have hsC : sinhSq ((closedB mc - closedA mc) / 2) = Real.sin (π / mc) ^ 2 := by
    simp only [sinhSq, closedA, closedB, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.sub_re, Complex.sub_im]
    rw [show (-2 * Real.arsinh √(closedR mc) - 0) / 2 = -Real.arsinh √(closedR mc) by ring, hs,
      show (π / (mc : ℝ) - 2 * π / mc) / 2 = -(π / (2 * mc)) by field_simp; ring, Real.sin_neg,
      neg_sq]
    unfold closedR
    ring
  exact ⟨hsA.trans hsB.symm, hsB.trans hsC.symm⟩

/-! ## Negative controls -/

/-- Periodicity needs an integral winding (`ε = ±1` in Lemma P): `mc = 1, nc = 0, A = πi, B = 0`
has `mc A + nc B = 2πi · (1/2)`, and the exponential changes under the period. -/
example : ((1 : ℤ) : ℂ) * (π * I) + ((0 : ℤ) : ℂ) * 0 = 2 * π * I * (1 / 2 : ℝ) := by
  push_cast
  ring

theorem ctrl_half_winding : devX (π * I) 0 ((0, 0) + (1, 0)) = -1 ∧ devX (π * I) 0 (0, 0) = 1 := by
  constructor
  · simp [devX, Complex.exp_pi_mul_I]
  · simp [devX]

example : devX (π * I) 0 ((0, 0) + (1, 0)) ≠ devX (π * I) 0 (0, 0) := by
  rw [ctrl_half_winding.1, ctrl_half_winding.2]
  norm_num

/-- Chord = product-length angles needs `ModulusEq`: `A = 1, B = 0` has `0 < sinhSq (A/2)` but not
`ModulusEq`; on `downFace 0 0` the chord angle at corner 2 is `0` (two corners coincide) while the
product-length angle is positive. -/
theorem ctrl_one_zero_pos : 0 < sinhSq ((1 : ℂ) / 2) := by
  simp only [sinhSq, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
    zero_div, Real.sin_zero]
  have : 0 < Real.sinh (1 / 2) := Real.sinh_pos_iff.2 (by norm_num)
  positivity

theorem ctrl_one_zero_not_modulusEq : ¬ ModulusEq 1 0 := by
  intro h
  have h1 := h.1
  rw [zero_div] at h1
  have h0 : sinhSq 0 = 0 := by simp [sinhSq]
  rw [h0] at h1
  exact ctrl_one_zero_pos.ne' h1

theorem ctrl_one_zero_chord : chordAngle (devX 1 0) (downFace 0 0) 2 = 0 := by
  show triAngle ‖devX 1 0 (0 + 1, 0) - devX 1 0 (0 + 1, 0 + 1)‖
    ‖devX 1 0 (0 + 1, 0 + 1) - devX 1 0 (0, 0 + 1)‖ ‖devX 1 0 (0, 0 + 1) - devX 1 0 (0 + 1, 0)‖ = 0
  have e : devX 1 0 (0 + 1, 0) = devX 1 0 (0 + 1, 0 + 1) := by simp [devX]
  rw [e, sub_self, norm_zero, norm_sub_rev (devX 1 0 (0, 0 + 1))]
  have hb : ‖devX 1 0 (0 + 1, 0 + 1) - devX 1 0 (0, 0 + 1)‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    intro h
    have h' := congrArg norm h
    rw [norm_devX, norm_devX] at h'
    have := Real.exp_injective h'
    simp [rowX] at this
  rw [triAngle]
  rw [show (‖devX 1 0 (0 + 1, 0 + 1) - devX 1 0 (0, 0 + 1)‖ ^ 2 +
      ‖devX 1 0 (0 + 1, 0 + 1) - devX 1 0 (0, 0 + 1)‖ ^ 2 - 0 ^ 2) /
      (2 * ‖devX 1 0 (0 + 1, 0 + 1) - devX 1 0 (0, 0 + 1)‖ *
        ‖devX 1 0 (0 + 1, 0 + 1) - devX 1 0 (0, 0 + 1)‖) = 1 by field_simp; ring]
  exact Real.arccos_one

theorem ctrl_one_zero_row : 0 < rowAngle (rowX 1 0) (downFace 0 0) 2 := by
  show 0 < triAngle (Real.exp (rowX 1 0 (0 + 1, 0) + rowX 1 0 (0 + 1, 0 + 1)))
    (Real.exp (rowX 1 0 (0 + 1, 0 + 1) + rowX 1 0 (0, 0 + 1)))
    (Real.exp (rowX 1 0 (0, 0 + 1) + rowX 1 0 (0 + 1, 0)))
  have e : rowX 1 0 (0 + 1, 0 + 1) + rowX 1 0 (0, 0 + 1) =
      rowX 1 0 (0, 0 + 1) + rowX 1 0 (0 + 1, 0) := by
    simp [rowX]
  rw [e, triAngle, Real.arccos_pos, div_lt_one (by positivity)]
  nlinarith [Real.exp_pos (rowX 1 0 (0 + 1, 0) + rowX 1 0 (0 + 1, 0 + 1))]

/-- Item 5 needs `0 < sinhSq (A/2)`: `A = B = 0` satisfies `ModulusEq`, and every chord vanishes, so
the chord angle is `arccos 0 = π/2`, not the product-length angle `π/3`. -/
theorem ctrl_zero_modulusEq : ModulusEq 0 0 := by
  refine ⟨rfl, ?_⟩
  simp

theorem ctrl_zero_not_pos : ¬ 0 < sinhSq ((0 : ℂ) / 2) := by
  simp [sinhSq]

theorem ctrl_zero_chord : chordAngle (devX 0 0) (upFace 0 0) 0 = π / 2 := by
  simp [chordAngle, devX, triAngle, Real.arccos_zero]

example : chordAngle (devX 0 0) (upFace 0 0) 0 ≠ rowAngle (rowX 0 0) (upFace 0 0) 0 := by
  rw [ctrl_zero_chord, rowAngle_rowX_zero]
  intro h
  have := Real.pi_pos
  linarith [show π / 2 - π / 3 = π / 6 by ring]

/-- `sinhSq` has period `πi`, so the modulus condition survives `B ↦ B + 2πi` (used by the
locality control of item 7). -/
theorem sinhSq_add_pi_I (w : ℂ) : sinhSq (w + π * I) = sinhSq w := by
  simp [sinhSq, Real.sin_add_pi]

theorem modulusEq_add_two_pi_I {A B : ℂ} (h : ModulusEq A B) : ModulusEq A (B + 2 * π * I) := by
  obtain ⟨h1, h2⟩ := h
  have e1 : (B + 2 * π * I) / 2 = B / 2 + π * I := by ring
  have e2 : (B + 2 * π * I - A) / 2 = (B - A) / 2 + π * I := by ring
  exact ⟨by rw [e1, sinhSq_add_pi_I]; exact h1,
    by rw [e1, e2, sinhSq_add_pi_I, sinhSq_add_pi_I]; exact h2⟩

/-! ## Controls of Lemma P (items 7–10) -/

/-- The lattice vector `c = 102` has `ℓ = 102 ≥ 32π`. -/
theorem ellOf_102 : ellOf 102 0 = 102 := by
  have h : ellOf 102 0 ^ 2 = 102 ^ 2 := by rw [ellOf, norm_latPt_sq]; norm_num
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h

theorem ellOf_102_ge : 32 * π ≤ ellOf 102 0 := by
  rw [ellOf_102]; linarith [Real.pi_lt_d2]

theorem kappaOf_102_le : kappaOf 102 0 ≤ 1 / 16 := by
  have hπ := Real.pi_pos
  rw [kappaOf, div_le_iff₀ (by rw [ellOf_102]; norm_num)]
  linarith [ellOf_102_ge]

/-- Positive control: for `c = 102` the hypotheses of items 8–10 are met by Lemma P's pair `P`, and
at `(A', B') = (A_E, ω A_E)` item 9 compares the chord angles of `E` with the product-length
angles of `P`, and item 10 makes every chord star of `E` flat. -/
theorem ctrl_E_chord : ∃ A B : ℂ, ModulusEq A B ∧
    (∀ F : LatFace, IsLatFace F → ∀ j : Fin 3,
      |chordAngle (devX (expE 102 0 1) (ω * expE 102 0 1)) F j - rowAngle (rowX A B) F j| ≤
          160 / (3 * √3) * kappaOf 102 0 ^ 2 ∧
        9 * √3 / 32 ≤ Real.sin (chordAngle (devX (expE 102 0 1) (ω * expE 102 0 1)) F j)) ∧
    ∀ v, chordExcess (devX (expE 102 0 1) (ω * expE 102 0 1)) v = 0 := by
  have hπ := Real.pi_pos
  obtain ⟨A, B, -, hM, -, hc, -⟩ := lemmaP (mc := 102) (nc := 0) (ε := 1) (Or.inl rfl)
    (by linarith [ellOf_102_ge])
  have h' : ‖expE 102 0 1 - A‖ + ‖ω * expE 102 0 1 - B‖ ≤ kappaOf 102 0 ^ 3 := by
    rw [norm_sub_rev, norm_sub_rev (ω * _)]; exact hc
  exact ⟨A, B, hM, fun F hF j => lemmaP_chordAngle (Or.inl rfl) ellOf_102_ge hc hM h' hF j,
    lemmaP_chordExcess (Or.inl rfl) ellOf_102_ge hc hM h'⟩

/-- Item 8 needs closeness to `(A_E, ω A_E)`: for `c = 102`, `A = B = 2 log 2` has the degenerate up
shape `(4, 2, 2)` at the origin, so the angle there is `arccos (−1) = π`. -/
theorem ctrl_close8_row :
    rowAngle (rowX ((2 * Real.log 2 : ℝ) : ℂ) ((2 * Real.log 2 : ℝ) : ℂ)) (upFace 0 0) 0 = π := by
  set L : ℂ := ((2 * Real.log 2 : ℝ) : ℂ)
  have h1 : rowX L L (0 + 1, 0) = Real.log 2 := by simp only [rowX, L, Complex.ofReal_re]; push_cast; ring
  have h2 : rowX L L (0, 0 + 1) = Real.log 2 := by simp only [rowX, L, Complex.ofReal_re]; push_cast; ring
  have h0 : rowX L L (0, 0) = 0 := by simp [rowX]
  have e : rowAngle (rowX L L) (upFace 0 0) 0 = triAngle 4 2 2 := by
    show triAngle (Real.exp (rowX L L (0 + 1, 0) + rowX L L (0, 0 + 1)))
      (Real.exp (rowX L L (0, 0 + 1) + rowX L L (0, 0)))
      (Real.exp (rowX L L (0, 0) + rowX L L (0 + 1, 0))) = triAngle 4 2 2
    rw [h0, h1, h2, add_zero, zero_add, Real.exp_add, Real.exp_log two_pos]
    norm_num
  rw [e, triAngle]
  norm_num

theorem ctrl_close8 :
    ¬ (|rowAngle (rowX ((2 * Real.log 2 : ℝ) : ℂ) ((2 * Real.log 2 : ℝ) : ℂ)) (upFace 0 0) 0 - π / 3| ≤
        4 / √3 * (kappaOf 102 0 + kappaOf 102 0 ^ 3)) ∧
      ¬ (3 * √3 / 8 ≤ Real.sin (rowAngle (rowX ((2 * Real.log 2 : ℝ) : ℂ)
        ((2 * Real.log 2 : ℝ) : ℂ)) (upFace 0 0) 0)) := by
  have hπ := Real.pi_pos
  rw [ctrl_close8_row, Real.sin_pi]
  refine ⟨?_, not_le.2 (by positivity)⟩
  have hκ := kappaOf_102_le
  have hκ0 : 0 < kappaOf 102 0 := by rw [kappaOf, ellOf_102]; positivity
  have h3 : (17 / 10 : ℝ) ≤ √3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hb : 4 / √3 * (kappaOf 102 0 + kappaOf 102 0 ^ 3) ≤ 4 / (17 / 10) * (1 / 16 + 1 / 16) := by
    gcongr
    calc kappaOf 102 0 ^ 3 ≤ (1 / 16) ^ 3 := by gcongr
      _ ≤ 1 / 16 := by norm_num
  rw [show π - π / 3 = 2 * π / 3 by ring, abs_of_pos (by positivity)]
  refine not_le.2 ?_
  calc 4 / √3 * (kappaOf 102 0 + kappaOf 102 0 ^ 3) ≤ 4 / (17 / 10) * (1 / 16 + 1 / 16) := hb
    _ < 2 * π / 3 := by linarith [Real.pi_gt_three]

/-- The closeness hypothesis of item 8 indeed fails there. -/
example : ¬ (‖((2 * Real.log 2 : ℝ) : ℂ) - expE 102 0 1‖ +
    ‖((2 * Real.log 2 : ℝ) : ℂ) - ω * expE 102 0 1‖ ≤ kappaOf 102 0 ^ 3) := fun hc =>
  ctrl_close8.2 (lemmaP_rowAngle (Or.inl rfl) ellOf_102_ge hc isLatFace_upFace_zero 0).2

/-- Item 9 needs `(A', B')` near `(A, B)`: Lemma P's pair for `c = 102` meets every other
hypothesis, and `A' = 1, B' = 0` has a vanishing down-face chord, so the chord angle at corner 2 is
`0` (sine `0`). -/
theorem ctrl_close9 : ∃ A B : ℂ,
    ‖A - expE 102 0 1‖ + ‖B - ω * expE 102 0 1‖ ≤ kappaOf 102 0 ^ 3 ∧ ModulusEq A B ∧
      ¬ (9 * √3 / 32 ≤ Real.sin (chordAngle (devX 1 0) (downFace 0 0) 2)) ∧
      ¬ (‖(1 : ℂ) - A‖ + ‖(0 : ℂ) - B‖ ≤ kappaOf 102 0 ^ 3) := by
  have hπ := Real.pi_pos
  obtain ⟨A, B, -, hM, -, hc, -⟩ := lemmaP (mc := 102) (nc := 0) (ε := 1) (Or.inl rfl)
    (by linarith [ellOf_102_ge])
  have hs : ¬ (9 * √3 / 32 ≤ Real.sin (chordAngle (devX 1 0) (downFace 0 0) 2)) := by
    rw [ctrl_one_zero_chord, Real.sin_zero]; exact not_le.2 (by positivity)
  exact ⟨A, B, hc, hM, hs, fun h' =>
    hs (lemmaP_chordAngle (Or.inl rfl) ellOf_102_ge hc hM h' isLatFace_downFace_zero 2).2⟩

/-- Item 7's uniqueness is local: for `nc = 0`, `(A, B + 2πi)` keeps the closing and the modulus
condition (`sinhSq` has period `πi`) and differs from Lemma P's `(A, B)`, so the ball
`‖B' − ω A'‖ ≤ κ³/2` cannot be dropped. -/
theorem ctrl_locality : ∃ A B : ℂ,
    ((102 : ℤ) : ℂ) * A + ((0 : ℤ) : ℂ) * B = 2 * π * I * ((1 : ℝ) : ℂ) ∧ ModulusEq A B ∧
      ¬ ∀ A' B' : ℂ, ((102 : ℤ) : ℂ) * A' + ((0 : ℤ) : ℂ) * B' = 2 * π * I * ((1 : ℝ) : ℂ) →
        ModulusEq A' B' → A' = A ∧ B' = B := by
  have hπ := Real.pi_pos
  obtain ⟨A, B, hcl, hM, -⟩ := lemmaP (mc := 102) (nc := 0) (ε := 1) (Or.inl rfl)
    (by linarith [ellOf_102_ge])
  refine ⟨A, B, hcl, hM, fun hU => ?_⟩
  have h := (hU A (B + 2 * π * I) (by rw [← hcl]; push_cast; ring)
    (modulusEq_add_two_pi_I hM)).2
  have h2 : (2 * π * I : ℂ) = 0 := by linear_combination h
  simp [Real.pi_ne_zero] at h2

end

end FixedSep.DiscreteExpTests
