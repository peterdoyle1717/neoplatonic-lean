import Packing.Octahedron.HyperbolicRadius
import Packing.Octahedron.CollisionAssembly
import Mathlib

/-!
# The degree-four half-angle defect threshold (Section 5, lemma B1 bridge)

Four half-angles `φ_{εη} = halfArc (z/(p_ε q_η))`, `p_ε = 1 + εα`,
`q_η = 1 + ηβ`, all in `(0, π/2)`.  With `D = (1-α²)(1-β²)`,
`E = 2z + α² + β² - 1`, `R = z² + 2z - D`, and `P = Π (p_ε q_η - z)`:

```
Σ φ ≥ π  ⟺  0 ≤ R ∧ 0 ≤ E,      Σ φ = π ⟺ 0 ≤ R ∧ E = 0,      Σ φ > π ⟺ 0 ≤ R ∧ 0 < E,
```

and under `|αβ| ≤ z` the one-conjunct forms.  The proof: pair the angles
`(++, --)` and `(+-, -+)`, whose sine products both equal `σ = z/√D`; the
strict antitonicity of `cos` on `[0, π]` turns `Σ φ ≥ π` into
`u + v ≤ 2σ` with `u = cos φ₊₊ cos φ₋₋ ≥ 0`, `v = cos φ₊₋ cos φ₋₊ ≥ 0`;
squaring (both sides nonnegative) and the identities
`D(u² + v²) = 2D - 4z + 2z²`, `D u v = √P` reduce it to `√P ≤ R`, i.e.
`0 ≤ R ∧ P ≤ R²`, and `P = R² - 4z²E`.  Every sign condition used before a
monotone or squaring step is recorded as a named hypothesis or `have`.

The CP specialization and the defect-sign handoff follow.
-/

namespace Packing.Octahedron

open Real

noncomputable section

/-! ## Half-angle from a squared sine -/

/-- `halfArc t = arcsin √t`, the half-angle whose squared sine is `t`. -/
def halfArc (t : ℝ) : ℝ := Real.arcsin (Real.sqrt t)

theorem halfArc_pos {t : ℝ} (h0 : 0 < t) : 0 < halfArc t :=
  Real.arcsin_pos.2 (Real.sqrt_pos.2 h0)

theorem halfArc_lt_pi_div_two {t : ℝ} (h1 : t < 1) : halfArc t < π / 2 := by
  unfold halfArc
  apply Real.arcsin_lt_pi_div_two.2
  rw [Real.sqrt_lt' one_pos]
  linarith

theorem sin_halfArc {t : ℝ} (h1 : t ≤ 1) : Real.sin (halfArc t) = Real.sqrt t := by
  unfold halfArc
  rw [Real.sin_arcsin]
  · exact le_trans (by norm_num) (Real.sqrt_nonneg t)
  · rw [Real.sqrt_le_one]; exact h1

theorem cos_halfArc {t : ℝ} (h0 : 0 ≤ t) : Real.cos (halfArc t) = Real.sqrt (1 - t) := by
  unfold halfArc
  rw [Real.cos_arcsin, Real.sq_sqrt h0]

/-! ## The four angles and the threshold quantities -/

/-- `E = 2z + α² + β² - 1`. -/
def thresholdE (z α β : ℝ) : ℝ := 2 * z + α ^ 2 + β ^ 2 - 1

/-- `R = z² + 2z - (1-α²)(1-β²)`. -/
def thresholdR (z α β : ℝ) : ℝ := z ^ 2 + 2 * z - (1 - α ^ 2) * (1 - β ^ 2)

/-- `P = Π_{εη} (p_ε q_η - z)`. -/
def thresholdP (z α β : ℝ) : ℝ :=
  ((1 + α) * (1 + β) - z) * ((1 - α) * (1 - β) - z) * ((1 + α) * (1 - β) - z) *
    ((1 - α) * (1 + β) - z)

/-- `P = R² - 4 z² E`. -/
theorem thresholdP_eq (z α β : ℝ) :
    thresholdP z α β = thresholdR z α β ^ 2 - 4 * z ^ 2 * thresholdE z α β := by
  unfold thresholdP thresholdR thresholdE; ring

/-- The four squared sines. -/
def tPP (z α β : ℝ) : ℝ := z / ((1 + α) * (1 + β))
def tMM (z α β : ℝ) : ℝ := z / ((1 - α) * (1 - β))
def tPM (z α β : ℝ) : ℝ := z / ((1 + α) * (1 - β))
def tMP (z α β : ℝ) : ℝ := z / ((1 - α) * (1 + β))

/-- The half-angle sum `Φ`. -/
def Phi (z α β : ℝ) : ℝ :=
  halfArc (tPP z α β) + halfArc (tMM z α β) + halfArc (tPM z α β) + halfArc (tMP z α β)

/-- Hypothesis bundle: first-quadrant data. -/
structure FirstQuadrant (z α β : ℝ) : Prop where
  hz : 0 < z
  hα : |α| < 1
  hβ : |β| < 1
  hPP : tPP z α β < 1
  hMM : tMM z α β < 1
  hPM : tPM z α β < 1
  hMP : tMP z α β < 1

namespace FirstQuadrant

variable {z α β : ℝ} (h : FirstQuadrant z α β)
include h

theorem pP_pos : 0 < 1 + α := by have := abs_lt.1 h.hα; linarith
theorem pM_pos : 0 < 1 - α := by have := abs_lt.1 h.hα; linarith
theorem qP_pos : 0 < 1 + β := by have := abs_lt.1 h.hβ; linarith
theorem qM_pos : 0 < 1 - β := by have := abs_lt.1 h.hβ; linarith
theorem D_pos : 0 < (1 - α ^ 2) * (1 - β ^ 2) := by
  have := abs_lt.1 h.hα; have := abs_lt.1 h.hβ
  have h1 : 0 < 1 - α ^ 2 := by nlinarith
  have h2 : 0 < 1 - β ^ 2 := by nlinarith
  positivity
theorem tPP_pos : 0 < tPP z α β := div_pos h.hz (mul_pos h.pP_pos h.qP_pos)
theorem tMM_pos : 0 < tMM z α β := div_pos h.hz (mul_pos h.pM_pos h.qM_pos)
theorem tPM_pos : 0 < tPM z α β := div_pos h.hz (mul_pos h.pP_pos h.qM_pos)
theorem tMP_pos : 0 < tMP z α β := div_pos h.hz (mul_pos h.pM_pos h.qP_pos)

end FirstQuadrant

/-! ## Pairing identities -/

section pairing

variable {z α β : ℝ} (h : FirstQuadrant z α β)
include h

/-- `sin φ₊₊ sin φ₋₋ = z / √D`. -/
theorem sin_pair_PPMM :
    Real.sin (halfArc (tPP z α β)) * Real.sin (halfArc (tMM z α β)) =
      z / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)) := by
  rw [sin_halfArc h.hPP.le, sin_halfArc h.hMM.le,
    ← Real.sqrt_mul h.tPP_pos.le]
  have hD := h.D_pos
  have : tPP z α β * tMM z α β = z ^ 2 / ((1 - α ^ 2) * (1 - β ^ 2)) := by
    unfold tPP tMM
    have hp := h.pP_pos; have hm := h.pM_pos; have hq := h.qP_pos; have hn := h.qM_pos
    have e1 : (1 - α ^ 2) = (1 + α) * (1 - α) := by ring
    have e2 : (1 - β ^ 2) = (1 + β) * (1 - β) := by ring
    rw [e1, e2]
    field_simp
  rw [this, Real.sqrt_div' _ hD.le, Real.sqrt_sq h.hz.le]

/-- `sin φ₊₋ sin φ₋₊ = z / √D`. -/
theorem sin_pair_PMMP :
    Real.sin (halfArc (tPM z α β)) * Real.sin (halfArc (tMP z α β)) =
      z / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)) := by
  rw [sin_halfArc h.hPM.le, sin_halfArc h.hMP.le,
    ← Real.sqrt_mul h.tPM_pos.le]
  have hD := h.D_pos
  have : tPM z α β * tMP z α β = z ^ 2 / ((1 - α ^ 2) * (1 - β ^ 2)) := by
    unfold tPM tMP
    have hp := h.pP_pos; have hm := h.pM_pos; have hq := h.qP_pos; have hn := h.qM_pos
    have e1 : (1 - α ^ 2) = (1 + α) * (1 - α) := by ring
    have e2 : (1 - β ^ 2) = (1 + β) * (1 - β) := by ring
    rw [e1, e2]
    field_simp
  rw [this, Real.sqrt_div' _ hD.le, Real.sqrt_sq h.hz.le]

/-- `D · cos²φ₊₊ cos²φ₋₋ = (p₊q₊ - z)(p₋q₋ - z)`, and likewise for the other pair. -/
theorem cos_pair_sq_PPMM :
    (1 - α ^ 2) * (1 - β ^ 2) *
      (Real.cos (halfArc (tPP z α β)) * Real.cos (halfArc (tMM z α β))) ^ 2 =
      ((1 + α) * (1 + β) - z) * ((1 - α) * (1 - β) - z) := by
  rw [cos_halfArc h.tPP_pos.le, cos_halfArc h.tMM_pos.le, mul_pow,
    Real.sq_sqrt (by linarith [h.hPP]), Real.sq_sqrt (by linarith [h.hMM])]
  unfold tPP tMM
  have := h.pP_pos; have := h.pM_pos; have := h.qP_pos; have := h.qM_pos
  field_simp
  ring

theorem cos_pair_sq_PMMP :
    (1 - α ^ 2) * (1 - β ^ 2) *
      (Real.cos (halfArc (tPM z α β)) * Real.cos (halfArc (tMP z α β))) ^ 2 =
      ((1 + α) * (1 - β) - z) * ((1 - α) * (1 + β) - z) := by
  rw [cos_halfArc h.tPM_pos.le, cos_halfArc h.tMP_pos.le, mul_pow,
    Real.sq_sqrt (by linarith [h.hPM]), Real.sq_sqrt (by linarith [h.hMP])]
  unfold tPM tMP
  have := h.pP_pos; have := h.pM_pos; have := h.qP_pos; have := h.qM_pos
  field_simp
  ring

/-- Every factor of `P` is positive: `P > 0`. -/
theorem thresholdP_pos : 0 < thresholdP z α β := by
  have hp := h.pP_pos; have hm := h.pM_pos; have hq := h.qP_pos; have hn := h.qM_pos
  have e1 : z < (1 + α) * (1 + β) := by
    have := h.hPP; unfold tPP at this; rwa [div_lt_one (mul_pos hp hq)] at this
  have e2 : z < (1 - α) * (1 - β) := by
    have := h.hMM; unfold tMM at this; rwa [div_lt_one (mul_pos hm hn)] at this
  have e3 : z < (1 + α) * (1 - β) := by
    have := h.hPM; unfold tPM at this; rwa [div_lt_one (mul_pos hp hn)] at this
  have e4 : z < (1 - α) * (1 + β) := by
    have := h.hMP; unfold tMP at this; rwa [div_lt_one (mul_pos hm hq)] at this
  unfold thresholdP
  have := sub_pos.2 e1; have := sub_pos.2 e2; have := sub_pos.2 e3; have := sub_pos.2 e4
  positivity

/-- `D · u v = √P`. -/
theorem cos_quad_eq_sqrtP :
    (1 - α ^ 2) * (1 - β ^ 2) *
      (Real.cos (halfArc (tPP z α β)) * Real.cos (halfArc (tMM z α β)) *
        (Real.cos (halfArc (tPM z α β)) * Real.cos (halfArc (tMP z α β)))) =
      Real.sqrt (thresholdP z α β) := by
  have hD := h.D_pos
  have hu : 0 ≤ Real.cos (halfArc (tPP z α β)) * Real.cos (halfArc (tMM z α β)) := by
    rw [cos_halfArc h.tPP_pos.le, cos_halfArc h.tMM_pos.le]; positivity
  have hv : 0 ≤ Real.cos (halfArc (tPM z α β)) * Real.cos (halfArc (tMP z α β)) := by
    rw [cos_halfArc h.tPM_pos.le, cos_halfArc h.tMP_pos.le]; positivity
  have hL : 0 ≤ (1 - α ^ 2) * (1 - β ^ 2) *
      (Real.cos (halfArc (tPP z α β)) * Real.cos (halfArc (tMM z α β)) *
        (Real.cos (halfArc (tPM z α β)) * Real.cos (halfArc (tMP z α β)))) := by positivity
  rw [← Real.sqrt_sq hL]
  congr 1
  have e1 := cos_pair_sq_PPMM h
  have e2 := cos_pair_sq_PMMP h
  unfold thresholdP
  calc ((1 - α ^ 2) * (1 - β ^ 2) *
        (Real.cos (halfArc (tPP z α β)) * Real.cos (halfArc (tMM z α β)) *
          (Real.cos (halfArc (tPM z α β)) * Real.cos (halfArc (tMP z α β))))) ^ 2
      = ((1 - α ^ 2) * (1 - β ^ 2) *
          (Real.cos (halfArc (tPP z α β)) * Real.cos (halfArc (tMM z α β))) ^ 2) *
        ((1 - α ^ 2) * (1 - β ^ 2) *
          (Real.cos (halfArc (tPM z α β)) * Real.cos (halfArc (tMP z α β))) ^ 2) := by ring
    _ = _ := by rw [e1, e2]; ring

end pairing

/-! ## The threshold -/

/-- Order reversal for a strictly antitone function on a set. -/
theorem strictAntiOn_le_iff {f : ℝ → ℝ} {s : Set ℝ} (hf : StrictAntiOn f s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) : f a ≤ f b ↔ b ≤ a := by
  constructor
  · intro hh
    by_contra hlt
    push Not at hlt
    have := hf ha hb hlt
    linarith
  · intro hh
    rcases lt_or_eq_of_le hh with hlt | heq
    · exact (hf hb ha hlt).le
    · rw [heq]

theorem strictAntiOn_lt_iff {f : ℝ → ℝ} {s : Set ℝ} (hf : StrictAntiOn f s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) : f a < f b ↔ b < a := by
  constructor
  · intro hh
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := hf ha hb hlt; linarith
    · rw [heq] at hh; exact lt_irrefl _ hh
  · intro hh
    exact hf hb ha hh


section threshold

variable {z α β : ℝ} (h : FirstQuadrant z α β)
include h

/-- Interval facts for the monotone step. -/
theorem pair_sum_mem_PPMM :
    halfArc (tPP z α β) + halfArc (tMM z α β) ∈ Set.Icc 0 π := by
  have := halfArc_pos h.tPP_pos; have := halfArc_pos h.tMM_pos
  have := halfArc_lt_pi_div_two h.hPP; have := halfArc_lt_pi_div_two h.hMM
  constructor <;> linarith

theorem pi_sub_pair_sum_mem_PMMP :
    π - (halfArc (tPM z α β) + halfArc (tMP z α β)) ∈ Set.Icc 0 π := by
  have := halfArc_pos h.tPM_pos; have := halfArc_pos h.tMP_pos
  have := halfArc_lt_pi_div_two h.hPM; have := halfArc_lt_pi_div_two h.hMP
  constructor <;> linarith

/-- `u + v ≤ 2σ` reformulation: `π ≤ Φ ↔ u + v ≤ 2 z/√D`. -/
theorem pi_le_Phi_iff :
    π ≤ Phi z α β ↔
      Real.cos (halfArc (tPP z α β)) * Real.cos (halfArc (tMM z α β)) +
        Real.cos (halfArc (tPM z α β)) * Real.cos (halfArc (tMP z α β)) ≤
      2 * (z / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2))) := by
  have hmem1 := pair_sum_mem_PPMM h
  have hmem2 := pi_sub_pair_sum_mem_PMMP h
  have key : π ≤ Phi z α β ↔
      π - (halfArc (tPM z α β) + halfArc (tMP z α β)) ≤ halfArc (tPP z α β) + halfArc (tMM z α β) := by
    unfold Phi; constructor <;> intro hh <;> linarith
  rw [key, ← strictAntiOn_le_iff Real.strictAntiOn_cos hmem1 hmem2, Real.cos_pi_sub, Real.cos_add,
    Real.cos_add, sin_pair_PPMM h, sin_pair_PMMP h]
  constructor <;> intro hh <;> linarith

theorem pi_eq_Phi_iff :
    π = Phi z α β ↔
      Real.cos (halfArc (tPP z α β)) * Real.cos (halfArc (tMM z α β)) +
        Real.cos (halfArc (tPM z α β)) * Real.cos (halfArc (tMP z α β)) =
      2 * (z / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2))) := by
  have hmem1 := pair_sum_mem_PPMM h
  have hmem2 := pi_sub_pair_sum_mem_PMMP h
  have key : π = Phi z α β ↔
      π - (halfArc (tPM z α β) + halfArc (tMP z α β)) = halfArc (tPP z α β) + halfArc (tMM z α β) := by
    unfold Phi; constructor <;> intro hh <;> linarith
  rw [key, ← (StrictAntiOn.injOn Real.strictAntiOn_cos).eq_iff hmem2 hmem1, Real.cos_pi_sub, Real.cos_add,
    Real.cos_add, sin_pair_PPMM h, sin_pair_PMMP h]
  constructor <;> intro hh <;> linarith

/-- The squaring and root steps: `u + v ≤ 2σ ↔ 0 ≤ R ∧ 0 ≤ E`. -/
theorem uv_le_iff :
    Real.cos (halfArc (tPP z α β)) * Real.cos (halfArc (tMM z α β)) +
        Real.cos (halfArc (tPM z α β)) * Real.cos (halfArc (tMP z α β)) ≤
      2 * (z / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2))) ↔
    0 ≤ thresholdR z α β ∧ 0 ≤ thresholdE z α β := by
  set u := Real.cos (halfArc (tPP z α β)) * Real.cos (halfArc (tMM z α β)) with hu_def
  set v := Real.cos (halfArc (tPM z α β)) * Real.cos (halfArc (tMP z α β)) with hv_def
  have hD := h.D_pos
  have hu : 0 ≤ u := by
    rw [hu_def, cos_halfArc h.tPP_pos.le, cos_halfArc h.tMM_pos.le]; positivity
  have hv : 0 ≤ v := by
    rw [hv_def, cos_halfArc h.tPM_pos.le, cos_halfArc h.tMP_pos.le]; positivity
  have hσ : 0 < 2 * (z / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2))) := by
    have := Real.sqrt_pos.2 hD; have hz := h.hz; positivity
  -- squaring, both sides nonnegative
  have hsq : u + v ≤ 2 * (z / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2))) ↔
      (u + v) ^ 2 ≤ (2 * (z / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)))) ^ 2 :=
    (pow_le_pow_iff_left₀ (by linarith) hσ.le two_ne_zero).symm
  rw [hsq]
  have hσsq : (2 * (z / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)))) ^ 2 =
      4 * z ^ 2 / ((1 - α ^ 2) * (1 - β ^ 2)) := by
    rw [mul_pow, div_pow, Real.sq_sqrt hD.le]; ring
  have e1 := cos_pair_sq_PPMM h
  have e2 := cos_pair_sq_PMMP h
  have e3 := cos_quad_eq_sqrtP h
  rw [← hu_def] at e1 e3
  rw [← hv_def] at e2 e3
  -- multiply through by D > 0
  have hmul : (u + v) ^ 2 ≤ 4 * z ^ 2 / ((1 - α ^ 2) * (1 - β ^ 2)) ↔
      (1 - α ^ 2) * (1 - β ^ 2) * (u + v) ^ 2 ≤ 4 * z ^ 2 := by
    rw [le_div_iff₀ hD]; constructor <;> intro hh <;> linarith
  rw [hσsq, hmul]
  have expand : (1 - α ^ 2) * (1 - β ^ 2) * (u + v) ^ 2 =
      (1 - α ^ 2) * (1 - β ^ 2) * u ^ 2 + (1 - α ^ 2) * (1 - β ^ 2) * v ^ 2 +
        2 * ((1 - α ^ 2) * (1 - β ^ 2) * (u * v)) := by ring
  rw [expand, e1, e2, e3]
  -- now: (p₊q₊-z)(p₋q₋-z) + (p₊q₋-z)(p₋q₊-z) + 2√P ≤ 4z²  ↔  √P ≤ R
  have hsum : ((1 + α) * (1 + β) - z) * ((1 - α) * (1 - β) - z) +
      ((1 + α) * (1 - β) - z) * ((1 - α) * (1 + β) - z) =
      2 * (1 - α ^ 2) * (1 - β ^ 2) - 4 * z + 2 * z ^ 2 := by ring
  have hR : thresholdR z α β = z ^ 2 + 2 * z - (1 - α ^ 2) * (1 - β ^ 2) := rfl
  have step : ((1 + α) * (1 + β) - z) * ((1 - α) * (1 - β) - z) +
      ((1 + α) * (1 - β) - z) * ((1 - α) * (1 + β) - z) + 2 * Real.sqrt (thresholdP z α β) ≤
      4 * z ^ 2 ↔ Real.sqrt (thresholdP z α β) ≤ thresholdR z α β := by
    rw [hsum, hR]; constructor <;> intro hh <;> linarith
  rw [step, Real.sqrt_le_iff, thresholdP_eq]
  have hz2 : 0 < 4 * z ^ 2 := by have := h.hz; positivity
  constructor
  · rintro ⟨hR, hP⟩
    refine ⟨hR, ?_⟩
    by_contra hneg
    push Not at hneg
    have : 4 * z ^ 2 * thresholdE z α β < 0 := mul_neg_of_pos_of_neg hz2 hneg
    linarith
  · rintro ⟨hR, hE⟩
    refine ⟨hR, ?_⟩
    nlinarith

end threshold

/-! ## Equality, strict, and one-conjunct forms -/

/-- Under `|αβ| ≤ z`, `0 ≤ E → 0 ≤ R`. -/
theorem R_nonneg_of_E {z α β : ℝ} (hab : |α * β| ≤ z) (hE : 0 ≤ thresholdE z α β) :
    0 ≤ thresholdR z α β := by
  unfold thresholdE at hE; unfold thresholdR
  have h1 : (α * β) ^ 2 ≤ z ^ 2 := by
    have := abs_nonneg (α * β)
    calc (α * β) ^ 2 = |α * β| ^ 2 := (sq_abs _).symm
      _ ≤ z ^ 2 := by gcongr
  nlinarith

/-- With `|α| + |β| ≤ 1`, `0 ≤ E` gives `z ≥ |αβ|` and hence `0 ≤ R`. -/
theorem R_nonneg_of_E' {z α β : ℝ} (hab : |α| + |β| ≤ 1) (hE : 0 ≤ thresholdE z α β) :
    0 ≤ thresholdR z α β := by
  have hab' : |α * β| ≤ z := by
    unfold thresholdE at hE
    have h1 : (|α| + |β|) ^ 2 ≤ 1 := by
      have := abs_nonneg α; have := abs_nonneg β
      nlinarith
    rw [abs_mul]
    have h3 : |α| ^ 2 = α ^ 2 := sq_abs α
    have h4 : |β| ^ 2 = β ^ 2 := sq_abs β
    nlinarith [abs_nonneg α, abs_nonneg β]
  exact R_nonneg_of_E hab' hE


section variants

variable {z α β : ℝ} (h : FirstQuadrant z α β)
include h

/-- `Φ ≥ π ↔ 0 ≤ R ∧ 0 ≤ E`. -/
theorem threshold_le : π ≤ Phi z α β ↔ 0 ≤ thresholdR z α β ∧ 0 ≤ thresholdE z α β := by
  rw [pi_le_Phi_iff h, uv_le_iff h]

theorem threshold_le' (hab : |α * β| ≤ z) : π ≤ Phi z α β ↔ 0 ≤ thresholdE z α β := by
  rw [threshold_le h]
  exact ⟨fun hh => hh.2, fun hE => ⟨R_nonneg_of_E hab hE, hE⟩⟩

theorem threshold_le'' (hab : |α| + |β| ≤ 1) : π ≤ Phi z α β ↔ 0 ≤ thresholdE z α β := by
  rw [threshold_le h]
  exact ⟨fun hh => hh.2, fun hE => ⟨R_nonneg_of_E' hab hE, hE⟩⟩

end variants

/-! ## CP specialization at a degree-four vertex -/

section cp

/-- `A = 2x_v + x_0 + x_2`, `B = 2x_v + x_1 + x_3` for link values with `x_0, x_2` and
`x_1, x_3` opposite. -/
def cpA (xv x0 x2 : ℝ) : ℝ := 2 * xv + x0 + x2
def cpB (xv x1 x3 : ℝ) : ℝ := 2 * xv + x1 + x3
def cpAlpha (xv x0 x2 : ℝ) : ℝ := (x0 - x2) / cpA xv x0 x2
def cpBeta (xv x1 x3 : ℝ) : ℝ := (x1 - x3) / cpB xv x1 x3
def cpZ (xv x0 x1 x2 x3 : ℝ) : ℝ := 4 * (xv ^ 2 - 1) / (cpA xv x0 x2 * cpB xv x1 x3)

variable {xv x0 x1 x2 x3 : ℝ}

theorem cpA_pos (hv : 1 < xv) (h0 : 1 < x0) (h2 : 1 < x2) : 0 < cpA xv x0 x2 := by
  unfold cpA; linarith
theorem cpB_pos (hv : 1 < xv) (h1 : 1 < x1) (h3 : 1 < x3) : 0 < cpB xv x1 x3 := by
  unfold cpB; linarith

/-- The four corner squared sines in the `(ε, η)` chart: faces `(0,1), (1,2), (2,3), (3,0)`. -/
theorem cp_t_PP (hv : 1 < xv) (h0 : 1 < x0) (h1 : 1 < x1) (h2 : 1 < x2) (h3 : 1 < x3) :
    halfAngleSinSq xv x0 x1 = tPP (cpZ xv x0 x1 x2 x3) (cpAlpha xv x0 x2) (cpBeta xv x1 x3) := by
  have hA : (0:ℝ) < 2 * xv + x0 + x2 := by linarith
  have hB : (0:ℝ) < 2 * xv + x1 + x3 := by linarith
  have hden : (xv + x0) * (xv + x1) ≠ 0 := by positivity
  have hA' := hA.ne'; have hB' := hB.ne'
  have ha : 0 < 1 + cpAlpha xv x0 x2 := by
    unfold cpAlpha cpA
    rw [show (1 : ℝ) + (x0 - x2) / (2 * xv + x0 + x2) =
        (2 * xv + x0 + x2 + (x0 - x2)) / (2 * xv + x0 + x2) by field_simp]
    apply div_pos <;> linarith
  have hb : 0 < 1 + cpBeta xv x1 x3 := by
    unfold cpBeta cpB
    rw [show (1 : ℝ) + (x1 - x3) / (2 * xv + x1 + x3) =
        (2 * xv + x1 + x3 + (x1 - x3)) / (2 * xv + x1 + x3) by field_simp]
    apply div_pos <;> linarith
  unfold halfAngleSinSq tPP
  rw [div_eq_div_iff hden (mul_pos ha hb).ne']
  unfold cpZ cpAlpha cpBeta cpA cpB
  field_simp
  ring

theorem cp_t_MP (hv : 1 < xv) (h0 : 1 < x0) (h1 : 1 < x1) (h2 : 1 < x2) (h3 : 1 < x3) :
    halfAngleSinSq xv x1 x2 = tMP (cpZ xv x0 x1 x2 x3) (cpAlpha xv x0 x2) (cpBeta xv x1 x3) := by
  have hA : (0:ℝ) < 2 * xv + x0 + x2 := by linarith
  have hB : (0:ℝ) < 2 * xv + x1 + x3 := by linarith
  have hden : (xv + x1) * (xv + x2) ≠ 0 := by positivity
  have hA' := hA.ne'; have hB' := hB.ne'
  have ha : 0 < 1 - cpAlpha xv x0 x2 := by
    unfold cpAlpha cpA
    rw [show (1 : ℝ) - (x0 - x2) / (2 * xv + x0 + x2) =
        (2 * xv + x0 + x2 - (x0 - x2)) / (2 * xv + x0 + x2) by field_simp]
    apply div_pos <;> linarith
  have hb : 0 < 1 + cpBeta xv x1 x3 := by
    unfold cpBeta cpB
    rw [show (1 : ℝ) + (x1 - x3) / (2 * xv + x1 + x3) =
        (2 * xv + x1 + x3 + (x1 - x3)) / (2 * xv + x1 + x3) by field_simp]
    apply div_pos <;> linarith
  unfold halfAngleSinSq tMP
  rw [div_eq_div_iff hden (mul_pos ha hb).ne']
  unfold cpZ cpAlpha cpBeta cpA cpB
  field_simp
  ring

theorem cp_t_MM (hv : 1 < xv) (h0 : 1 < x0) (h1 : 1 < x1) (h2 : 1 < x2) (h3 : 1 < x3) :
    halfAngleSinSq xv x2 x3 = tMM (cpZ xv x0 x1 x2 x3) (cpAlpha xv x0 x2) (cpBeta xv x1 x3) := by
  have hA : (0:ℝ) < 2 * xv + x0 + x2 := by linarith
  have hB : (0:ℝ) < 2 * xv + x1 + x3 := by linarith
  have hden : (xv + x2) * (xv + x3) ≠ 0 := by positivity
  have hA' := hA.ne'; have hB' := hB.ne'
  have ha : 0 < 1 - cpAlpha xv x0 x2 := by
    unfold cpAlpha cpA
    rw [show (1 : ℝ) - (x0 - x2) / (2 * xv + x0 + x2) =
        (2 * xv + x0 + x2 - (x0 - x2)) / (2 * xv + x0 + x2) by field_simp]
    apply div_pos <;> linarith
  have hb : 0 < 1 - cpBeta xv x1 x3 := by
    unfold cpBeta cpB
    rw [show (1 : ℝ) - (x1 - x3) / (2 * xv + x1 + x3) =
        (2 * xv + x1 + x3 - (x1 - x3)) / (2 * xv + x1 + x3) by field_simp]
    apply div_pos <;> linarith
  unfold halfAngleSinSq tMM
  rw [div_eq_div_iff hden (mul_pos ha hb).ne']
  unfold cpZ cpAlpha cpBeta cpA cpB
  field_simp
  ring

theorem cp_t_PM (hv : 1 < xv) (h0 : 1 < x0) (h1 : 1 < x1) (h2 : 1 < x2) (h3 : 1 < x3) :
    halfAngleSinSq xv x3 x0 = tPM (cpZ xv x0 x1 x2 x3) (cpAlpha xv x0 x2) (cpBeta xv x1 x3) := by
  have hA : (0:ℝ) < 2 * xv + x0 + x2 := by linarith
  have hB : (0:ℝ) < 2 * xv + x1 + x3 := by linarith
  have hden : (xv + x3) * (xv + x0) ≠ 0 := by positivity
  have hA' := hA.ne'; have hB' := hB.ne'
  have ha : 0 < 1 + cpAlpha xv x0 x2 := by
    unfold cpAlpha cpA
    rw [show (1 : ℝ) + (x0 - x2) / (2 * xv + x0 + x2) =
        (2 * xv + x0 + x2 + (x0 - x2)) / (2 * xv + x0 + x2) by field_simp]
    apply div_pos <;> linarith
  have hb : 0 < 1 - cpBeta xv x1 x3 := by
    unfold cpBeta cpB
    rw [show (1 : ℝ) - (x1 - x3) / (2 * xv + x1 + x3) =
        (2 * xv + x1 + x3 - (x1 - x3)) / (2 * xv + x1 + x3) by field_simp]
    apply div_pos <;> linarith
  unfold halfAngleSinSq tPM
  rw [div_eq_div_iff hden (mul_pos ha hb).ne']
  unfold cpZ cpAlpha cpBeta cpA cpB
  field_simp
  ring

/-- The first-quadrant hypotheses hold in CP coordinates. -/
theorem cp_firstQuadrant (hv : 1 < xv) (h0 : 1 < x0) (h1 : 1 < x1) (h2 : 1 < x2) (h3 : 1 < x3) :
    FirstQuadrant (cpZ xv x0 x1 x2 x3) (cpAlpha xv x0 x2) (cpBeta xv x1 x3) where
  hz := by
    unfold cpZ
    have hA := cpA_pos hv h0 h2; have hB := cpB_pos hv h1 h3
    have : 0 < xv ^ 2 - 1 := by nlinarith
    positivity
  hα := by
    unfold cpAlpha
    have hA := cpA_pos hv h0 h2
    rw [abs_div, abs_of_pos hA, div_lt_one hA, abs_sub_lt_iff]
    unfold cpA at *
    constructor <;> linarith
  hβ := by
    unfold cpBeta
    have hB := cpB_pos hv h1 h3
    rw [abs_div, abs_of_pos hB, div_lt_one hB, abs_sub_lt_iff]
    unfold cpB at *
    constructor <;> linarith
  hPP := by rw [← cp_t_PP hv h0 h1 h2 h3]; exact halfAngleSinSq_lt_one hv h0 h1
  hMM := by rw [← cp_t_MM hv h0 h1 h2 h3]; exact halfAngleSinSq_lt_one hv h2 h3
  hPM := by rw [← cp_t_PM hv h0 h1 h2 h3]; exact halfAngleSinSq_lt_one hv h3 h0
  hMP := by rw [← cp_t_MP hv h0 h1 h2 h3]; exact halfAngleSinSq_lt_one hv h1 h2

end cp

/-! ## The octahedron vertex: `defect = 2π - 2Φ` -/

section vertex

variable (x : OctVertex → ℝ) (v : OctVertex)

theorem cornerAngle_eq_halfArc (j : Fin 4) :
    cornerAngle x v j = 2 * halfArc (halfAngleSinSq (x v) (x (octLink v j)) (x (octLink v (j + 1)))) :=
  rfl

/-- `defect x v = 2π - 2Φ(z, α, β)` with the link values at `v`. -/
theorem defect_eq_two_pi_sub_Phi (hv : 1 < x v) (h0 : 1 < x (octLink v 0)) (h1 : 1 < x (octLink v 1))
    (h2 : 1 < x (octLink v 2)) (h3 : 1 < x (octLink v 3)) :
    defect x v = 2 * π - 2 * Phi (cpZ (x v) (x (octLink v 0)) (x (octLink v 1)) (x (octLink v 2)) (x (octLink v 3)))
      (cpAlpha (x v) (x (octLink v 0)) (x (octLink v 2))) (cpBeta (x v) (x (octLink v 1)) (x (octLink v 3))) := by
  unfold defect Phi
  rw [Fin.sum_univ_four]
  simp only [cornerAngle_eq_halfArc]
  have e30 : octLink v (3 + 1) = octLink v 0 := by rfl
  rw [show ((0 : Fin 4) + 1) = 1 from rfl, show ((1 : Fin 4) + 1) = 2 from rfl,
    show ((2 : Fin 4) + 1) = 3 from rfl, e30]
  rw [cp_t_PP hv h0 h1 h2 h3, cp_t_MP hv h0 h1 h2 h3, cp_t_MM hv h0 h1 h2 h3, cp_t_PM hv h0 h1 h2 h3]
  ring

/-- `defect x v ≤ 0 ↔ 0 ≤ R ∧ 0 ≤ E`. -/
theorem defect_nonpos_iff (hv : 1 < x v) (h0 : 1 < x (octLink v 0)) (h1 : 1 < x (octLink v 1))
    (h2 : 1 < x (octLink v 2)) (h3 : 1 < x (octLink v 3)) :
    defect x v ≤ 0 ↔
      0 ≤ thresholdR (cpZ (x v) (x (octLink v 0)) (x (octLink v 1)) (x (octLink v 2)) (x (octLink v 3)))
          (cpAlpha (x v) (x (octLink v 0)) (x (octLink v 2))) (cpBeta (x v) (x (octLink v 1)) (x (octLink v 3))) ∧
      0 ≤ thresholdE (cpZ (x v) (x (octLink v 0)) (x (octLink v 1)) (x (octLink v 2)) (x (octLink v 3)))
          (cpAlpha (x v) (x (octLink v 0)) (x (octLink v 2))) (cpBeta (x v) (x (octLink v 1)) (x (octLink v 3))) := by
  rw [defect_eq_two_pi_sub_Phi x v hv h0 h1 h2 h3, ← threshold_le (cp_firstQuadrant hv h0 h1 h2 h3)]
  constructor <;> intro hh <;> linarith

end vertex

/-! ## The handoff to `halfExcess` (D2a, D2d) -/

section handoff

variable {S T d e h : ℝ}

/-- `E = halfExcess S T d e h²` for the vertex `(S+d)/2` with link values
`(S±e)/2` (opposite pair) and `(T±h)/2` (opposite pair). -/
theorem thresholdE_eq_halfExcess (hA : 2 * S + d ≠ 0) (hB : S + T + d ≠ 0) :
    thresholdE (cpZ ((S + d) / 2) ((S + e) / 2) ((T + h) / 2) ((S - e) / 2) ((T - h) / 2))
        (cpAlpha ((S + d) / 2) ((S + e) / 2) ((S - e) / 2))
        (cpBeta ((S + d) / 2) ((T + h) / 2) ((T - h) / 2)) =
      halfExcess S T d e (h ^ 2) := by
  unfold thresholdE cpZ cpAlpha cpBeta cpA cpB halfExcess
  have hA' : 2 * ((S + d) / 2) + (S + e) / 2 + (S - e) / 2 = 2 * S + d := by ring
  have hB' : 2 * ((S + d) / 2) + (T + h) / 2 + (T - h) / 2 = S + T + d := by ring
  rw [hA', hB']
  field_simp
  ring

/-- `|αβ| ≤ z` in CP terms: `e h ≤ (S+d)² - 4`. -/
theorem cp_ab_le_z (hA : 0 < 2 * S + d) (hB : 0 < S + T + d) (he : 0 ≤ e) (hh : 0 ≤ h)
    (hbound : e * h ≤ (S + d) ^ 2 - 4) :
    |cpAlpha ((S + d) / 2) ((S + e) / 2) ((S - e) / 2) *
        cpBeta ((S + d) / 2) ((T + h) / 2) ((T - h) / 2)| ≤
      cpZ ((S + d) / 2) ((S + e) / 2) ((T + h) / 2) ((S - e) / 2) ((T - h) / 2) := by
  unfold cpAlpha cpBeta cpZ cpA cpB
  have hA' : 2 * ((S + d) / 2) + (S + e) / 2 + (S - e) / 2 = 2 * S + d := by ring
  have hB' : 2 * ((S + d) / 2) + (T + h) / 2 + (T - h) / 2 = S + T + d := by ring
  rw [hA', hB']
  have e1 : (S + e) / 2 - (S - e) / 2 = e := by ring
  have e2 : (T + h) / 2 - (T - h) / 2 = h := by ring
  rw [e1, e2, abs_of_nonneg (by positivity)]
  rw [div_mul_div_comm, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- The bound `e h ≤ (S+d)² - 4` from `2 ≤ S`, `0 ≤ e ≤ d`, `0 ≤ h`, `h² ≤ 2S² + 8`. -/
theorem eh_le_of_bounds (hS : 2 ≤ S) (he : 0 ≤ e) (hed : e ≤ d) (hh : 0 ≤ h)
    (hh2 : h ^ 2 ≤ 2 * S ^ 2 + 8) : e * h ≤ (S + d) ^ 2 - 4 := by
  have hd : 0 ≤ d := le_trans he hed
  have hR : 0 ≤ (S + d) ^ 2 - 4 := by nlinarith
  have hsq : (e * h) ^ 2 ≤ ((S + d) ^ 2 - 4) ^ 2 := by
    have s1 : (e * h) ^ 2 ≤ d ^ 2 * (2 * S ^ 2 + 8) := by
      have : e ^ 2 ≤ d ^ 2 := by nlinarith
      calc (e * h) ^ 2 = e ^ 2 * h ^ 2 := by ring
        _ ≤ d ^ 2 * (2 * S ^ 2 + 8) := by gcongr
    have s2 : d ^ 2 * (2 * S ^ 2 + 8) ≤ (d * (2 * S + d)) ^ 2 := by
      have : 2 * S ^ 2 + 8 ≤ (2 * S + d) ^ 2 := by nlinarith
      calc d ^ 2 * (2 * S ^ 2 + 8) ≤ d ^ 2 * (2 * S + d) ^ 2 := by gcongr
        _ = (d * (2 * S + d)) ^ 2 := by ring
    have s3 : (d * (2 * S + d)) ^ 2 ≤ ((S + d) ^ 2 - 4) ^ 2 := by
      have : d * (2 * S + d) ≤ (S + d) ^ 2 - 4 := by nlinarith
      have : 0 ≤ d * (2 * S + d) := by positivity
      gcongr
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) hR two_ne_zero).1 hsq

theorem collisionH2_le (hS : 0 < S) (hT : 0 ≤ T) (hTS : T ≤ S) :
    collisionH2 S T d e ≤ 2 * S ^ 2 + 8 := by
  unfold collisionH2
  rw [div_le_iff₀ (by positivity)]
  have h1 : (S + T) * (2 * S * T + 8 - d ^ 2 - e ^ 2) ≤ (S + T) * (2 * S * T + 8) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith [sq_nonneg d, sq_nonneg e]
  have h2 : (S + T) * (2 * S * T + 8) ≤ (2 * S) * (2 * S ^ 2 + 8) := by
    apply mul_le_mul (by linarith) (by nlinarith) (by nlinarith) (by linarith)
  linarith

theorem wallH2_le {p : ℝ} (hS : 0 < S) (hT : 0 ≤ T) (hTS : T ≤ S) :
    wallH2 S T d p ≤ 2 * S ^ 2 + 8 := by
  unfold wallH2
  rw [div_le_iff₀ (by positivity)]
  have h1 : (S + T) * (4 * S ^ 2 * T + 16 * S - S * (d + (d + p)) ^ 2 - T * (d - (d + p)) ^ 2) ≤
      (S + T) * (4 * S ^ 2 * T + 16 * S) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith [mul_nonneg hS.le (sq_nonneg (d + (d + p))), mul_nonneg hT (sq_nonneg (d - (d + p)))]
  have h2 : (S + T) * (4 * S ^ 2 * T + 16 * S) ≤ (2 * S) * (4 * S ^ 3 + 16 * S) := by
    apply mul_le_mul (by linarith) (by nlinarith [sq_nonneg S]) (by positivity) (by linarith)
  have h3 : (2 * S) * (4 * S ^ 3 + 16 * S) = (2 * S ^ 2 + 8) * (4 * S ^ 2) := by ring
  linarith

end handoff

/-! ## Strict and equality forms -/

/-- `√P < R ↔ 0 < R ∧ P < R²` for `0 ≤ P`. -/
theorem sqrt_lt_iff_aux {P R : ℝ} : Real.sqrt P < R ↔ 0 < R ∧ P < R ^ 2 := by
  constructor
  · intro hh
    have hR : 0 < R := lt_of_le_of_lt (Real.sqrt_nonneg P) hh
    exact ⟨hR, (Real.sqrt_lt' hR).1 hh⟩
  · rintro ⟨hR, hh⟩
    exact (Real.sqrt_lt' hR).2 hh

section strict

variable {z α β : ℝ} (h : FirstQuadrant z α β)
include h

theorem pi_lt_Phi_iff :
    π < Phi z α β ↔
      Real.cos (halfArc (tPP z α β)) * Real.cos (halfArc (tMM z α β)) +
        Real.cos (halfArc (tPM z α β)) * Real.cos (halfArc (tMP z α β)) <
      2 * (z / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2))) := by
  have hmem1 := pair_sum_mem_PPMM h
  have hmem2 := pi_sub_pair_sum_mem_PMMP h
  have key : π < Phi z α β ↔
      π - (halfArc (tPM z α β) + halfArc (tMP z α β)) < halfArc (tPP z α β) + halfArc (tMM z α β) := by
    unfold Phi; constructor <;> intro hh <;> linarith
  rw [key, ← strictAntiOn_lt_iff Real.strictAntiOn_cos hmem1 hmem2, Real.cos_pi_sub, Real.cos_add,
    Real.cos_add, sin_pair_PPMM h, sin_pair_PMMP h]
  constructor <;> intro hh <;> linarith

theorem uv_lt_iff :
    Real.cos (halfArc (tPP z α β)) * Real.cos (halfArc (tMM z α β)) +
        Real.cos (halfArc (tPM z α β)) * Real.cos (halfArc (tMP z α β)) <
      2 * (z / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2))) ↔
    0 ≤ thresholdR z α β ∧ 0 < thresholdE z α β := by
  set u := Real.cos (halfArc (tPP z α β)) * Real.cos (halfArc (tMM z α β)) with hu_def
  set v := Real.cos (halfArc (tPM z α β)) * Real.cos (halfArc (tMP z α β)) with hv_def
  have hD := h.D_pos
  have hu : 0 ≤ u := by
    rw [hu_def, cos_halfArc h.tPP_pos.le, cos_halfArc h.tMM_pos.le]; positivity
  have hv : 0 ≤ v := by
    rw [hv_def, cos_halfArc h.tPM_pos.le, cos_halfArc h.tMP_pos.le]; positivity
  have hσ : 0 < 2 * (z / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2))) := by
    have := Real.sqrt_pos.2 hD; have hz := h.hz; positivity
  have hsq : u + v < 2 * (z / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2))) ↔
      (u + v) ^ 2 < (2 * (z / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)))) ^ 2 :=
    (pow_lt_pow_iff_left₀ (by linarith) hσ.le two_ne_zero).symm
  rw [hsq]
  have hσsq : (2 * (z / Real.sqrt ((1 - α ^ 2) * (1 - β ^ 2)))) ^ 2 =
      4 * z ^ 2 / ((1 - α ^ 2) * (1 - β ^ 2)) := by
    rw [mul_pow, div_pow, Real.sq_sqrt hD.le]; ring
  have e1 := cos_pair_sq_PPMM h
  have e2 := cos_pair_sq_PMMP h
  have e3 := cos_quad_eq_sqrtP h
  rw [← hu_def] at e1 e3
  rw [← hv_def] at e2 e3
  have hmul : (u + v) ^ 2 < 4 * z ^ 2 / ((1 - α ^ 2) * (1 - β ^ 2)) ↔
      (1 - α ^ 2) * (1 - β ^ 2) * (u + v) ^ 2 < 4 * z ^ 2 := by
    rw [lt_div_iff₀ hD]; constructor <;> intro hh <;> linarith
  rw [hσsq, hmul]
  have expand : (1 - α ^ 2) * (1 - β ^ 2) * (u + v) ^ 2 =
      (1 - α ^ 2) * (1 - β ^ 2) * u ^ 2 + (1 - α ^ 2) * (1 - β ^ 2) * v ^ 2 +
        2 * ((1 - α ^ 2) * (1 - β ^ 2) * (u * v)) := by ring
  rw [expand, e1, e2, e3]
  have hsum : ((1 + α) * (1 + β) - z) * ((1 - α) * (1 - β) - z) +
      ((1 + α) * (1 - β) - z) * ((1 - α) * (1 + β) - z) =
      2 * (1 - α ^ 2) * (1 - β ^ 2) - 4 * z + 2 * z ^ 2 := by ring
  have hR : thresholdR z α β = z ^ 2 + 2 * z - (1 - α ^ 2) * (1 - β ^ 2) := rfl
  have step : ((1 + α) * (1 + β) - z) * ((1 - α) * (1 - β) - z) +
      ((1 + α) * (1 - β) - z) * ((1 - α) * (1 + β) - z) + 2 * Real.sqrt (thresholdP z α β) <
      4 * z ^ 2 ↔ Real.sqrt (thresholdP z α β) < thresholdR z α β := by
    rw [hsum, hR]; constructor <;> intro hh <;> linarith
  have hP : 0 < thresholdP z α β := thresholdP_pos h
  rw [step, sqrt_lt_iff_aux, thresholdP_eq]
  have hz2 : 0 < 4 * z ^ 2 := by have := h.hz; positivity
  constructor
  · rintro ⟨hR, hP'⟩
    refine ⟨hR.le, ?_⟩
    have : 0 < 4 * z ^ 2 * thresholdE z α β := by linarith
    exact pos_of_mul_pos_right this hz2.le
  · rintro ⟨hR, hE⟩
    have hRpos : 0 < thresholdR z α β := by
      rcases lt_or_eq_of_le hR with hh | hh
      · exact hh
      · exfalso
        -- R = 0 with E > 0 gives P = -4z²E < 0, contradicting P ≥ 0
        have : thresholdP z α β < 0 := by rw [thresholdP_eq, ← hh]; nlinarith
        linarith
    refine ⟨hRpos, ?_⟩
    nlinarith

/-- `Φ > π ↔ 0 ≤ R ∧ 0 < E`. -/
theorem threshold_lt : π < Phi z α β ↔ 0 ≤ thresholdR z α β ∧ 0 < thresholdE z α β := by
  rw [pi_lt_Phi_iff h, uv_lt_iff h]

/-- `Φ = π ↔ 0 ≤ R ∧ E = 0`. -/
theorem threshold_eq : Phi z α β = π ↔ 0 ≤ thresholdR z α β ∧ thresholdE z α β = 0 := by
  have hle := threshold_le h
  have hlt := threshold_lt h
  constructor
  · intro heq
    have h1 : π ≤ Phi z α β := heq.symm.le
    have h2 : ¬ π < Phi z α β := by rw [heq]; exact lt_irrefl _
    rw [hle] at h1; rw [hlt] at h2
    push Not at h2
    exact ⟨h1.1, le_antisymm (h2 h1.1) h1.2⟩
  · rintro ⟨hR, hE⟩
    have h1 : π ≤ Phi z α β := hle.2 ⟨hR, hE.ge⟩
    have h2 : ¬ π < Phi z α β := by rw [hlt]; push Not; intro _; exact hE.le
    exact le_antisymm (not_lt.1 h2) h1

theorem threshold_lt' (hab : |α * β| ≤ z) : π < Phi z α β ↔ 0 < thresholdE z α β := by
  rw [threshold_lt h]
  exact ⟨fun hh => hh.2, fun hE => ⟨R_nonneg_of_E hab hE.le, hE⟩⟩

theorem threshold_eq' (hab : |α * β| ≤ z) : Phi z α β = π ↔ thresholdE z α β = 0 := by
  rw [threshold_eq h]
  exact ⟨fun hh => hh.2, fun hE => ⟨R_nonneg_of_E hab hE.ge, hE⟩⟩

theorem threshold_lt'' (hab : |α| + |β| ≤ 1) : π < Phi z α β ↔ 0 < thresholdE z α β := by
  rw [threshold_lt h]
  exact ⟨fun hh => hh.2, fun hE => ⟨R_nonneg_of_E' hab hE.le, hE⟩⟩

theorem threshold_eq'' (hab : |α| + |β| ≤ 1) : Phi z α β = π ↔ thresholdE z α β = 0 := by
  rw [threshold_eq h]
  exact ⟨fun hh => hh.2, fun hE => ⟨R_nonneg_of_E' hab hE.ge, hE⟩⟩

end strict

/-! ## Defect signs at the octahedron vertex, and the halfExcess handoff -/

section defect_signs

variable (x : OctVertex → ℝ) (v : OctVertex)

theorem defect_neg_iff (hv : 1 < x v) (h0 : 1 < x (octLink v 0)) (h1 : 1 < x (octLink v 1))
    (h2 : 1 < x (octLink v 2)) (h3 : 1 < x (octLink v 3)) :
    defect x v < 0 ↔
      0 ≤ thresholdR (cpZ (x v) (x (octLink v 0)) (x (octLink v 1)) (x (octLink v 2)) (x (octLink v 3)))
          (cpAlpha (x v) (x (octLink v 0)) (x (octLink v 2))) (cpBeta (x v) (x (octLink v 1)) (x (octLink v 3))) ∧
      0 < thresholdE (cpZ (x v) (x (octLink v 0)) (x (octLink v 1)) (x (octLink v 2)) (x (octLink v 3)))
          (cpAlpha (x v) (x (octLink v 0)) (x (octLink v 2))) (cpBeta (x v) (x (octLink v 1)) (x (octLink v 3))) := by
  rw [defect_eq_two_pi_sub_Phi x v hv h0 h1 h2 h3, ← threshold_lt (cp_firstQuadrant hv h0 h1 h2 h3)]
  constructor <;> intro hh <;> linarith

theorem defect_eq_zero_iff (hv : 1 < x v) (h0 : 1 < x (octLink v 0)) (h1 : 1 < x (octLink v 1))
    (h2 : 1 < x (octLink v 2)) (h3 : 1 < x (octLink v 3)) :
    defect x v = 0 ↔
      0 ≤ thresholdR (cpZ (x v) (x (octLink v 0)) (x (octLink v 1)) (x (octLink v 2)) (x (octLink v 3)))
          (cpAlpha (x v) (x (octLink v 0)) (x (octLink v 2))) (cpBeta (x v) (x (octLink v 1)) (x (octLink v 3))) ∧
      thresholdE (cpZ (x v) (x (octLink v 0)) (x (octLink v 1)) (x (octLink v 2)) (x (octLink v 3)))
          (cpAlpha (x v) (x (octLink v 0)) (x (octLink v 2))) (cpBeta (x v) (x (octLink v 1)) (x (octLink v 3))) = 0 := by
  rw [defect_eq_two_pi_sub_Phi x v hv h0 h1 h2 h3, ← threshold_eq (cp_firstQuadrant hv h0 h1 h2 h3)]
  constructor <;> intro hh <;> linarith

end defect_signs

section halfExcess_handoff

variable (x : OctVertex → ℝ) (v : OctVertex) {S T d e h : ℝ}

/-- The vertex data of D2: `x_v = (S+d)/2`, the link pair `(S±e)/2` at corners `0, 2`,
the link pair `(T±h)/2` at corners `1, 3`. -/
structure VertexData (x : OctVertex → ℝ) (v : OctVertex) (S T d e h : ℝ) : Prop where
  hv : x v = (S + d) / 2
  h0 : x (octLink v 0) = (S + e) / 2
  h2 : x (octLink v 2) = (S - e) / 2
  h1 : x (octLink v 1) = (T + h) / 2
  h3 : x (octLink v 3) = (T - h) / 2

/-- Under the vertex data, physical values `> 1`, and the bound `e h ≤ (S+d)² - 4`:
`halfExcess ≥ 0` gives `defect ≤ 0`. -/
theorem defect_nonpos_of_halfExcess_nonneg (hd : VertexData x v S T d e h)
    (hv : 1 < x v) (h0 : 1 < x (octLink v 0)) (h1 : 1 < x (octLink v 1))
    (h2 : 1 < x (octLink v 2)) (h3 : 1 < x (octLink v 3))
    (he : 0 ≤ e) (hh : 0 ≤ h) (hbound : e * h ≤ (S + d) ^ 2 - 4)
    (hE : 0 ≤ halfExcess S T d e (h ^ 2)) : defect x v ≤ 0 := by
  rw [defect_nonpos_iff x v hv h0 h1 h2 h3]
  rw [hd.hv, hd.h0, hd.h1, hd.h2, hd.h3] at *
  have hA : 0 < 2 * S + d := by linarith
  have hB : 0 < S + T + d := by linarith
  have hE' := hE
  rw [← thresholdE_eq_halfExcess hA.ne' hB.ne'] at hE'
  exact ⟨R_nonneg_of_E (cp_ab_le_z hA hB he hh hbound) hE', hE'⟩

theorem defect_neg_of_halfExcess_pos (hd : VertexData x v S T d e h)
    (hv : 1 < x v) (h0 : 1 < x (octLink v 0)) (h1 : 1 < x (octLink v 1))
    (h2 : 1 < x (octLink v 2)) (h3 : 1 < x (octLink v 3))
    (he : 0 ≤ e) (hh : 0 ≤ h) (hbound : e * h ≤ (S + d) ^ 2 - 4)
    (hE : 0 < halfExcess S T d e (h ^ 2)) : defect x v < 0 := by
  rw [defect_neg_iff x v hv h0 h1 h2 h3]
  rw [hd.hv, hd.h0, hd.h1, hd.h2, hd.h3] at *
  have hA : 0 < 2 * S + d := by linarith
  have hB : 0 < S + T + d := by linarith
  have hE' := hE
  rw [← thresholdE_eq_halfExcess hA.ne' hB.ne'] at hE'
  exact ⟨R_nonneg_of_E (cp_ab_le_z hA hB he hh hbound) hE'.le, hE'⟩

theorem defect_eq_zero_of_halfExcess_eq_zero (hd : VertexData x v S T d e h)
    (hv : 1 < x v) (h0 : 1 < x (octLink v 0)) (h1 : 1 < x (octLink v 1))
    (h2 : 1 < x (octLink v 2)) (h3 : 1 < x (octLink v 3))
    (he : 0 ≤ e) (hh : 0 ≤ h) (hbound : e * h ≤ (S + d) ^ 2 - 4)
    (hE : halfExcess S T d e (h ^ 2) = 0) : defect x v = 0 := by
  rw [defect_eq_zero_iff x v hv h0 h1 h2 h3]
  rw [hd.hv, hd.h0, hd.h1, hd.h2, hd.h3] at *
  have hA : 0 < 2 * S + d := by linarith
  have hB : 0 < S + T + d := by linarith
  have hE' := hE
  rw [← thresholdE_eq_halfExcess hA.ne' hB.ne'] at hE'
  exact ⟨R_nonneg_of_E (cp_ab_le_z hA hB he hh hbound) hE'.ge, hE'⟩

end halfExcess_handoff

/-! ## The concrete vertex `A_0` with the D2 data -/

section concrete

/-- The `x` vector of the D2 configuration at the vertex `A_0 = (0,false)`: pair 0 has
values `(S±d)/2`, pair 1 (the link corners `0, 2`) has `(S±e)/2`, pair 2 (the link
corners `1, 3`) has `(T±h)/2`. -/
def cpVertexX (S T d e h : ℝ) : OctVertex → ℝ := fun u =>
  match u with
  | (0, false) => (S + d) / 2
  | (0, true) => (S - d) / 2
  | (1, false) => (S + e) / 2
  | (1, true) => (S - e) / 2
  | (2, false) => (T + h) / 2
  | (2, true) => (T - h) / 2

theorem cpVertexX_vertexData (S T d e h : ℝ) :
    VertexData (cpVertexX S T d e h) (0, false) S T d e h where
  hv := rfl
  h0 := rfl
  h2 := rfl
  h1 := rfl
  h3 := rfl

/-- The D2a/D2d handoff at the concrete vertex `A_0`: `halfExcess ≥ 0` gives `defect ≤ 0`,
`> 0` gives `< 0`, `= 0` gives `= 0`, under the physical values `> 1` and the bound
`e h ≤ (S+d)² - 4`. -/
theorem defect_A0_nonpos_of_halfExcess_nonneg {S T d e h : ℝ}
    (hv : 1 < (S + d) / 2) (h0 : 1 < (S + e) / 2) (h1 : 1 < (T + h) / 2)
    (h2 : 1 < (S - e) / 2) (h3 : 1 < (T - h) / 2)
    (he : 0 ≤ e) (hh : 0 ≤ h) (hbound : e * h ≤ (S + d) ^ 2 - 4)
    (hE : 0 ≤ halfExcess S T d e (h ^ 2)) : defect (cpVertexX S T d e h) (0, false) ≤ 0 :=
  defect_nonpos_of_halfExcess_nonneg (cpVertexX S T d e h) (0, false) (cpVertexX_vertexData S T d e h)
    hv h0 h1 h2 h3 he hh hbound hE

theorem defect_A0_neg_of_halfExcess_pos {S T d e h : ℝ}
    (hv : 1 < (S + d) / 2) (h0 : 1 < (S + e) / 2) (h1 : 1 < (T + h) / 2)
    (h2 : 1 < (S - e) / 2) (h3 : 1 < (T - h) / 2)
    (he : 0 ≤ e) (hh : 0 ≤ h) (hbound : e * h ≤ (S + d) ^ 2 - 4)
    (hE : 0 < halfExcess S T d e (h ^ 2)) : defect (cpVertexX S T d e h) (0, false) < 0 :=
  defect_neg_of_halfExcess_pos (cpVertexX S T d e h) (0, false) (cpVertexX_vertexData S T d e h)
    hv h0 h1 h2 h3 he hh hbound hE

theorem defect_A0_eq_zero_of_halfExcess_eq_zero {S T d e h : ℝ}
    (hv : 1 < (S + d) / 2) (h0 : 1 < (S + e) / 2) (h1 : 1 < (T + h) / 2)
    (h2 : 1 < (S - e) / 2) (h3 : 1 < (T - h) / 2)
    (he : 0 ≤ e) (hh : 0 ≤ h) (hbound : e * h ≤ (S + d) ^ 2 - 4)
    (hE : halfExcess S T d e (h ^ 2) = 0) : defect (cpVertexX S T d e h) (0, false) = 0 :=
  defect_eq_zero_of_halfExcess_eq_zero (cpVertexX S T d e h) (0, false) (cpVertexX_vertexData S T d e h)
    hv h0 h1 h2 h3 he hh hbound hE

/-- D2a at the collision value: with `h² = collisionH2`, the physical bounds, and the
values `> 1`, the defect at `A_0` is `≤ 0`. -/
theorem defect_A0_nonpos_collision {S T d e h : ℝ} (hT : 2 < T) (hST : T ≤ S) (he : 0 ≤ e)
    (hed : e ≤ d) (hd : d < S - 2) (hh : 0 ≤ h) (hh2 : h ^ 2 = collisionH2 S T d e)
    (hv : 1 < (S + d) / 2) (h0 : 1 < (S + e) / 2) (h1 : 1 < (T + h) / 2)
    (h2 : 1 < (S - e) / 2) (h3 : 1 < (T - h) / 2) :
    defect (cpVertexX S T d e h) (0, false) ≤ 0 := by
  have hS : 2 ≤ S := by linarith
  have hb : h ^ 2 ≤ 2 * S ^ 2 + 8 := by rw [hh2]; exact collisionH2_le (by linarith) (by linarith) hST
  apply defect_A0_nonpos_of_halfExcess_nonneg hv h0 h1 h2 h3 he hh (eh_le_of_bounds hS he hed hh hb)
  rw [hh2]; exact collision_excess_nonneg S T d e hT hST he hed hd

/-- D2d on the on-chart wall: with `h² = wallH2 S T d p`, the defect at `A_0` (values
`(S + d + p)/2`, link `(S ± d)/2`, `(T ± h)/2`) is `< 0`. -/
theorem defect_A0_neg_wall {S T d p h : ℝ} (hT : 2 < T) (hST : T < S) (hd : 0 ≤ d) (hp : 0 < p)
    (hh : 0 ≤ h) (hh2 : h ^ 2 = wallH2 S T d p)
    (hv : 1 < (S + (d + p)) / 2) (h0 : 1 < (S + d) / 2) (h1 : 1 < (T + h) / 2)
    (h2 : 1 < (S - d) / 2) (h3 : 1 < (T - h) / 2) :
    defect (cpVertexX S T (d + p) d h) (0, false) < 0 := by
  have hS : 2 ≤ S := by linarith
  have hb : h ^ 2 ≤ 2 * S ^ 2 + 8 := by
    rw [hh2]; exact wallH2_le (by linarith) (by linarith) hST.le
  apply defect_A0_neg_of_halfExcess_pos hv h0 h1 h2 h3 hd hh
    (eh_le_of_bounds hS hd (by linarith) hh hb)
  rw [hh2]; exact wall_excess_pos S T d p hT hST hd hp

end concrete

end

end Packing.Octahedron
