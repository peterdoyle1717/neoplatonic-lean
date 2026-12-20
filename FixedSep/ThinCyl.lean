import FixedSep.LongCyl

/-!
# Short closing vectors and their cylinders (B3, Lemma T (ii), §0–§2)

G1 spec `notes/g1-specs/2026-10-30-fixedsep-thincyl.md`; informal proof `notes/b3-cylinder/lemma-T-ii.md` §0–§2.
`ShortClosing hP x k₀ t`: the development at `x` in frame `k₀` closes up along `t ≠ 0`, with `|t| < (2d − 4)/3` for a
lower bound `d` on the flat distance from `x` to the cone points. Such a `t` has `|t| ≥ s` under `FlatConeSeparated N s`
(`le_of_shortClosing`); a shortest one exists when any does (`exists_min_shortClosing`), and the development at a vertex
of degree 6 is then one-to-one on discs of radius `min ((d − 5)/3) (ℓ/2 − 1)` (`injOn_of_le_shortClosing`). A short
closing vector shortest in its frame is the period of a cylinder through `x` (`exists_cyl_of_shortClosing`), and the
cylinder is tall: by Claim H along a straight segment both heights of `x` exceed `|t| + √3`, and
`|t|² + 12 cStep t ≤ L₁ − L₀` (`cyl_tall`).
-/

set_option autoImplicit false

namespace FixedSep.ThinCyl

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart LatDev LatBand ConeChart DiscBound Deck Sweep
  NetDiscs LongCyl
open scoped Real

variable {N : Net}

/-! ## Short closing vectors (§0, §1) -/

/-- **A short closing vector** at `x` in frame `k₀`: the development at `x` closes up along `t ≠ 0`, and
`|t| < (2d - 4)/3` for a lower bound `d` on the flat distance from `x` to the cone points. -/
def ShortClosing (hP : N.IsPrimeSixNet) (x : Fin N.V) (k₀ : ℕ) (t : ℤ × ℤ) : Prop :=
  t ≠ 0 ∧ (devLabel N x k₀ t = x ∧ devLabel N x k₀ (t + ustep 0) = N.lv x k₀) ∧
    ∃ d : ℝ, (∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal d ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c)) ∧
      ‖latZ t‖ < (2 * d - 4) / 3

theorem deg_of_shortClosing {hP : N.IsPrimeSixNet} {x : Fin N.V} {k₀ : ℕ} {t : ℤ × ℤ}
    (h : ShortClosing hP x k₀ t) : N.deg x = 6 := by
  obtain ⟨-, -, d, hd, hlt⟩ := h
  by_contra hx
  have h0 := hd x hx
  rw [edist_self, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h0
  linarith [norm_nonneg (latZ t)]

/-- The nonzero lattice vectors of norm below `√7` are the sums `ustep j + ustep i` with `i ≠ j + 3`. -/
theorem exists_ustep_add_of_lt_seven {t : ℤ × ℤ} (ht : t ≠ 0)
    (hq : t.1 ^ 2 + t.1 * t.2 + t.2 ^ 2 < 7) : ∃ i j : Fin 6, i ≠ j + 3 ∧ t = ustep j + ustep i := by
  obtain ⟨a, b⟩ := t
  simp only at hq
  have ha1 : -3 < a := by nlinarith [sq_nonneg (a + 2 * b)]
  have ha2 : a < 3 := by nlinarith [sq_nonneg (a + 2 * b)]
  have hb1 : -3 < b := by nlinarith [sq_nonneg (2 * a + b)]
  have hb2 : b < 3 := by nlinarith [sq_nonneg (2 * a + b)]
  interval_cases a <;> interval_cases b <;> first | exact absurd rfl ht | decide | (norm_num at hq)

/-- **Lemma 1.** On a cone-free disc of radius `R > 1` about `x₀`, the development does not return to `x₀`
along a nonzero vector of norm below `√7`. -/
theorem devLabel_ne_of_lt_seven (h : N.IsTriSurface) {x₀ : Fin N.V} {k₀ : ℕ} (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R → N.deg v = 6)
    (hR : 1 < R) {t : ℤ × ℤ} (ht : t ≠ 0) (hq : t.1 ^ 2 + t.1 * t.2 + t.2 ^ 2 < 7) :
    devLabel N x₀ k₀ t ≠ x₀ := by
  obtain ⟨i, j, hij, rfl⟩ := exists_ustep_add_of_lt_seven ht hq
  intro e
  have hj : ‖latZ (ustep j)‖ < R := by rw [latZ_ustep, norm_ω_pow]; exact hR
  have hv := (good_devLabel (k₀ := k₀) h h6 hcone (ustep j) hj).1
  have hd := deg_devLabel (k₀ := k₀) h h6 hcone (ustep j) hj
  obtain ⟨m, -, hm⟩ := exists_lv_eq h.1 (isLatChart_meetFaces (k₀ := k₀) h h6 hcone) hv (h.2.1 _)
  have b1 := hm i.val
  have b2 := hm (j.val + 3)
  rw [Fin.cast_val_eq_self, e] at b1
  have e3 : ((j.val + 3 : ℕ) : Fin 6) = j + 3 := by simp
  rw [e3, ustep_add_ustep_add_three, devLabel_zero] at b2
  have b3 := b1.trans b2.symm
  rw [lv_eq_lv_iff h.1 (h.2.1 _), hd] at b3
  apply hij
  ext
  rw [Fin.val_add]
  have : (3 : Fin 6).val = 3 := rfl
  rw [this]
  omega

/-- Lemma 2's margin: at `|t| ≥ √7` a closing vector shorter than `(2d - 4)/3` meets `not_closing`'s margin. -/
theorem short_margin_arith {l d : ℝ} (hl0 : 0 ≤ l) (hl7 : 7 ≤ l ^ 2) (hl : l < (2 * d - 4) / 3) :
    (l / 2 + 1) ^ 2 + (l / (2 * √3) + 3) ^ 2 ≤ (d - 1) ^ 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  have hs2 : √3 < 2 := by nlinarith
  have e : l / (2 * √3) = √3 * l / 6 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-2 * l) * h3
  rw [e]
  have hsq : (√3 * l / 6) ^ 2 = l ^ 2 / 12 := by rw [div_pow, mul_pow, h3]; ring
  have hd : (3 * l + 2) / 2 ≤ d - 1 := by linarith
  have h2 : ((3 * l + 2) / 2) ^ 2 ≤ (d - 1) ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
  have hpos : 0 ≤ (2 - √3) * l := mul_nonneg (by linarith) hl0
  nlinarith [hsq, h2, hpos, hl7]

/-- **Lemmas 1 and 2**: a short closing vector has length at least `s`. -/
theorem le_of_shortClosing (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s) {x : Fin N.V}
    {k₀ : ℕ} {t : ℤ × ℤ} (h : ShortClosing hP x k₀ t) : s ≤ ‖latZ t‖ := by
  have h6 := deg_of_shortClosing h
  obtain ⟨ht0, hcl, d, hd, hlt⟩ := h
  have hn0 := norm_nonneg (latZ t)
  by_cases hq : t.1 ^ 2 + t.1 * t.2 + t.2 ^ 2 < 7
  · exact absurd hcl.1 (devLabel_ne_of_lt_seven (isTriSurface_of_isPrimeSixNet hP) h6
      (hcone_of_le_dist hP hd le_rfl) (by linarith) ht0 hq)
  · have h7 : (7 : ℝ) ≤ ‖latZ t‖ ^ 2 := by
      rw [sq_norm_latZ_eq]
      exact_mod_cast not_lt.1 hq
    exact le_of_closing hP hsep h6 hd ht0 (by linarith) (short_margin_arith hn0 h7 hlt) hcl

/-- **The minimum** (§1): if some vertex is thin, a shortest short closing vector over all vertices and frames. -/
theorem exists_min_shortClosing (hP : N.IsPrimeSixNet) (hex : ∃ x k₀ t, ShortClosing hP x k₀ t) :
    ∃ c x₀ k₀, ShortClosing hP x₀ k₀ c ∧ ∀ x k t, ShortClosing hP x k t → ‖latZ c‖ ≤ ‖latZ t‖ := by
  obtain ⟨x, k, t, ht⟩ := hex
  obtain ⟨c, -, ⟨x₀, k₀, hc⟩, hmin⟩ := exists_min_closing (p := fun t => ∃ x k, ShortClosing hP x k t)
    ⟨t, ht.1, x, k, ht⟩
  exact ⟨c, x₀, k₀, hc, fun x k t ht => hmin t ht.1 ⟨x, k, ht⟩⟩

/-- **The corollary** (repair 3's form): if every short closing vector has length at least `l`, the chart of a
vertex of degree 6 at flat distance at least `d` from the cone points is one-to-one on the disc of radius
`min ((d - 5)/3) (l/2 - 1)`, in every frame. -/
theorem injOn_of_le_shortClosing (hP : N.IsPrimeSixNet) {l : ℝ}
    (hmin : ∀ x k t, ShortClosing hP x k t → l ≤ ‖latZ t‖) {x : Fin N.V} (h6 : N.deg x = 6) {d : ℝ}
    (hd : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal d ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c))
    (k₀ : ℕ) :
    Set.InjOn (latChart hP.1 (devLabel N x k₀)) (Metric.ball 0 (min ((d - 5) / 3) (l / 2 - 1))) := by
  by_contra hni
  have h1 := min_le_left ((d - 5) / 3) (l / 2 - 1)
  have h2 := min_le_right ((d - 5) / 3) (l / 2 - 1)
  obtain ⟨t, ht0, htr, hc1, hc2⟩ := exists_close_of_not_injOn (isTriSurface_of_isPrimeSixNet hP) h6
    (hcone_of_le_dist hP hd le_rfl) (by linarith) hni
  have := hmin x k₀ t ⟨ht0, ⟨hc1, hc2⟩, d, hd, by linarith⟩
  linarith

/-- **The cylinder of a short closing vector** (`C*` and `C_y`, §1): a short closing vector `c` at `x`, shortest
among the short closing vectors at `x` in its frame, is the period of a cylinder with `σ 0 = x`. -/
theorem exists_cyl_of_shortClosing (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s) (hs : 4 ≤ s)
    {x : Fin N.V} {k₀ : ℕ} {c : ℤ × ℤ} (hc : ShortClosing hP x k₀ c)
    (hmin : ∀ t, ShortClosing hP x k₀ t → ‖latZ c‖ ≤ ‖latZ t‖) :
    ∃ (σ : ℤ × ℤ → Fin N.V) (L₀ L₁ : ℤ), IsCyl N σ c L₀ L₁ ∧ σ 0 = x := by
  have hsc := le_of_shortClosing hP hsep hc
  have h6 := deg_of_shortClosing hc
  obtain ⟨hc0, hcl, d, hd, hlt⟩ := hc
  have hd8 : 8 ≤ d := by linarith
  exact exists_cyl hP h6 (hcone_of_le_dist hP hd le_rfl) hc0 (by linarith)
    (thin_margin_arith (norm_nonneg _) hlt hd8) hcl (fun t ht h1 h2 => by
      by_contra hne
      have := hmin t ⟨hne, ⟨h1, h2⟩, d, hd, by linarith⟩
      linarith)

/-- At a thin vertex `y`: a shortest closing vector in the frame of a short one is short, and shortest among
the short ones in that frame. -/
theorem exists_min_at (hP : N.IsPrimeSixNet) {y : Fin N.V} {k : ℕ} {t : ℤ × ℤ} (ht : ShortClosing hP y k t) :
    ∃ c, ShortClosing hP y k c ∧ ∀ t', ShortClosing hP y k t' → ‖latZ c‖ ≤ ‖latZ t'‖ := by
  obtain ⟨ht0, htc, d, hd, hlt⟩ := ht
  obtain ⟨c, hc0, hcl, hmin⟩ := exists_min_closing (p := fun t => devLabel N y k t = y ∧
    devLabel N y k (t + ustep 0) = N.lv y k) ⟨t, ht0, htc⟩
  exact ⟨c, ⟨hc0, hcl, d, hd, lt_of_le_of_lt (hmin t ht0 htc) hlt⟩, fun t' ht' => hmin t' ht'.1 ht'.2.1⟩

/-! ## Claim H by a straight segment (§2) -/

theorem norm_latZ_le_cStep (c : ℤ × ℤ) : ‖latZ c‖ ≤ cStep c := by
  have hA : |c.1| ≤ cStep c := le_max_of_le_left (le_max_left _ _)
  have hB : |c.2| ≤ cStep c := le_max_of_le_left (le_max_right _ _)
  have hC : |c.1 + c.2| ≤ cStep c := le_max_right _ _
  have hM0 := cStep_nonneg c
  have key : c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 ≤ cStep c ^ 2 := by
    rcases le_total 0 (c.1 * c.2) with hp | hp
    · have e : |c.1 + c.2| * |c.1 + c.2| = (c.1 + c.2) * (c.1 + c.2) := abs_mul_abs_self _
      nlinarith [mul_le_mul hC hC (abs_nonneg _) hM0]
    · have e1 : |c.1| * |c.2| = -(c.1 * c.2) := by rw [← abs_mul, abs_of_nonpos hp]
      have e2 : |c.1| * |c.1| = c.1 * c.1 := abs_mul_abs_self _
      have e3 : |c.2| * |c.2| = c.2 * c.2 := abs_mul_abs_self _
      rcases le_total |c.1| |c.2| with h12 | h12
      · nlinarith [mul_le_mul_of_nonneg_right h12 (abs_nonneg c.1), mul_le_mul hB hB (abs_nonneg _) hM0]
      · nlinarith [mul_le_mul_of_nonneg_right h12 (abs_nonneg c.2), mul_le_mul hA hA (abs_nonneg _) hM0]
  have hsq : ‖latZ c‖ ^ 2 ≤ ((cStep c : ℤ) : ℝ) ^ 2 := by
    rw [sq_norm_latZ_eq]
    exact_mod_cast key
  exact le_of_sq_le_sq hsq (by exact_mod_cast hM0)

theorem bandY_ofReal_mul (c : ℤ × ℤ) (τ : ℝ) (w : ℂ) : bandY c ((τ : ℂ) * w) = τ * bandY c w := by
  simp only [bandY, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero]
  ring

/-- Along a unit step of largest level change, two labels of a cylinder at levels in `[L₀, L₁]` are at flat
distance at most `1`. -/
theorem cyl_edist_ustep_le (h : N.IsTriSurface) {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}
    (hC : IsCyl N σ c L₀ L₁) {i : Fin 6} (hi : cH c (ustep i) = cStep c) {p : ℤ × ℤ}
    (hp0 : L₀ ≤ cH c p) (hp1 : cH c p + cStep c ≤ L₁) :
    edist (N.vtxPt h.1 (σ p)) (N.vtxPt h.1 (σ (p + ustep i))) ≤ 1 := by
  have e : ustep (i + 5) + ustep (i + 1) = ustep i := by fin_cases i <;> decide
  have e5 : i + 5 + 1 = i := by fin_cases i <;> rfl
  have h5 := abs_cH_ustep_le c (i + 5)
  have h1 := abs_cH_ustep_le c (i + 1)
  have e' : cH c (ustep (i + 5)) + cH c (ustep (i + 1)) = cStep c := by rw [← cH_add, e, hi]
  have hM0 := cStep_nonneg c
  have hF : (sector p (i + 5)).1 ∈ cylFaces c L₀ L₁ := by
    refine ⟨isLatFace_sector p (i + 5), ?_⟩
    apply (forall_corner_sector (p := fun w => L₀ ≤ cH c w ∧ cH c w ≤ L₁) p (i + 5)).2
    have q1 := cH_add c p (ustep (i + 5))
    have q2 := cH_add c p (ustep (i + 5 + 1))
    rw [e5, hi] at q2
    obtain ⟨a1, a2⟩ := abs_le.1 h5
    obtain ⟨b1, b2⟩ := abs_le.1 h1
    refine ⟨⟨hp0, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
    rw [e5]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨c0, -, c2⟩ := corner_sector p (i + 5)
  have hE := edist_latChart_of_face h.1 hC.chart hF (inLatFace_corner _ (sector p (i + 5)).2)
    (inLatFace_corner _ ((sector p (i + 5)).2 + 2))
  rw [c0, c2, e5, latChart_latZ_vtxPt, latChart_latZ_vtxPt] at hE
  rw [hE, edist_dist, dist_eq_norm, latZ_add, sub_add_cancel_left, norm_neg, latZ_ustep, norm_ω_pow,
    ENNReal.ofReal_one]

/-- **Claim H** (by a straight segment): if every cone point is at flat distance at least `d` from `σ 0`, then
`0` lies at height at least `d - |c|/2 - 2 + √3` above the bottom of the cylinder. -/
theorem cyl_dist_le_ht (h : N.IsTriSurface) {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}
    (hC : IsCyl N σ c L₀ L₁) {d : ℝ}
    (hd : ∀ o : Fin N.V, N.deg o ≠ 6 → ENNReal.ofReal d ≤ edist (N.vtxPt h.1 (σ 0)) (N.vtxPt h.1 o)) :
    d ≤ √3 * ((cH c 0 : ℝ) - L₀) / (2 * ‖latZ c‖) + ‖latZ c‖ / 2 + 2 - √3 := by
  have hc := norm_latZ_pos hC.ne
  obtain ⟨i, hi⟩ := exists_ustep_cH_eq c
  have hM := norm_latZ_le_cStep c
  have hM0 := cStep_pos hC.ne
  obtain ⟨hz0, hz1⟩ := hC.zero
  obtain ⟨w₀, hw₀, hw₀6⟩ := hC.bot
  have hs0 : 0 < √3 := by positivity
  have hs1 : 1 ≤ √3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  set q : ℝ := √3 / (2 * ‖latZ c‖) with hq
  have hq0 : 0 < q := by positivity
  have hqY : ∀ u : ℤ × ℤ, bandY c (latZ u) = q * cH c u := fun u => by rw [bandY_latZ, hq]; ring
  have hqM : √3 / 2 ≤ q * cStep c := by
    rw [hq, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hM hs0.le]
  set n : ℤ := bandShift c (w₀ + ustep i + ustep i)
  set p₀ : ℤ × ℤ := w₀ - n • c with hp₀
  set p₁ : ℤ × ℤ := p₀ + ustep i with hp₁
  set v : ℤ × ℤ := p₁ + ustep i with hv
  have ev : v = w₀ + ustep i + ustep i - n • c := by rw [hv, hp₁, hp₀]; abel
  have hl0 : cH c p₀ = L₀ := by
    rw [hp₀, sub_eq_add_neg, cH_add, ← neg_smul, cH_zsmul, cH_self, hw₀]; ring
  have hl1 : cH c p₁ = L₀ + cStep c := by rw [hp₁, cH_add, hl0, hi]
  have hlv : cH c v = L₀ + 2 * cStep c := by rw [hv, cH_add, hl1, hi]; ring
  have hσ0 : σ p₀ = σ w₀ := by
    rw [hp₀, sub_eq_add_neg, ← neg_smul]
    exact hC.per_zsmul w₀ (-n)
  -- the segment from `0` to `latZ v`
  have hX : |bandX c (latZ v)| ≤ ‖latZ c‖ / 2 := by rw [ev]; exact abs_bandX_rep_le hc _
  have hYv : bandY c (latZ v) = q * (L₀ + 2 * cStep c) := by rw [hqY, hlv]; push_cast; ring
  have hYv0 : q * ((L₀ : ℝ) + 2 * cStep c) ≤ 0 := by
    have : (L₀ : ℝ) + 2 * cStep c ≤ 0 := by exact_mod_cast hz0
    nlinarith
  have hnv : ‖latZ v‖ ≤ ‖latZ c‖ / 2 - q * (L₀ + 2 * cStep c) := by
    have e := sq_norm_eq_band hc (latZ v)
    rw [hYv] at e
    have hX2 := sq_le_sq' (abs_le.1 hX).1 (abs_le.1 hX).2
    have : ‖latZ v‖ ^ 2 ≤ (‖latZ c‖ / 2 - q * (L₀ + 2 * cStep c)) ^ 2 := by
      nlinarith [mul_nonneg (norm_nonneg (latZ c)) (neg_nonneg.2 hYv0)]
    exact le_of_sq_le_sq this (by linarith [norm_nonneg (latZ c)])
  have hseg := edist_latChart_le h.1 hC.chart (w := latZ 0) (w' := latZ v) (by
    intro F hF τ₁ τ₂ h1 h12 h2 hF1 _
    refine ⟨hF, fun j => ?_⟩
    have hb := (abs_bandY_le hc _).trans (norm_corner_sub_le_of_inLatFace hF hF1 j)
    rw [bandY_sub, segPt, latZ_zero, zero_add, sub_zero, bandY_ofReal_mul, hYv, hqY] at hb
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    have hτ1 : τ₁ ≤ 1 := by linarith
    have k1 : q * (L₀ : ℝ) ≤ q * cH c (corner F j) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hτ1) (neg_nonneg.2 hYv0)]
    have k2 : q * (cH c (corner F j) : ℝ) ≤ q * L₁ := by
      have : (2 * cStep c : ℝ) ≤ L₁ := by exact_mod_cast hz1
      nlinarith [mul_nonneg h1 (neg_nonneg.2 hYv0)]
    have k1' := le_of_mul_le_mul_left k1 hq0
    have k2' := le_of_mul_le_mul_left k2 hq0
    exact ⟨by exact_mod_cast k1', by exact_mod_cast k2'⟩)
  rw [latChart_latZ_vtxPt, latChart_latZ_vtxPt, edist_dist, dist_eq_norm, latZ_zero, zero_sub, norm_neg] at hseg
  -- the two steps from `v` down to `p₀`
  have hs1' := cyl_edist_ustep_le h hC hi (p := p₁) (by rw [hl1]; linarith) (by rw [hl1]; linarith)
  have hs0' := cyl_edist_ustep_le h hC hi (p := p₀) (by rw [hl0]) (by rw [hl0]; linarith)
  rw [← hp₁, edist_comm] at hs0'
  rw [← hv, edist_comm] at hs1'
  have htri : edist (N.vtxPt h.1 (σ 0)) (N.vtxPt h.1 (σ w₀)) ≤ ENNReal.ofReal (‖latZ v‖ + 2) := by
    rw [← hσ0]
    calc edist (N.vtxPt h.1 (σ 0)) (N.vtxPt h.1 (σ p₀))
        ≤ edist (N.vtxPt h.1 (σ 0)) (N.vtxPt h.1 (σ v)) + edist (N.vtxPt h.1 (σ v)) (N.vtxPt h.1 (σ p₁)) +
          edist (N.vtxPt h.1 (σ p₁)) (N.vtxPt h.1 (σ p₀)) :=
          (edist_triangle _ (N.vtxPt h.1 (σ p₁)) _).trans
            (add_le_add (edist_triangle _ (N.vtxPt h.1 (σ v)) _) le_rfl)
      _ ≤ ENNReal.ofReal ‖latZ v‖ + 1 + 1 := add_le_add (add_le_add hseg hs1') hs0'
      _ = ENNReal.ofReal (‖latZ v‖ + 2) := by
          rw [ENNReal.ofReal_add (norm_nonneg _) zero_le_two, ENNReal.ofReal_ofNat, add_assoc,
            one_add_one_eq_two]
  have hdv := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((hd (σ w₀) hw₀6).trans htri)
  have e0 : √3 * ((cH c 0 : ℝ) - L₀) / (2 * ‖latZ c‖) = -(q * L₀) := by
    rw [hq, show cH c 0 = 0 by simp [cH]]; push_cast; ring
  have e1 : q * ((L₀ : ℝ) + 2 * cStep c) = q * L₀ + 2 * (q * cStep c) := by ring
  rw [e1] at hnv
  rw [e0]
  linarith

/-- Claim H at the top end. -/
theorem cyl_dist_le_ht_top (h : N.IsTriSurface) {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}
    (hC : IsCyl N σ c L₀ L₁) {d : ℝ}
    (hd : ∀ o : Fin N.V, N.deg o ≠ 6 → ENNReal.ofReal d ≤ edist (N.vtxPt h.1 (σ 0)) (N.vtxPt h.1 o)) :
    d ≤ √3 * ((L₁ : ℝ) - cH c 0) / (2 * ‖latZ c‖) + ‖latZ c‖ / 2 + 2 - √3 := by
  have e := cyl_dist_le_ht h hC.flip hd
  rw [cH_neg_left, latZ_neg, norm_neg] at e
  push_cast at e
  have e' : (-(cH c 0 : ℝ) - -(L₁ : ℝ)) = (L₁ : ℝ) - cH c 0 := by ring
  rwa [e'] at e

/-- **Claim H's consequences**: the cylinder through a vertex with a short period is tall. Both heights of `0`
exceed `|c| + √3`, so `0 ∈ cylIn 2` and the cylinder has T4's height `|c|² + 12 cStep c ≤ L₁ - L₀`. -/
theorem cyl_tall (h : N.IsTriSurface) {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}
    (hC : IsCyl N σ c L₀ L₁) {d : ℝ}
    (hd : ∀ o : Fin N.V, N.deg o ≠ 6 → ENNReal.ofReal d ≤ edist (N.vtxPt h.1 (σ 0)) (N.vtxPt h.1 o))
    (hcd : ‖latZ c‖ < (2 * d - 4) / 3) (hc8 : 8 ≤ ‖latZ c‖) :
    ‖latZ c‖ + √3 < √3 * ((cH c 0 : ℝ) - L₀) / (2 * ‖latZ c‖) ∧
      ‖latZ c‖ + √3 < √3 * ((L₁ : ℝ) - cH c 0) / (2 * ‖latZ c‖) ∧
      cylIn c L₀ L₁ 2 0 ∧ c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 + 12 * cStep c ≤ L₁ - L₀ := by
  have hc := norm_latZ_pos hC.ne
  have h0 := cyl_dist_le_ht h hC hd
  have h1 := cyl_dist_le_ht_top h hC hd
  have hs0 : 0 < √3 := by positivity
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsu : √3 < 1.7321 := by nlinarith
  have hsl : 1.732 < √3 := by nlinarith
  have hA : ‖latZ c‖ + √3 < √3 * ((cH c 0 : ℝ) - L₀) / (2 * ‖latZ c‖) := by linarith
  have hB : ‖latZ c‖ + √3 < √3 * ((L₁ : ℝ) - cH c 0) / (2 * ‖latZ c‖) := by linarith
  refine ⟨hA, hB, cylIn_of_ht hc (by norm_num) (by push_cast; linarith) (by push_cast; linarith), ?_⟩
  have hS := sqrt3_mul_cStep_le hc
  have hsum : √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) > 2 * ‖latZ c‖ + 2 * √3 := by
    have e : √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) = √3 * ((cH c 0 : ℝ) - L₀) / (2 * ‖latZ c‖) +
        √3 * ((L₁ : ℝ) - cH c 0) / (2 * ‖latZ c‖) := by ring
    rw [e]
    linarith
  rw [gt_iff_lt, lt_div_iff₀ (by positivity)] at hsum
  have hsq := sq_norm_latZ_eq c
  have hl0 : 0 ≤ ‖latZ c‖ := norm_nonneg _
  have key : √3 * ‖latZ c‖ ^ 2 + 24 * ‖latZ c‖ ≤ 4 * ‖latZ c‖ ^ 2 + 4 * √3 * ‖latZ c‖ := by
    nlinarith [mul_nonneg hl0 (show (0 : ℝ) ≤ ‖latZ c‖ - 8 by linarith),
      mul_nonneg (mul_nonneg hl0 (show (0 : ℝ) ≤ ‖latZ c‖ - 4 by linarith)) (show (0 : ℝ) ≤ 1.7321 - √3 by linarith)]
  have hR : √3 * (((c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 + 12 * cStep c : ℤ) : ℝ)) ≤ √3 * (((L₁ - L₀ : ℤ) : ℝ)) := by
    rw [Int.cast_add, ← hsq]
    push_cast
    nlinarith [hsum, hS, key]
  exact_mod_cast le_of_mul_le_mul_left hR hs0

end

end FixedSep.ThinCyl
