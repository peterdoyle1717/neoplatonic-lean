import FixedSep.Seam

/-!
# The edge form of (U5) and the star hypotheses of the seam lemma (C4c part 3a)

(U5) writes the uniformizer on a long flat cylinder as `Z′ = exp(λ₀ + 2πiεz/ℓ + Λ)` with `Λ` small.
Along an edge `[w, w + e]` of length at most `ℓ/(32π)` this gives the proof's edge form
`Z(w + e) − Z(w) = μ(E(w + e) − E(w))(1 + ρ)` with `E(z) = exp(2πiεz/ℓ)`, `μ = ℓe^{λ₀}/(2πiε)` and
`|ρ| ≤ (5/2) sup|Λ|` (`edge_form`). Read on the lattice through the strip coordinate `stripPt`, the
triangle of a lattice star is then positively oriented and its angle at the centre is within
`13 sup|Λ|` of the model's (`seam_star_of_cyl`): the hypotheses `hZccw` and `hZang` of
`seam_lemma`, star by star.
-/

set_option autoImplicit false

namespace FixedSep.EdgeForm

noncomputable section

open FixedSep Complex Seam
open scoped Real

/-! ## The edge form -/

/-- The model exponential of (U5) in the strip coordinate, `E(z) = exp(2πiεz/ℓ)`. -/
def cylE (ℓ : ℝ) (ε : ℤ) (z : ℂ) : ℂ := cexp (2 * π * I * ε * z / ℓ)

/-- The multiplier `μ = ℓ e^{λ₀}/(2πiε)` of the edge form, so that `(μ E)′ = e^{λ₀} E`. -/
def cylMu (ℓ : ℝ) (ε : ℤ) (lam₀ : ℂ) : ℂ := ℓ * cexp lam₀ / (2 * π * I * ε)

/-- (U5)'s representation on a set `s`: at each point of `s`, `G` is differentiable with
`G′ = exp(λ₀ + 2πiεz/ℓ + Λ)`, and `‖Λ‖ ≤ δ`. -/
def CylRep (G Λ : ℂ → ℂ) (lam₀ : ℂ) (ℓ : ℝ) (ε : ℤ) (δ : ℝ) (s : Set ℂ) : Prop :=
  ∀ z ∈ s, DifferentiableAt ℂ G z ∧ deriv G z = cexp (lam₀ + 2 * π * I * ε * z / ℓ + Λ z) ∧
    ‖Λ z‖ ≤ δ

theorem intSign_ne_zero {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : (ε : ℂ) ≠ 0 := by
  rcases hε with rfl | rfl <;> norm_num

theorem norm_intSign {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : ‖(ε : ℂ)‖ = 1 := by
  rcases hε with rfl | rfl <;> simp

theorem hasDerivAt_cylE (ℓ : ℝ) (ε : ℤ) (z : ℂ) :
    HasDerivAt (cylE ℓ ε) (2 * π * I * ε / ℓ * cylE ℓ ε z) z := by
  have h := ((hasDerivAt_id z).const_mul (2 * π * I * ε / ℓ)).cexp
  have e : (fun x => cexp (2 * π * I * ε / ℓ * id x)) = cylE ℓ ε := by
    funext x; unfold cylE; congr 1; simp only [id]; ring
  rw [e] at h
  convert h using 1
  unfold cylE; simp only [id, mul_one]; rw [mul_comm]; congr 2; ring

theorem cylE_add (ℓ : ℝ) (ε : ℤ) (w e : ℂ) :
    cylE ℓ ε (w + e) = cylE ℓ ε w * cexp (2 * π * I * ε * e / ℓ) := by
  unfold cylE; rw [← Complex.exp_add]; congr 1; ring

theorem norm_twoPiI_div {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {ℓ : ℝ} (hℓ0 : 0 < ℓ) (e : ℂ) :
    ‖2 * π * I * ε * e / ℓ‖ = 2 * π * ‖e‖ / ℓ := by
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_intSign hε, Complex.norm_I,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, abs_of_pos hℓ0]
  norm_num

theorem norm_cexp_le_exp_norm (u : ℂ) : ‖cexp u‖ ≤ Real.exp ‖u‖ := by
  rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (Complex.re_le_norm u)

theorem exp_sixteenth_le : Real.exp (1 / 16) ≤ 9 / 8 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := 1 / 16) (by norm_num [abs_of_pos])
  have := (abs_le.1 h).2
  linarith

/-- **The edge form of (U5).** If `G` has (U5)'s representation with `‖Λ‖ ≤ δ ≤ 1` on the segment
`[w, w + e]` and `32π‖e‖ ≤ ℓ`, then `G(w + e) − G(w)` is `μ(E(w + e) − E(w))` up to the relative
error `(5/2) δ`. -/
theorem edge_form {G Λ : ℂ → ℂ} {lam₀ w e : ℂ} {ℓ δ : ℝ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hℓ0 : 0 < ℓ) (he : 32 * π * ‖e‖ ≤ ℓ) (hδ : δ ≤ 1)
    (hG : CylRep G Λ lam₀ ℓ ε δ (segment ℝ w (w + e))) :
    ‖(G (w + e) - G w) - cylMu ℓ ε lam₀ * (cylE ℓ ε (w + e) - cylE ℓ ε w)‖ ≤
      5 / 2 * δ * ‖cylMu ℓ ε lam₀ * (cylE ℓ ε (w + e) - cylE ℓ ε w)‖ := by
  have hπ := Real.pi_pos
  have hε0 := intSign_ne_zero hε
  have hℓc : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ0.ne'
  have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hG w (left_mem_segment ℝ w (w + e))).2.2
  have hx : ‖2 * π * I * ε * e / ℓ‖ ≤ 1 / 16 := by
    rw [norm_twoPiI_div hε hℓ0, div_le_iff₀ hℓ0]; linarith
  -- the derivative of `F = G − μE` is `e^{λ₀} E (e^Λ − 1)`
  have hderiv : ∀ z ∈ segment ℝ w (w + e),
      HasDerivAt (fun z => G z - cylMu ℓ ε lam₀ * cylE ℓ ε z)
        (cexp lam₀ * cylE ℓ ε z * (cexp (Λ z) - 1)) z := by
    intro z hz
    obtain ⟨hd, hD, -⟩ := hG z hz
    have h1 := hd.hasDerivAt
    rw [hD] at h1
    have h2 := (hasDerivAt_cylE ℓ ε z).const_mul (cylMu ℓ ε lam₀)
    convert h1.sub h2 using 1
    rw [Complex.exp_add, Complex.exp_add]
    unfold cylE cylMu
    field_simp
  -- `|E|` moves by at most the factor `e^{1/16} ≤ 9/8` along the segment
  have hE : ∀ z ∈ segment ℝ w (w + e), ‖cylE ℓ ε z‖ ≤ ‖cylE ℓ ε w‖ * (9 / 8) := by
    intro z hz
    have hz' : cylE ℓ ε z = cylE ℓ ε w * cexp (2 * π * I * ε * (z - w) / ℓ) := by
      rw [← cylE_add, add_sub_cancel]
    rw [hz', norm_mul]
    gcongr
    calc ‖cexp (2 * π * I * ε * (z - w) / ℓ)‖ ≤ Real.exp ‖2 * π * I * ε * (z - w) / ℓ‖ :=
          norm_cexp_le_exp_norm _
      _ ≤ Real.exp (1 / 16) := by
          refine Real.exp_le_exp.2 ?_
          rw [norm_twoPiI_div hε hℓ0, div_le_iff₀ hℓ0]
          have := norm_sub_le_of_mem_segment hz
          rw [add_sub_cancel_left] at this
          nlinarith
      _ ≤ 9 / 8 := exp_sixteenth_le
  have hbd : ∀ z ∈ segment ℝ w (w + e),
      ‖deriv (fun z => G z - cylMu ℓ ε lam₀ * cylE ℓ ε z) z‖ ≤
        ‖cexp lam₀‖ * (‖cylE ℓ ε w‖ * (9 / 8)) * (2 * δ) := by
    intro z hz
    rw [(hderiv z hz).deriv, norm_mul, norm_mul]
    have hΛ := (hG z hz).2.2
    have h1 : ‖cexp (Λ z) - 1‖ ≤ 2 * δ :=
      (Complex.norm_exp_sub_one_le (hΛ.trans hδ)).trans (by linarith)
    gcongr
    exact hE z hz
  have hmvt := (convex_segment w (w + e)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hderiv z hz).differentiableAt) hbd
    (left_mem_segment ℝ w (w + e)) (right_mem_segment ℝ w (w + e))
  have e1 : (G (w + e) - cylMu ℓ ε lam₀ * cylE ℓ ε (w + e)) - (G w - cylMu ℓ ε lam₀ * cylE ℓ ε w) =
      (G (w + e) - G w) - cylMu ℓ ε lam₀ * (cylE ℓ ε (w + e) - cylE ℓ ε w) := by ring
  simp only at hmvt
  rw [e1, add_sub_cancel_left] at hmvt
  -- the model chord has length at least `(15/16) |e^{λ₀}| |E(w)| ‖e‖`
  have hlow : 15 / 16 * (‖cexp lam₀‖ * ‖cylE ℓ ε w‖ * ‖e‖) ≤
      ‖cylMu ℓ ε lam₀ * (cylE ℓ ε (w + e) - cylE ℓ ε w)‖ := by
    have hm : cylMu ℓ ε lam₀ * (cylE ℓ ε (w + e) - cylE ℓ ε w) =
        cylMu ℓ ε lam₀ * cylE ℓ ε w * (cexp (2 * π * I * ε * e / ℓ) - 1) := by
      rw [cylE_add]; ring
    have hcm : ‖cylMu ℓ ε lam₀‖ = ℓ * ‖cexp lam₀‖ / (2 * π) := by
      unfold cylMu
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_intSign hε, Complex.norm_I,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hπ, abs_of_pos hℓ0]
      norm_num
    have hq := norm_exp_sub_one_ge (hx.trans (by norm_num))
    rw [norm_twoPiI_div hε hℓ0] at hq hx
    rw [hm, norm_mul, norm_mul, hcm]
    have hy : 15 / 16 * (2 * π * ‖e‖ / ℓ) ≤ ‖cexp (2 * π * I * ε * e / ℓ) - 1‖ := by
      have h0 : 0 ≤ 2 * π * ‖e‖ / ℓ := by positivity
      nlinarith
    have hK : 0 ≤ ℓ * ‖cexp lam₀‖ / (2 * π) * ‖cylE ℓ ε w‖ := by positivity
    calc 15 / 16 * (‖cexp lam₀‖ * ‖cylE ℓ ε w‖ * ‖e‖) =
          ℓ * ‖cexp lam₀‖ / (2 * π) * ‖cylE ℓ ε w‖ * (15 / 16 * (2 * π * ‖e‖ / ℓ)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hy hK
  have hK0 : 0 ≤ ‖cexp lam₀‖ * ‖cylE ℓ ε w‖ * ‖e‖ := by positivity
  calc _ ≤ ‖cexp lam₀‖ * (‖cylE ℓ ε w‖ * (9 / 8)) * (2 * δ) * ‖e‖ := hmvt
    _ = 9 / 4 * δ * (‖cexp lam₀‖ * ‖cylE ℓ ε w‖ * ‖e‖) := by ring
    _ ≤ 5 / 2 * δ * (15 / 16 * (‖cexp lam₀‖ * ‖cylE ℓ ε w‖ * ‖e‖)) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

/-! ## The star of the model and the comparison of two chords -/

/-- The model's two chords from a star centre: for `‖x‖ = κ ≤ 1/16`, `e^x − 1 ≠ 0` and
`(e^{ωx} − 1)/(e^x − 1)` is within `(32/15) κ` of `ω`. -/
theorem model_ratio {x : ℂ} {κ : ℝ} (hx : ‖x‖ = κ) (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 16) :
    cexp x - 1 ≠ 0 ∧ ‖(cexp (ω * x) - 1) / (cexp x - 1) - ω‖ ≤ 32 / 15 * κ := by
  have hωx : ‖ω * x‖ = κ := by rw [norm_mul, norm_ω, one_mul, hx]
  have h1 := Complex.norm_exp_sub_one_sub_id_le (x := x) (by rw [hx]; linarith)
  have h2 := Complex.norm_exp_sub_one_sub_id_le (x := ω * x) (by rw [hωx]; linarith)
  have hlow := norm_exp_sub_one_ge (x := x) (by rw [hx]; linarith)
  rw [hx] at h1 hlow
  rw [hωx] at h2
  have hpos : 15 / 16 * κ ≤ ‖cexp x - 1‖ := by nlinarith
  have hne : cexp x - 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hpos; linarith
  refine ⟨hne, ?_⟩
  have e : (cexp (ω * x) - 1) / (cexp x - 1) - ω =
      ((cexp (ω * x) - 1 - ω * x) - ω * (cexp x - 1 - x)) / (cexp x - 1) := by
    field_simp; ring
  rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]
  have hn : ‖(cexp (ω * x) - 1 - ω * x) - ω * (cexp x - 1 - x)‖ ≤ 2 * κ ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_ω, one_mul]; linarith
  calc _ ≤ 2 * κ ^ 2 := hn
    _ = 32 / 15 * κ * (15 / 16 * κ) := by ring
    _ ≤ 32 / 15 * κ * ‖cexp x - 1‖ := by gcongr

theorem arcsin_le_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.arcsin t ≤ π / 2 * t := by
  have hπ := Real.pi_pos
  have ha0 : 0 ≤ Real.arcsin t := Real.arcsin_nonneg.2 h0
  have hs := Real.mul_le_sin ha0 (Real.arcsin_le_pi_div_two t)
  rw [Real.sin_arcsin (by linarith) h1] at hs
  have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ π / 2)
  calc Real.arcsin t = π / 2 * (2 / π * Real.arcsin t) := by field_simp
    _ ≤ π / 2 * t := this

theorem abs_arcsin_le {y : ℝ} (hy : |y| ≤ 1) : |Real.arcsin y| ≤ π / 2 * |y| := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.arcsin_nonneg.2 h)]
    exact arcsin_le_mul h (by rwa [abs_of_nonneg h] at hy)
  · rw [abs_of_nonpos h, abs_of_nonpos (Real.arcsin_nonpos.2 h), ← Real.arcsin_neg]
    exact arcsin_le_mul (by linarith) (by rwa [abs_of_nonpos h] at hy)

/-- `|arg q| ≤ (π/2) t/(1 − t)` when `‖q − 1‖ ≤ t < 1`. -/
theorem abs_arg_le {q : ℂ} {t : ℝ} (hq : ‖q - 1‖ ≤ t) (ht : t < 1) :
    |arg q| ≤ π / 2 * (t / (1 - t)) := by
  have hπ := Real.pi_pos
  have hre : 0 ≤ q.re := by
    have := (abs_le.1 ((Complex.abs_re_le_norm (q - 1)).trans hq)).1
    simp only [Complex.sub_re, Complex.one_re] at this; linarith
  have hn : 1 - t ≤ ‖q‖ := by
    have h := norm_sub_norm_le (1 : ℂ) q
    rw [norm_one, norm_sub_rev] at h; linarith
  have hnq : 0 < ‖q‖ := by linarith
  have him : |q.im| ≤ t := by
    have := Complex.abs_im_le_norm (q - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at this; linarith
  have hy1 : |q.im / ‖q‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hnq, div_le_one hnq]; exact Complex.abs_im_le_norm q
  have hyt : |q.im / ‖q‖| ≤ t / (1 - t) := by
    rw [abs_div, abs_of_pos hnq]
    exact div_le_div₀ ((abs_nonneg _).trans him) him (by linarith) hn
  rw [Complex.arg_of_re_nonneg hre]
  exact (abs_arcsin_le hy1).trans (mul_le_mul_of_nonneg_left hyt (by positivity))

/-- **Two chords near the model's.** If the chords `a, b` from a star centre are within relative
distance `τ ≤ 1/8` of model chords `a', b'` whose ratio is within `2/15` of `ω`, then both pairs turn
counterclockwise and their angles differ by at most `(8π/5) τ`. -/
theorem ratio_ccw_arg {a b a' b' : ℂ} {τ : ℝ} (hτ : τ ≤ 1 / 8) (ha' : a' ≠ 0)
    (hr : ‖b' / a' - ω‖ ≤ 2 / 15) (ha : ‖a - a'‖ ≤ τ * ‖a'‖) (hb : ‖b - b'‖ ≤ τ * ‖b'‖) :
    0 < (b / a).im ∧ 0 < (b' / a').im ∧ |arg (b / a) - arg (b' / a')| ≤ 8 * π / 5 * τ := by
  have hπ := Real.pi_pos
  have hna' : 0 < ‖a'‖ := norm_pos_iff.2 ha'
  have hτ0 : 0 ≤ τ := by
    by_contra h
    push Not at h
    have : τ * ‖a'‖ < 0 := mul_neg_of_neg_of_pos h hna'
    linarith [norm_nonneg (a - a')]
  have hs3 : (1.73 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hnr : ‖b' / a'‖ ≤ 17 / 15 := by
    have := norm_sub_norm_le (b' / a') ω; rw [norm_ω] at this; linarith
  have hr0 : b' / a' ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg, norm_ω] at hr; linarith
  have hb' : b' ≠ 0 := by
    intro h; rw [h, zero_div] at hr0; exact hr0 rfl
  have hnb' : 0 < ‖b'‖ := norm_pos_iff.2 hb'
  -- relative errors `ρa`, `ρb`
  obtain ⟨ρa, hρa⟩ : ∃ ρ : ℂ, ρ = (a - a') / a' := ⟨_, rfl⟩
  obtain ⟨ρb, hρb⟩ : ∃ ρ : ℂ, ρ = (b - b') / b' := ⟨_, rfl⟩
  have nρa : ‖ρa‖ ≤ τ := by rw [hρa, norm_div, div_le_iff₀ hna']; exact ha
  have nρb : ‖ρb‖ ≤ τ := by rw [hρb, norm_div, div_le_iff₀ hnb']; exact hb
  have ea : a = a' * (1 + ρa) := by rw [hρa]; field_simp; ring
  have eb : b = b' * (1 + ρb) := by rw [hρb]; field_simp; ring
  have h1a : 7 / 8 ≤ ‖1 + ρa‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-ρa)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith
  have h1a0 : 1 + ρa ≠ 0 := by
    intro h; rw [h, norm_zero] at h1a; linarith
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = (1 + ρb) / (1 + ρa) := ⟨_, rfl⟩
  have hba : b / a = b' / a' * q := by
    rw [ea, eb, hq]; field_simp
  have hq1 : ‖q - 1‖ ≤ 16 / 7 * τ := by
    have e : q - 1 = (ρb - ρa) / (1 + ρa) := by rw [hq]; field_simp; ring
    rw [e, norm_div, div_le_iff₀ (by linarith)]
    have := norm_sub_le ρb ρa
    nlinarith
  have hq0 : q ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg, norm_one] at hq1; linarith
  -- both ratios lie in the upper half plane
  have hIm' : 0 < (b' / a').im := by
    have := (abs_le.1 ((Complex.abs_im_le_norm (b' / a' - ω)).trans hr)).1
    rw [Complex.sub_im, ω_im] at this; linarith
  have hIm : 0 < (b / a).im := by
    have hd : b / a - ω = (b' / a' - ω) + b' / a' * (q - 1) := by rw [hba]; ring
    have hn : ‖b / a - ω‖ ≤ 48 / 105 := by
      rw [hd]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have : ‖b' / a'‖ * ‖q - 1‖ ≤ 17 / 15 * (2 / 7) :=
        mul_le_mul hnr (hq1.trans (by linarith)) (norm_nonneg _) (by norm_num)
      linarith
    have := (abs_le.1 ((Complex.abs_im_le_norm (b / a - ω)).trans hn)).1
    rw [Complex.sub_im, ω_im] at this; linarith
  refine ⟨hIm, hIm', ?_⟩
  -- the difference of the arguments is `arg q`
  have hmul := Complex.arg_mul_coe_angle hr0 hq0
  rw [← hba] at hmul
  have hd : ((arg (b / a) - arg (b' / a') : ℝ) : Real.Angle) = (arg q : Real.Angle) := by
    rw [Real.Angle.coe_sub, hmul]; abel
  have hlo : -π < arg (b / a) - arg (b' / a') := by
    have h1 := Complex.arg_nonneg_iff.2 hIm.le
    have h2 := Complex.arg_lt_pi_iff.2 (Or.inr hIm'.ne')
    linarith
  have hhi : arg (b / a) - arg (b' / a') ≤ π := by
    have h1 := Complex.arg_le_pi (b / a)
    have h2 := Complex.arg_nonneg_iff.2 hIm'.le
    linarith
  have he : arg (b / a) - arg (b' / a') = arg q := by
    have := congrArg Real.Angle.toReal hd
    rwa [Real.Angle.toReal_coe_eq_self_iff.2 ⟨hlo, hhi⟩,
      Complex.arg_coe_angle_toReal_eq_arg] at this
  rw [he]
  have ht : 16 / 7 * τ < 1 := by linarith
  refine (abs_arg_le hq1 ht).trans ?_
  have h1t : 5 / 7 ≤ 1 - 16 / 7 * τ := by linarith
  have : 16 / 7 * τ / (1 - 16 / 7 * τ) ≤ 16 / 5 * τ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  calc π / 2 * (16 / 7 * τ / (1 - 16 / 7 * τ)) ≤ π / 2 * (16 / 5 * τ) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 8 * π / 5 * τ := by ring

/-! ## The strip coordinate of a lattice point -/

/-- The strip coordinate of the lattice point `v`: the `z` with `z₀ + (c/‖c‖) z = v` (`c` and `v`
read in `ℂ` by `latPt`), so that `c` becomes the real period `ℓ = ‖c‖`. -/
def stripPt (c : ℤ × ℤ) (z₀ : ℂ) (v : ℤ × ℤ) : ℂ :=
  (latPt v.1 v.2 - z₀) * ‖latPt c.1 c.2‖ / latPt c.1 c.2

theorem stripPt_spec {c : ℤ × ℤ} (hc : latPt c.1 c.2 ≠ 0) (z₀ : ℂ) (v : ℤ × ℤ) :
    z₀ + latPt c.1 c.2 / ‖latPt c.1 c.2‖ * stripPt c z₀ v = latPt v.1 v.2 := by
  have hn : ((‖latPt c.1 c.2‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc)
  unfold stripPt; field_simp; ring

theorem stripPt_add (c : ℤ × ℤ) (z₀ : ℂ) (v u : ℤ × ℤ) :
    stripPt c z₀ (v + u) = stripPt c z₀ v + latPt u.1 u.2 * ‖latPt c.1 c.2‖ / latPt c.1 c.2 := by
  unfold stripPt; simp only [Prod.fst_add, Prod.snd_add, latPt, Int.cast_add]; ring

theorem stripPt_add_period {c : ℤ × ℤ} (hc : latPt c.1 c.2 ≠ 0) (z₀ : ℂ) (v : ℤ × ℤ) :
    stripPt c z₀ (v + c) = stripPt c z₀ v + ‖latPt c.1 c.2‖ := by
  rw [stripPt_add]; field_simp

theorem norm_stripPt_step {c : ℤ × ℤ} (hc : latPt c.1 c.2 ≠ 0) (z₀ : ℂ) (v : ℤ × ℤ) (k : Fin 6) :
    ‖stripPt c z₀ (v + ustep k) - stripPt c z₀ v‖ = 1 := by
  have hn : 0 < ‖latPt c.1 c.2‖ := norm_pos_iff.2 hc
  rw [stripPt_add, add_sub_cancel_left, norm_div, norm_mul, norm_latPt_ustep, Complex.norm_real,
    Real.norm_eq_abs, abs_norm, one_mul, div_self hn.ne']

/-- The height in the strip is the seam's height function `cH` (`(√3/2) cH = Im (v c̄)`), shifted by
`z₀` and scaled by `1/ℓ`. -/
theorem im_stripPt {c : ℤ × ℤ} (hc : latPt c.1 c.2 ≠ 0) (z₀ : ℂ) (v : ℤ × ℤ) :
    (stripPt c z₀ v).im =
      (√3 / 2 * cH c v - (z₀ * (starRingEnd ℂ) (latPt c.1 c.2)).im) / ‖latPt c.1 c.2‖ := by
  have hn : ((‖latPt c.1 c.2‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc)
  have e : stripPt c z₀ v = (latPt v.1 v.2 - z₀) * (starRingEnd ℂ) (latPt c.1 c.2) /
      (‖latPt c.1 c.2‖ : ℂ) := by
    unfold stripPt
    rw [div_eq_div_iff hc hn]
    have h := Complex.mul_conj (latPt c.1 c.2)
    rw [Complex.normSq_eq_norm_sq] at h
    push_cast at h
    linear_combination (z₀ - latPt v.1 v.2) * h
  rw [e, Complex.div_ofReal_im, sub_mul, Complex.sub_im]
  congr 2
  simp only [latPt, cH, map_add, map_mul, Complex.mul_im, Complex.add_im,
    Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.conj_re,
    Complex.conj_im, ω_re, ω_im, Int.cast_sub, Int.cast_mul, map_intCast]
  ring

/-! ## The star hypotheses of the seam lemma -/

theorem devX_expE_eq (mc nc : ℤ) (ε : ℝ) (u : ℤ × ℤ) :
    devX (expE mc nc ε) (ω * expE mc nc ε) u = cexp (expE mc nc ε * latPt u.1 u.2) := by
  unfold devX latPt; congr 1; ring

theorem cylE_stripPt {mc nc : ℤ} (hc : latPt mc nc ≠ 0) (ε : ℤ) (z₀ : ℂ) (u : ℤ × ℤ) :
    cylE (ellOf mc nc) ε (stripPt (mc, nc) z₀ u) =
      cexp (-(2 * π * I * ε * z₀ / latPt mc nc)) * devX (expE mc nc ε) (ω * expE mc nc ε) u := by
  have hn : ((‖latPt mc nc‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc)
  rw [devX_expE_eq, ← Complex.exp_add]
  unfold cylE stripPt expE ellOf
  congr 1
  field_simp
  push_cast
  ring

theorem devX_step_sub (A : ℂ) (v : ℤ × ℤ) (k : Fin 6) :
    devX A (ω * A) (v + ustep k) - devX A (ω * A) v =
      devX A (ω * A) v * (cexp (A * latPt (ustep k).1 (ustep k).2) - 1) := by
  rw [devX_add]
  have : devX A (ω * A) (ustep k) = cexp (A * latPt (ustep k).1 (ustep k).2) := by
    unfold devX latPt; congr 1; ring
  rw [this]; ring

/-- The edge form read on the lattice: for `ℓ = ellOf mc nc ≥ 32π` and (U5)'s representation on the
segment from the strip coordinate of `v` to that of `v + ustep j`, the chord of `G ∘ stripPt` is the
model's chord times `μ' = μ e^{−2πiεz₀/c}` up to the relative error `(5/2) δ`. -/
theorem edge_form_stripPt {G Λ : ℂ → ℂ} {lam₀ z₀ : ℂ} {mc nc ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hℓ : 32 * π ≤ ellOf mc nc) {δ : ℝ} (hδ : δ ≤ 1) (v : ℤ × ℤ) (j : Fin 6)
    (hG : CylRep G Λ lam₀ (ellOf mc nc) ε δ
      (segment ℝ (stripPt (mc, nc) z₀ v) (stripPt (mc, nc) z₀ (v + ustep j)))) :
    ‖(G (stripPt (mc, nc) z₀ (v + ustep j)) - G (stripPt (mc, nc) z₀ v)) -
        cylMu (ellOf mc nc) ε lam₀ * cexp (-(2 * π * I * ε * z₀ / latPt mc nc)) *
          (devX (expE mc nc ε) (ω * expE mc nc ε) (v + ustep j) -
            devX (expE mc nc ε) (ω * expE mc nc ε) v)‖ ≤
      5 / 2 * δ * ‖cylMu (ellOf mc nc) ε lam₀ * cexp (-(2 * π * I * ε * z₀ / latPt mc nc)) *
          (devX (expE mc nc ε) (ω * expE mc nc ε) (v + ustep j) -
            devX (expE mc nc ε) (ω * expE mc nc ε) v)‖ := by
  have hπ := Real.pi_pos
  have hℓ0 : 0 < ellOf mc nc := by linarith
  have hc := latPt_ne_zero_of_ell hℓ0
  have hn := norm_stripPt_step (c := (mc, nc)) hc z₀ v j
  have hw : stripPt (mc, nc) z₀ v + (stripPt (mc, nc) z₀ (v + ustep j) - stripPt (mc, nc) z₀ v) =
      stripPt (mc, nc) z₀ (v + ustep j) := add_sub_cancel _ _
  have h := edge_form (G := G) (Λ := Λ) (lam₀ := lam₀) (w := stripPt (mc, nc) z₀ v)
    (e := stripPt (mc, nc) z₀ (v + ustep j) - stripPt (mc, nc) z₀ v) hε hℓ0
    (by rw [hn]; linarith) hδ (by rw [hw]; exact hG)
  rw [hw, cylE_stripPt hc, cylE_stripPt hc] at h
  have e : ∀ m : ℂ, m * (cexp (-(2 * π * I * ε * z₀ / latPt mc nc)) *
      devX (expE mc nc ε) (ω * expE mc nc ε) (v + ustep j) -
        cexp (-(2 * π * I * ε * z₀ / latPt mc nc)) * devX (expE mc nc ε) (ω * expE mc nc ε) v) =
      m * cexp (-(2 * π * I * ε * z₀ / latPt mc nc)) *
        (devX (expE mc nc ε) (ω * expE mc nc ε) (v + ustep j) -
          devX (expE mc nc ε) (ω * expE mc nc ε) v) := fun m => by ring
  rwa [e] at h

/-- **The star hypotheses of the seam lemma from (U5)** (C4c part 3a). Let `ℓ = ellOf mc nc ≥ 32π`
and let `G` have (U5)'s representation with `‖Λ‖ ≤ δ ≤ 1/20` on the two edges of the sector `k` at
`v`, read in the strip coordinate. Then the triangle of `G ∘ stripPt` in that sector is positively
oriented and its angle at `v` is within `13 δ` of the model's: `hZccw` and `hZang` of `seam_lemma`
at that sector, with `θ = 13 δ`. -/
theorem seam_star_of_cyl {G Λ : ℂ → ℂ} {lam₀ z₀ : ℂ} {mc nc ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hℓ : 32 * π ≤ ellOf mc nc) {δ : ℝ} (hδ : δ ≤ 1 / 20) (v : ℤ × ℤ) (k : Fin 6)
    (hG : ∀ j : Fin 6, (j = k ∨ j = k + 1) → CylRep G Λ lam₀ (ellOf mc nc) ε δ
      (segment ℝ (stripPt (mc, nc) z₀ v) (stripPt (mc, nc) z₀ (v + ustep j)))) :
    Ccw (fun u => G (stripPt (mc, nc) z₀ u)) v k ∧
      |chordAngle (fun u => G (stripPt (mc, nc) z₀ u)) (sector v k).1 (sector v k).2 -
        chordAngle (devX (expE mc nc ε) (ω * expE mc nc ε)) (sector v k).1 (sector v k).2| ≤
        13 * δ := by
  have hπ := Real.pi_pos
  have hℓ0 : 0 < ellOf mc nc := by linarith
  have hc := latPt_ne_zero_of_ell hℓ0
  have hεr : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by rcases hε with rfl | rfl <;> norm_num
  have hκ0 : 0 < kappaOf mc nc := div_pos (by positivity) hℓ0
  have hκ : kappaOf mc nc ≤ 1 / 16 := by rw [kappaOf, div_le_iff₀ hℓ0]; linarith
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hG k (Or.inl rfl) _ (left_mem_segment ℝ _ _)).2.2
  have h0 := edge_form_stripPt hε hℓ (by linarith) v k (hG k (Or.inl rfl))
  have h1 := edge_form_stripPt hε hℓ (by linarith) v (k + 1) (hG (k + 1) (Or.inr rfl))
  -- the model's chords from `v`
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = expE mc nc ε * latPt (ustep k).1 (ustep k).2 := ⟨_, rfl⟩
  have hnx : ‖x‖ = kappaOf mc nc := by rw [hx, norm_mul, norm_latPt_ustep, mul_one, norm_expE hεr]
  obtain ⟨hx0, hrat⟩ := model_ratio hnx hκ0 hκ
  have hxs : expE mc nc ε * latPt (ustep (k + 1)).1 (ustep (k + 1)).2 = ω * x := by
    rw [latPt_ustep_succ, hx]; ring
  have hsub0 := devX_step_sub (expE mc nc ε) v k
  have hsub1 := devX_step_sub (expE mc nc ε) v (k + 1)
  rw [← hx] at hsub0
  rw [hxs] at hsub1
  obtain ⟨μ', hμ'⟩ : ∃ μ' : ℂ,
      μ' = cylMu (ellOf mc nc) ε lam₀ * cexp (-(2 * π * I * ε * z₀ / latPt mc nc)) := ⟨_, rfl⟩
  rw [← hμ'] at h0 h1
  have hμ0 : μ' ≠ 0 := by
    rw [hμ']
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    unfold cylMu
    refine div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hℓ0.ne') (Complex.exp_ne_zero _)) ?_
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hπ.ne')) I_ne_zero)
      (intSign_ne_zero hε)
  have hD0 := devX_ne_zero (expE mc nc ε) (ω * expE mc nc ε) v
  have ha' : μ' * (devX (expE mc nc ε) (ω * expE mc nc ε) (v + ustep k) -
      devX (expE mc nc ε) (ω * expE mc nc ε) v) ≠ 0 := by
    rw [hsub0]; exact mul_ne_zero hμ0 (mul_ne_zero hD0 hx0)
  have hDr : (devX (expE mc nc ε) (ω * expE mc nc ε) (v + ustep (k + 1)) -
        devX (expE mc nc ε) (ω * expE mc nc ε) v) /
      (devX (expE mc nc ε) (ω * expE mc nc ε) (v + ustep k) -
        devX (expE mc nc ε) (ω * expE mc nc ε) v) = (cexp (ω * x) - 1) / (cexp x - 1) := by
    rw [hsub0, hsub1, mul_div_mul_left _ _ hD0]
  have hr : ‖μ' * (devX (expE mc nc ε) (ω * expE mc nc ε) (v + ustep (k + 1)) -
        devX (expE mc nc ε) (ω * expE mc nc ε) v) /
      (μ' * (devX (expE mc nc ε) (ω * expE mc nc ε) (v + ustep k) -
        devX (expE mc nc ε) (ω * expE mc nc ε) v)) - ω‖ ≤ 2 / 15 := by
    rw [mul_div_mul_left _ _ hμ0, hDr]
    calc _ ≤ 32 / 15 * kappaOf mc nc := hrat
      _ ≤ 32 / 15 * (1 / 16) := by gcongr
      _ = 2 / 15 := by norm_num
  obtain ⟨hIm, hIm', hang⟩ := ratio_ccw_arg (τ := 5 / 2 * δ) (by linarith) ha' hr h0 h1
  rw [mul_div_mul_left _ _ hμ0] at hIm' hang
  have hccw : Ccw (fun u => G (stripPt (mc, nc) z₀ u)) v k := hIm
  have hccwD : Ccw (devX (expE mc nc ε) (ω * expE mc nc ε)) v k := hIm'
  refine ⟨hccw, ?_⟩
  rw [chordAngle_sector_eq_arg hccw, chordAngle_sector_eq_arg hccwD]
  have hπ4 : π < 3.15 := Real.pi_lt_d2
  calc _ ≤ 8 * π / 5 * (5 / 2 * δ) := hang
    _ = 4 * π * δ := by ring
    _ ≤ 13 * δ := by nlinarith

end

end FixedSep.EdgeForm
