import FixedSep.ConeNet

/-!
# E1c, packet 3: the outer fans

About a cone point `o` of degree `d`, `p = 6/d ∈ [1, 3/2]`, the uniformizer `f` is read in the cone chart:
`u ↦ f (coneChart o (p u))` is holomorphic and injective on `ball 0 (ρ^p/p)` (`cone_disc_of_disc`), and the label of
the point `Q = (k, a, b)` of `C_d` is the image of `conePt d Q = e^{2πik/d} (a + bω)^p`. Every face of `N` at a label
is the image of a face of `C_d` at a point with `a ≥ 1`, the apex's faces included, with corners `C (W i)^p` for a
unit `C` and a unit equilateral triangle `W` in `sec (π/3)`. Each side of `f`'s chord triangle is the side of `W`
times a nonzero mean of the derivative along it, and the three means lie in one cone of directions: `w^{p−1}` turns
by at most `(p − 1)π/6` on `sec (π/3)`, and the derivative of `f` in the chart by at most `4t/(1 − t)` on the disc of
`t ≤ 1/40` times the radius. So every chord angle is within `(p − 1)π/3 + 1/4` of `π/3`.

* `InCone`, `abs_arg_le_of_inCone`, `inCone_of_abs_arg_le`, `InCone.mono`, `inCone_self`, `InCone.conj`,
  `InCone.mul`, `InCone.ofReal_mul`, `inCone_exp`, `conj_exp_mul_I`, `inCone_cpow`, `zero_not_mem_segment`: closed
  cones of directions, and the direction of `w^{p−1}` on `sec (π/3)`;
* `inCone_chord`, `chord_ne_zero`, `exists_chord_factor`, `inCone_deriv`: a chord is the edge vector times a nonzero
  point of the derivative's cone; on an injective disc the derivative's direction varies little
  (`Bieber.norm_log_deriv_sub_le`);
* `abs_arg_div_le`, `arg_ratio_perturb`, `cornerRatio`, `chordAngle_eq_arg`, `cornerRatio_rot`, `im_pos_of_arg`,
  `arg_ω`: the angles of a perturbed triangle;
* `exists_pow_chord`, `exists_side_factor`, `face_angles`: the angles of a face from its picture `W`;
* `conePt`, `latPt_mem_sec`, `latZ_eq_zero_or_one_le`, `latZ_rot`, `norm_conePt`, `conePt_eq`, `coneChart_conePt`,
  `face_sector`, `exists_face_picture`: the cone points are the labels, and each face of `C_d` at `a ≥ 1` has a
  picture;
* `coneR_le_level`, `angles_of_picture`, `coneFace_angles`, `face_angles_near`: the argument range on every face of
  `N` at the label of a point of level `ℓ`, `40 (ℓ + 2) ≤ ρ`, under the cone hypotheses at `M > ℓ + 2`, with
  positive orientation;
* `arg_pos_of_im_pos`, `chordStar_flat`, `mem_range_of_abs_le`, `quarter_le_sin`, `chordStar_flat_near`: positive
  angles below `2π/3` around a vertex of degree at most `6` sum to `2π` (an `n`-sector flat star, `n ≤ 6`); angles in
  the range have sine at least `1/4`; `f`'s chord stars are flat at those labels;
* `outer_hyps_of_flatSep`, `chordAngle_range_of_flatSep`, `sin_chordAngle_of_flatSep`, `chordStar_flat_of_flatSep`:
  the same at every vertex within flat distance `3√K + 1` of a cone point, the cone point included, for a prime 6-net
  whose cone points are `s ≥ 328050` apart, `K = s/50`, `ρ = 2K − 162` (`net_discs`).
-/

set_option autoImplicit false

namespace FixedSep.OuterFan

noncomputable section

open FixedSep Net Complex Metric Set Fin.NatCast Seam LatChart LatDev ConeChart ConeLab CornerRow ConeNet
open scoped Real ComplexConjugate

/-! ## Cones of directions -/

/-- `z` lies in the closed cone of half-width `h` about the direction of `e`: `cos h ‖z‖ ‖e‖ ≤ Re (z ē)`. -/
def InCone (e : ℂ) (h : ℝ) (z : ℂ) : Prop := Real.cos h * (‖z‖ * ‖e‖) ≤ (z * conj e).re

theorem abs_arg_le_of_inCone {e z : ℂ} {h : ℝ} (he : e ≠ 0) (hz : z ≠ 0) (h0 : 0 ≤ h) (hc : InCone e h z) :
    |arg (z * conj e)| ≤ h := by
  set w := z * conj e with hw
  have hw0 : w ≠ 0 := mul_ne_zero hz ((map_ne_zero _).2 he)
  have hn : ‖w‖ = ‖z‖ * ‖e‖ := by rw [hw, norm_mul, Complex.norm_conj]
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hre : w.re = ‖w‖ * Real.cos (arg w) := (norm_mul_cos_arg w).symm
  unfold InCone at hc
  rw [← hw, hre, ← hn] at hc
  have hcos : Real.cos h ≤ Real.cos |arg w| := by
    rw [Real.cos_abs]
    nlinarith
  by_contra hlt
  push Not at hlt
  have := Real.cos_lt_cos_of_nonneg_of_le_pi h0 (abs_arg_le_pi w) hlt
  linarith

theorem inCone_of_abs_arg_le {e z : ℂ} {h : ℝ} (hπ : h ≤ π) (ha : |arg (z * conj e)| ≤ h) : InCone e h z := by
  unfold InCone
  have hn : ‖z * conj e‖ = ‖z‖ * ‖e‖ := by rw [norm_mul, Complex.norm_conj]
  rw [← hn, ← norm_mul_cos_arg (z * conj e), mul_comm (Real.cos h)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Real.cos_abs (arg _)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ ha

theorem InCone.mono {e z : ℂ} {h h' : ℝ} (hc : InCone e h z) (h0 : 0 ≤ h) (hh : h ≤ h') (hπ : h' ≤ π) :
    InCone e h' z := by
  unfold InCone at hc ⊢
  have := Real.cos_le_cos_of_nonneg_of_le_pi h0 hπ hh
  nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg e)]

theorem inCone_self (c : ℂ) : InCone c 0 c := by
  unfold InCone
  rw [Real.cos_zero, one_mul, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, sq]

theorem InCone.conj {e z : ℂ} {h : ℝ} (hc : InCone e h z) : InCone (conj e) h (conj z) := by
  unfold InCone at hc ⊢
  have e1 : (conj z * conj (conj e)).re = (z * conj e).re := by
    rw [← Complex.conj_re (z * conj e), map_mul]
  rw [Complex.norm_conj, Complex.norm_conj, e1]
  exact hc

/-- Cones multiply: half-widths add, up to `π`. -/
theorem InCone.mul {e₁ e₂ z₁ z₂ : ℂ} {h₁ h₂ : ℝ} (c₁ : InCone e₁ h₁ z₁) (c₂ : InCone e₂ h₂ z₂) (h₁0 : 0 ≤ h₁)
    (h₂0 : 0 ≤ h₂) (hπ : h₁ + h₂ ≤ π) : InCone (e₁ * e₂) (h₁ + h₂) (z₁ * z₂) := by
  by_cases hz : z₁ = 0 ∨ z₂ = 0 ∨ e₁ = 0 ∨ e₂ = 0
  · unfold InCone
    rcases hz with h | h | h | h <;> simp [h]
  push Not at hz
  obtain ⟨hz₁, hz₂, he₁, he₂⟩ := hz
  have a₁ := abs_arg_le_of_inCone he₁ hz₁ h₁0 c₁
  have a₂ := abs_arg_le_of_inCone he₂ hz₂ h₂0 c₂
  unfold InCone
  set w₁ := z₁ * conj e₁ with hw₁d
  set w₂ := z₂ * conj e₂ with hw₂d
  have hw₁ : w₁ ≠ 0 := mul_ne_zero hz₁ ((map_ne_zero _).2 he₁)
  have hw₂ : w₂ ≠ 0 := mul_ne_zero hz₂ ((map_ne_zero _).2 he₂)
  have hw : z₁ * z₂ * conj (e₁ * e₂) = w₁ * w₂ := by rw [hw₁d, hw₂d, map_mul]; ring
  have hcos : Real.cos (arg (w₁ * w₂)) = Real.cos (arg w₁ + arg w₂) := by
    rw [← Real.Angle.cos_coe, Complex.arg_mul_coe_angle hw₁ hw₂, ← Real.Angle.coe_add, Real.Angle.cos_coe]
  have hle : Real.cos (h₁ + h₂) ≤ Real.cos (arg w₁ + arg w₂) := by
    rw [← Real.cos_abs (arg w₁ + arg w₂)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ ((abs_add_le _ _).trans (add_le_add a₁ a₂))
  have hn : ‖w₁ * w₂‖ = ‖z₁ * z₂‖ * ‖e₁ * e₂‖ := by
    simp only [hw₁d, hw₂d, norm_mul, Complex.norm_conj]
    ring
  rw [hw, ← norm_mul_cos_arg (w₁ * w₂), hcos, ← hn, mul_comm (Real.cos (h₁ + h₂))]
  exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)

/-- A nonnegative real multiple stays in the cone. -/
theorem InCone.ofReal_mul {e z : ℂ} {h r : ℝ} (hc : InCone e h z) (hr : 0 ≤ r) : InCone e h ((r : ℂ) * z) := by
  unfold InCone at hc ⊢
  have e1 : ((r : ℂ) * z * conj e).re = r * (z * conj e).re := by rw [mul_assoc, Complex.re_ofReal_mul]
  rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
  calc Real.cos h * (r * ‖z‖ * ‖e‖) = r * (Real.cos h * (‖z‖ * ‖e‖)) := by ring
    _ ≤ r * (z * conj e).re := mul_le_mul_of_nonneg_left hc hr

/-- `exp w` lies in the cone of half-width `η` about `1` when `‖w‖ ≤ η ≤ π`. -/
theorem inCone_exp {w : ℂ} {η : ℝ} (hw : ‖w‖ ≤ η) (hπ : η ≤ π) : InCone 1 η (cexp w) := by
  unfold InCone
  rw [map_one, mul_one, norm_one, mul_one, Complex.exp_re, Complex.norm_exp]
  have h1 : Real.cos η ≤ Real.cos w.im := by
    rw [← Real.cos_abs w.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ ((Complex.abs_im_le_norm w).trans hw)
  have h2 := Real.exp_pos w.re
  nlinarith

theorem conj_exp_mul_I (β : ℝ) : conj (cexp (↑β * I)) = cexp (↑(-β) * I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- **The power map's direction**: for `1 ≤ p ≤ 2` and `w ≠ 0` in `sec (π/3)`, `w^{p−1}` lies in the cone of
half-width `(p − 1)π/6` about `e^{i(p−1)π/6}`. -/
theorem inCone_cpow {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {w : ℂ} (hw : w ∈ sec (π / 3)) (hw0 : w ≠ 0) :
    InCone (cexp (↑((p - 1) * (π / 6)) * I)) ((p - 1) * (π / 6)) (w ^ ((p - 1 : ℝ) : ℂ)) := by
  have hπ := Real.pi_pos
  obtain ⟨ha0, ha1⟩ := arg_mem_of_mem_sec (by positivity) hw
  have q1 := mul_nonneg (sub_nonneg.2 hp1) ha0
  have q2 := mul_nonneg (sub_nonneg.2 hp1) (sub_nonneg.2 ha1)
  have q3 := mul_nonneg (sub_nonneg.2 hp2) hπ.le
  refine inCone_of_abs_arg_le (by nlinarith) ?_
  have hn : 0 < ‖w‖ ^ (p - 1) := Real.rpow_pos_of_pos (norm_pos_iff.2 hw0) _
  have e : w ^ ((p - 1 : ℝ) : ℂ) * conj (cexp (↑((p - 1) * (π / 6)) * I)) =
      ↑(‖w‖ ^ (p - 1)) * cexp (↑((p - 1) * (arg w - π / 6)) * I) := by
    rw [cpow_ofReal_eq_polar, conj_exp_mul_I, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, arg_polar hn (by nlinarith) (by nlinarith), abs_le]
  constructor <;> nlinarith

/-- No point of the segment between two points of norm at least `1` at distance at most `1` is `0`. -/
theorem zero_not_mem_segment {a b : ℂ} (ha : 1 ≤ ‖a‖) (hb : 1 ≤ ‖b‖) (hab : ‖b - a‖ ≤ 1) :
    (0 : ℂ) ∉ segment ℝ a b := by
  rintro ⟨s, t, hs, ht, hst, e⟩
  have e0 : (s : ℂ) * a + (t : ℂ) * b = 0 := by simpa [Complex.real_smul] using e
  have hst' : (s : ℂ) + t = 1 := by exact_mod_cast hst
  have e1 : a = (t : ℂ) * (a - b) := by linear_combination e0 - a * hst'
  have e2 : b = (s : ℂ) * (b - a) := by linear_combination e0 - b * hst'
  have n1 : ‖a‖ = t * ‖b - a‖ := by
    conv_lhs => rw [e1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, norm_sub_rev]
  have n2 : ‖b‖ = s * ‖b - a‖ := by
    conv_lhs => rw [e2]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  nlinarith [mul_le_mul_of_nonneg_left hab ht, mul_le_mul_of_nonneg_left hab hs]

/-! ## Chords as averages of the derivative -/

/-- **A chord lies in the derivative's cone**: if `G′` lies in the cone of half-width `h < π/2` about `e` along the
segment from `a` to `b`, so does the chord slope `(G b − G a)/(b − a)` (the fencing form of the mean value
inequality). -/
theorem inCone_chord {G G' : ℂ → ℂ} {a b e : ℂ} {h : ℝ} (hab : a ≠ b) (he : e ≠ 0) (hc : 0 < Real.cos h)
    (hG : ∀ z ∈ segment ℝ a b, HasDerivAt G (G' z) z) (hG' : ∀ z ∈ segment ℝ a b, InCone e h (G' z)) :
    InCone e h ((G b - G a) / (b - a)) := by
  set c := b - a with hcdef
  have hc0 : c ≠ 0 := sub_ne_zero.2 hab.symm
  set γ : ℝ → ℂ := fun t => a + (t : ℂ) * c with hγ
  have hγs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ a b := by
    intro t ht
    refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
    simp only [hγ, hcdef, Complex.real_smul]
    push_cast
    ring
  have hγd : ∀ t : ℝ, HasDerivAt γ c t := by
    intro t
    have h1 := ((hasDerivAt_id t).ofReal_comp.mul_const c).const_add a
    simpa [hγ] using h1
  set F : ℝ → ℂ := fun t => (G (γ t) - G a) / c with hF
  have hFd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (G' (γ t)) t := by
    intro t ht
    have h1 := (hG (γ t) (hγs t ht)).comp t (hγd t)
    have h2 := (h1.sub_const (G a)).div_const c
    convert h2 using 1
    field_simp
  have hne : 0 < Real.cos h * ‖e‖ := mul_pos hc (norm_pos_iff.2 he)
  set B : ℝ → ℝ := fun t => (F t * conj e).re / (Real.cos h * ‖e‖) with hB
  have hBd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt B ((G' (γ t) * conj e).re / (Real.cos h * ‖e‖)) t := by
    intro t ht
    have h1 := (hFd t ht).mul_const (conj e)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
    simpa [hB, Function.comp_def] using h2.div_const (Real.cos h * ‖e‖)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := F) (a := 0) (b := 1)
    (f' := fun t => G' (γ t)) (B := B) (B' := fun t => (G' (γ t) * conj e).re / (Real.cos h * ‖e‖))
    (fun t ht => (hFd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hFd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [hF, hB, hγ])
    (fun t ht => (hBd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hBd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => by
      have hz := hG' (γ t) (hγs t (Ico_subset_Icc_self ht))
      unfold InCone at hz
      rw [le_div_iff₀ hne]
      nlinarith)
    (right_mem_Icc.2 zero_le_one)
  have hF1 : F 1 = (G b - G a) / (b - a) := by simp [hF, hγ, hcdef]
  rw [← hF1]
  unfold InCone
  have := key
  simp only [hB] at this
  rw [le_div_iff₀ hne] at this
  linarith

/-- The chord of a function whose derivative stays in a cone of half-width `h < π/2` and never vanishes is not
`0`: the component along `e` grows. -/
theorem chord_ne_zero {G G' : ℂ → ℂ} {a b e : ℂ} {h : ℝ} (hab : a ≠ b) (he : e ≠ 0) (hc : 0 < Real.cos h)
    (hG : ∀ z ∈ segment ℝ a b, HasDerivAt G (G' z) z) (hG' : ∀ z ∈ segment ℝ a b, InCone e h (G' z))
    (hG0 : ∀ z ∈ segment ℝ a b, G' z ≠ 0) : (G b - G a) / (b - a) ≠ 0 := by
  set c := b - a with hcdef
  have hc0 : c ≠ 0 := sub_ne_zero.2 hab.symm
  set γ : ℝ → ℂ := fun t => a + (t : ℂ) * c with hγ
  have hγs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ a b := by
    intro t ht
    refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
    simp only [hγ, hcdef, Complex.real_smul]
    push_cast
    ring
  have hγd : ∀ t : ℝ, HasDerivAt γ c t := by
    intro t
    have h1 := ((hasDerivAt_id t).ofReal_comp.mul_const c).const_add a
    simpa [hγ] using h1
  set F : ℝ → ℂ := fun t => (G (γ t) - G a) / c with hF
  have hFd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (G' (γ t)) t := by
    intro t ht
    have h1 := (hG (γ t) (hγs t ht)).comp t (hγd t)
    have h2 := (h1.sub_const (G a)).div_const c
    convert h2 using 1
    field_simp
  set B : ℝ → ℝ := fun t => (F t * conj e).re with hB
  have hBd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt B ((G' (γ t) * conj e).re) t := by
    intro t ht
    have h1 := (hFd t ht).mul_const (conj e)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
    simpa [hB, Function.comp_def] using h2
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope B (fun t => (G' (γ t) * conj e).re) zero_lt_one
    (fun t ht => (hBd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hBd t (Ioo_subset_Icc_self ht))
  have hξs := hγs ξ (Ioo_subset_Icc_self hξ)
  have hpos : 0 < (G' (γ ξ) * conj e).re := by
    have hz := hG' (γ ξ) hξs
    unfold InCone at hz
    have := mul_pos hc (mul_pos (norm_pos_iff.2 (hG0 _ hξs)) (norm_pos_iff.2 he))
    linarith
  intro h0
  have hγ1 : γ 1 = b := by simp only [hγ, hcdef]; push_cast; ring
  have hB1 : B 1 = 0 := by
    simp only [hB, hF]
    rw [hγ1, h0, zero_mul, Complex.zero_re]
  have hB0 : B 0 = 0 := by simp [hB, hF, hγ]
  rw [hB1, hB0] at hξe
  linarith

/-- **Chords in a cone**: under the hypotheses of `inCone_chord`, with `G′` nowhere `0` on the segment,
`G b − G a = (b − a) M` with `M ≠ 0` in the cone. -/
theorem exists_chord_factor {G G' : ℂ → ℂ} {a b e : ℂ} {h : ℝ} (hab : a ≠ b) (he : e ≠ 0) (hc : 0 < Real.cos h)
    (hG : ∀ z ∈ segment ℝ a b, HasDerivAt G (G' z) z) (hG' : ∀ z ∈ segment ℝ a b, InCone e h (G' z))
    (hG0 : ∀ z ∈ segment ℝ a b, G' z ≠ 0) :
    ∃ M, InCone e h M ∧ M ≠ 0 ∧ G b - G a = (b - a) * M := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  refine ⟨_, inCone_chord hab he hc hG hG', chord_ne_zero hab he hc hG hG' hG0, ?_⟩
  field_simp

/-- **The derivative's direction varies little** on an injective disc: if `Z` is differentiable and injective on
`ball 0 r` and `‖y‖ ≤ t r`, `0 ≤ t < 1`, then `Z′ y` lies in the cone of half-width `4t/(1 − t)` about `Z′ 0` when
that is at most `π` (`Bieber.norm_log_deriv_sub_le`). -/
theorem inCone_deriv {Z : ℂ → ℂ} {r t : ℝ} (hZ : DifferentiableOn ℂ Z (ball 0 r)) (hinj : InjOn Z (ball 0 r))
    (hr : 0 < r) (ht0 : 0 ≤ t) (ht1 : t < 1) (hπ : 4 * t / (1 - t) ≤ π) {y : ℂ} (hy : ‖y‖ ≤ t * r) :
    InCone (deriv Z 0) (4 * t / (1 - t)) (deriv Z y) := by
  have hne : ∀ z ∈ ball (0 : ℂ) r, deriv Z z ≠ 0 := fun z hz =>
    Bieber.deriv_ne_zero_of_injOn isOpen_ball hZ hinj hz
  obtain ⟨L, hL, hLZ⟩ := Bieber.exists_log (hZ.deriv isOpen_ball) hne
  have htr : t * r < r := by nlinarith [mul_pos (sub_pos.2 ht1) hr]
  have hyr : ‖y - 0‖ < r := by rw [sub_zero]; linarith
  have hb := Bieber.norm_log_deriv_sub_le hZ hinj hL hLZ hyr
  rw [sub_zero] at hb
  have hη : ‖L y - L 0‖ ≤ 4 * t / (1 - t) := by
    refine hb.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [norm_nonneg y]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hy' : y ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 (by linarith)
  have e : deriv Z y = cexp (L y - L 0) * deriv Z 0 := by
    rw [← hLZ y hy', ← hLZ 0 h0, ← Complex.exp_add, sub_add_cancel]
  have c := (inCone_exp hη hπ).mul (inCone_self (deriv Z 0)) (div_nonneg (by linarith) (by linarith)) le_rfl
    (by linarith)
  rw [one_mul, add_zero] at c
  rw [e]
  exact c

/-! ## Angles of perturbed triangles -/

/-- The quotient of two points of one cone of half-width `h ≤ π/2` has argument at most `2h`. -/
theorem abs_arg_div_le {e M₁ M₂ : ℂ} {h : ℝ} (he : e ≠ 0) (h₁ : M₁ ≠ 0) (h₂ : M₂ ≠ 0) (h0 : 0 ≤ h)
    (hπ : 2 * h ≤ π) (c₁ : InCone e h M₁) (c₂ : InCone e h M₂) : |arg (M₂ / M₁)| ≤ 2 * h := by
  have c := InCone.mul c₂ (InCone.conj c₁) h0 h0 (by linarith)
  have hee : e * conj e = ((‖e‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj']; push_cast; ring
  have hpos : (0 : ℝ) < ‖e‖ ^ 2 := by positivity
  rw [hee] at c
  have hw : M₂ * conj M₁ ≠ 0 := mul_ne_zero h₂ ((map_ne_zero _).2 h₁)
  have ha := abs_arg_le_of_inCone (by exact_mod_cast hpos.ne') hw (by linarith) c
  rw [Complex.conj_ofReal, Complex.arg_mul_real hpos] at ha
  have hq : M₂ / M₁ = M₂ * conj M₁ * ((Complex.normSq M₁)⁻¹ : ℝ) := by
    rw [div_eq_mul_inv, Complex.inv_def, mul_assoc]
  have hn : (0 : ℝ) < (Complex.normSq M₁)⁻¹ := inv_pos.2 (Complex.normSq_pos.2 h₁)
  rw [hq, Complex.arg_mul_real hn]
  linarith

/-- **Angles under perturbation**, at one corner: if `t_j = s_j M_j` with `M₁, M₂` nonzero in a cone of half-width
`h`, then `arg (t₂/t₁)` is within `2h` of `arg (s₂/s₁)`, when the latter keeps `2h` away from `±π`. -/
theorem arg_ratio_perturb {t₁ t₂ s₁ s₂ M₁ M₂ e : ℂ} {h : ℝ} (he : e ≠ 0) (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0)
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (h0 : 0 ≤ h) (c₁ : InCone e h M₁) (c₂ : InCone e h M₂) (e₁ : t₁ = s₁ * M₁)
    (e₂ : t₂ = s₂ * M₂) (hlo : -π < arg (s₂ / s₁) - 2 * h) (hhi : arg (s₂ / s₁) + 2 * h ≤ π) :
    |arg (t₂ / t₁) - arg (s₂ / s₁)| ≤ 2 * h := by
  have hπ : 2 * h ≤ π := by linarith [neg_pi_lt_arg (s₂ / s₁), arg_le_pi (s₂ / s₁)]
  have hδ := abs_arg_div_le he hM₁ hM₂ h0 hπ c₁ c₂
  have hq : t₂ / t₁ = s₂ / s₁ * (M₂ / M₁) := by rw [e₁, e₂]; field_simp
  have hs : s₂ / s₁ ≠ 0 := div_ne_zero hs₂ hs₁
  have hM : M₂ / M₁ ≠ 0 := div_ne_zero hM₂ hM₁
  obtain ⟨hδ1, hδ2⟩ := abs_le.1 hδ
  rw [hq, Complex.arg_mul hs hM ⟨by linarith, by linarith⟩]
  simpa using hδ

/-- The corner ratio of a triangle at corner `j`: `(P_{j+2} − P_j)/(P_{j+1} − P_j)`. -/
def cornerRatio {ι : Type*} (P : ι → ℂ) (F : ι × ι × ι) (j : Fin 3) : ℂ :=
  (P (corner F (j + 2)) - P (corner F j)) / (P (corner F (j + 1)) - P (corner F j))

/-- The chord angle at corner `j` of a positively oriented triangle is the argument of its corner ratio. -/
theorem chordAngle_eq_arg {ι : Type*} {P : ι → ℂ} {F : ι × ι × ι} {j : Fin 3} (hF : 0 < (cornerRatio P F j).im) :
    chordAngle P F j = arg (cornerRatio P F j) := by
  unfold cornerRatio at hF ⊢
  have e := triAngle_eq_arg hF
  rw [sub_sub_sub_cancel_right, norm_sub_rev (P (corner F (j + 1))) (P (corner F j))] at e
  exact e

theorem cornerRatio_rot {ι κ : Type*} {g : κ × κ × κ} {F : ι × ι × ι} {φ : ι → κ} {r : Fin 3}
    (h : ∀ i, corner g (i + r) = φ (corner F i)) (P : κ → ℂ) (j : Fin 3) :
    cornerRatio P g (j + r) = cornerRatio (P ∘ φ) F j := by
  unfold cornerRatio
  rw [show j + r + 1 = (j + 1) + r by abel, show j + r + 2 = (j + 2) + r by abel, h, h, h]
  rfl

theorem im_pos_of_arg {z : ℂ} (h0 : 0 < arg z) (hπ : arg z < π) : 0 < z.im := by
  have h1 : 0 ≤ z.im := arg_nonneg_iff.1 h0.le
  refine lt_of_le_of_ne h1 fun e => ?_
  rcases le_or_gt 0 z.re with hr | hr
  · exact h0.ne' (arg_eq_zero_iff.2 ⟨hr, e.symm⟩)
  · exact hπ.ne (arg_eq_pi_iff.2 ⟨hr, e.symm⟩)

theorem arg_ω : arg ω = π / 3 := by
  have hπ := Real.pi_pos
  have e : ω = ((1 : ℝ) : ℂ) * cexp (↑(π / 3) * I) := by
    rw [ofReal_one, one_mul]
    exact ω₆_eq
  rw [e, arg_polar one_pos (by linarith) (by linarith)]

/-! ## The angles of a face -/

/-- **Chords of the power map**: for `1 ≤ p ≤ 2` and distinct `a, b ∈ sec (π/3)` with `a = 0`, `b = 0` or `0` off
the segment, `b^p − a^p = (b − a) M` with `M ≠ 0` in the cone of half-width `(p − 1)π/6` about `e^{i(p−1)π/6}`. -/
theorem exists_pow_chord {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {a b : ℂ} (ha : a ∈ sec (π / 3))
    (hb : b ∈ sec (π / 3)) (hab : a ≠ b) (h0 : a = 0 ∨ b = 0 ∨ (0 : ℂ) ∉ segment ℝ a b) :
    ∃ M, InCone (cexp (↑((p - 1) * (π / 6)) * I)) ((p - 1) * (π / 6)) M ∧ M ≠ 0 ∧
      b ^ (p : ℂ) - a ^ (p : ℂ) = (b - a) * M := by
  have hπ := Real.pi_pos
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hpow0 : ∀ w : ℂ, w ≠ 0 → w ^ ((p - 1 : ℝ) : ℂ) ≠ 0 := fun w hw e => hw ((cpow_eq_zero_iff _ _).1 e).1
  have hz : ∀ w : ℂ, w ≠ 0 → w ^ (p : ℂ) - 0 ^ (p : ℂ) = (w - 0) * w ^ ((p - 1 : ℝ) : ℂ) := by
    intro w hw
    rw [zero_cpow hp0, sub_zero, sub_zero, ofReal_sub, ofReal_one, cpow_sub _ _ hw, cpow_one]
    field_simp
  rcases h0 with rfl | rfl | h0
  · have hb0 : b ≠ 0 := hab.symm
    exact ⟨_, inCone_cpow hp1 hp2 hb hb0, hpow0 b hb0, hz b hb0⟩
  · have ha0 : a ≠ 0 := hab
    refine ⟨_, inCone_cpow hp1 hp2 ha ha0, hpow0 a ha0, ?_⟩
    linear_combination -(hz a ha0)
  · have hseg : ∀ z ∈ segment ℝ a b, z ∈ sec (π / 3) ∧ z ≠ 0 := fun z hz =>
      ⟨(convex_sec _).segment_subset ha hb hz, fun e => h0 (e ▸ hz)⟩
    have hd : ∀ z ∈ segment ℝ a b, HasDerivAt (fun x : ℂ => x ^ (p : ℂ)) ((p : ℂ) * z ^ ((p - 1 : ℝ) : ℂ)) z := by
      intro z hz
      obtain ⟨hzs, hz0⟩ := hseg z hz
      have hslit : z ∈ slitPlane := by
        refine mem_slitPlane_iff_arg.2 ⟨fun e => ?_, hz0⟩
        have := (arg_mem_of_mem_sec (by positivity) hzs).2
        rw [e] at this
        linarith
      have h1 := (hasStrictDerivAt_cpow_const (c := (p : ℂ)) hslit).hasDerivAt
      rwa [show (p : ℂ) - 1 = ((p - 1 : ℝ) : ℂ) by push_cast; ring] at h1
    have hcos : 0 < Real.cos ((p - 1) * (π / 6)) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    exact exists_chord_factor hab (exp_ne_zero _) hcos hd
      (fun z hz => (inCone_cpow hp1 hp2 (hseg z hz).1 (hseg z hz).2).ofReal_mul (by linarith))
      (fun z hz => mul_ne_zero hp0 (hpow0 z (hseg z hz).2))

/-- **One side of a face**: `Z (c b^p) − Z (c a^p) = (b − a) K` with `K ≠ 0` in the cone of half-width
`(p − 1)π/6 + 4t/(1 − t)` about `c e^{i(p−1)π/6} Z′(0)`, for `a, b` as in `exists_pow_chord` and `c a^p, c b^p`
within `t r`, `t ≤ 1/40`, of the centre of a disc of radius `r` on which `Z` is differentiable and injective. -/
theorem exists_side_factor {Z : ℂ → ℂ} {r t p : ℝ} {c a b : ℂ} (hZ : DifferentiableOn ℂ Z (ball 0 r))
    (hinj : InjOn Z (ball 0 r)) (hr : 0 < r) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 40) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hc : c ≠ 0) (ha : a ∈ sec (π / 3)) (hb : b ∈ sec (π / 3)) (hab : a ≠ b)
    (h0 : a = 0 ∨ b = 0 ∨ (0 : ℂ) ∉ segment ℝ a b) (hua : ‖c * a ^ (p : ℂ)‖ ≤ t * r)
    (hub : ‖c * b ^ (p : ℂ)‖ ≤ t * r) :
    ∃ K, InCone (c * cexp (↑((p - 1) * (π / 6)) * I) * deriv Z 0) ((p - 1) * (π / 6) + 4 * t / (1 - t)) K ∧
      K ≠ 0 ∧ Z (c * b ^ (p : ℂ)) - Z (c * a ^ (p : ℂ)) = (b - a) * K := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have ht1 : t < 1 := by linarith
  have hη0 : 0 ≤ 4 * t / (1 - t) := div_nonneg (by linarith) (by linarith)
  have hη : 4 * t / (1 - t) ≤ 4 / 39 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hh0 : 0 ≤ (p - 1) * (π / 6) := mul_nonneg (by linarith) (by positivity)
  have hh1 : (p - 1) * (π / 6) ≤ π / 6 := by nlinarith
  obtain ⟨M, cM, hM0, eM⟩ := exists_pow_chord hp1 hp2 ha hb hab h0
  have hu : c * b ^ (p : ℂ) - c * a ^ (p : ℂ) = (b - a) * (c * M) := by
    rw [← mul_sub, eM]
    ring
  have hu0 : c * a ^ (p : ℂ) ≠ c * b ^ (p : ℂ) := by
    intro e
    have h2 : (b - a) * (c * M) = 0 := by rw [← hu, e, sub_self]
    rcases mul_eq_zero.1 h2 with h | h
    · exact hab (sub_eq_zero.1 h).symm
    · exact mul_ne_zero hc hM0 h
  have hseg : ∀ z ∈ segment ℝ (c * a ^ (p : ℂ)) (c * b ^ (p : ℂ)), ‖z‖ ≤ t * r := fun z hz =>
    mem_closedBall_zero_iff.1 ((convex_closedBall 0 (t * r)).segment_subset (mem_closedBall_zero_iff.2 hua)
      (mem_closedBall_zero_iff.2 hub) hz)
  have htr : t * r < r := by nlinarith
  have hball : ∀ z ∈ segment ℝ (c * a ^ (p : ℂ)) (c * b ^ (p : ℂ)), z ∈ ball (0 : ℂ) r := fun z hz =>
    mem_ball_zero_iff.2 ((hseg z hz).trans_lt htr)
  have hd0 : deriv Z 0 ≠ 0 := Bieber.deriv_ne_zero_of_injOn isOpen_ball hZ hinj (mem_ball_self hr)
  have hcos : 0 < Real.cos (4 * t / (1 - t)) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨Nz, cN, hN0, eN⟩ := exists_chord_factor hu0 hd0 hcos
    (fun z hz => (hZ.differentiableAt (isOpen_ball.mem_nhds (hball z hz))).hasDerivAt)
    (fun z hz => inCone_deriv hZ hinj hr ht0 ht1 (by linarith) (hseg z hz))
    (fun z hz => Bieber.deriv_ne_zero_of_injOn isOpen_ball hZ hinj (hball z hz))
  have cK := ((inCone_self c).mul cM le_rfl hh0 (by linarith)).mul cN (by linarith) hη0 (by linarith)
  rw [zero_add] at cK
  refine ⟨c * M * Nz, cK, mul_ne_zero (mul_ne_zero hc hM0) hN0, ?_⟩
  rw [eN, hu]
  ring

/-- **The angles of a face, from its picture**: `W 0, W 1, W 2 ∈ sec (π/3)`, each `0` or of norm at least `1`, a
positively oriented unit equilateral triangle (`W 2 − W 0 = ω (W 1 − W 0)`, `‖W 1 − W 0‖ = 1`), with `c (W i)^p`
within `t r`, `t ≤ 1/40`, of the centre of a disc of radius `r` on which `Z` is differentiable and injective, and
`X i = Z (c (W i)^p)`, `1 ≤ p ≤ 3/2`. Then every corner ratio of `X` has positive imaginary part and argument within
`(p − 1)π/3 + 1/4` of `π/3`. -/
theorem face_angles {Z : ℂ → ℂ} {r t p : ℝ} {c : ℂ} {X W : Fin 3 → ℂ} (hZ : DifferentiableOn ℂ Z (ball 0 r))
    (hinj : InjOn Z (ball 0 r)) (hr : 0 < r) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 40) (hp1 : 1 ≤ p) (hp2 : p ≤ 3 / 2)
    (hc : c ≠ 0) (hW : ∀ i, W i ∈ sec (π / 3)) (hW1 : ∀ i, W i = 0 ∨ 1 ≤ ‖W i‖)
    (heq : W 2 - W 0 = ω * (W 1 - W 0)) (hunit : ‖W 1 - W 0‖ = 1) (hu : ∀ i, ‖c * W i ^ (p : ℂ)‖ ≤ t * r)
    (hX : ∀ i, X i = Z (c * W i ^ (p : ℂ))) (j : Fin 3) :
    0 < ((X (j + 2) - X j) / (X (j + 1) - X j)).im ∧
      |arg ((X (j + 2) - X j) / (X (j + 1) - X j)) - π / 3| ≤ (p - 1) * π / 3 + 1 / 4 := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_le_four
  have ht1 : t < 1 := by linarith
  have hη0 : 0 ≤ 4 * t / (1 - t) := div_nonneg (by linarith) (by linarith)
  have hη : 4 * t / (1 - t) ≤ 4 / 39 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hh0 : 0 ≤ (p - 1) * (π / 6) := mul_nonneg (by linarith) (by positivity)
  have hrot : ∀ k : Fin 3, W (k + 2) - W k = ω * (W (k + 1) - W k) := by
    intro k
    fin_cases k
    · simpa using heq
    · show W 0 - W 1 = ω * (W 2 - W 1)
      linear_combination (-ω) * heq + (W 0 - W 1) * ω_sq
    · show W 1 - W 2 = ω * (W 0 - W 2)
      linear_combination (ω - 1) * heq + (W 1 - W 0) * ω_sq
  have n02 : ‖W 2 - W 0‖ = 1 := by rw [heq, norm_mul, norm_ω, hunit, one_mul]
  have n12 : ‖W 2 - W 1‖ = 1 := by
    rw [show W 2 - W 1 = (ω - 1) * (W 1 - W 0) by linear_combination heq, norm_mul, norm_ω_sub_one, hunit,
      one_mul]
  have hside : ∀ a b : Fin 3, a ≠ b → ‖W b - W a‖ = 1 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first | exact hunit | exact n02 | exact n12 | (rw [norm_sub_rev]; first | exact hunit | exact n02 | exact n12)
  have hd0 : deriv Z 0 ≠ 0 := Bieber.deriv_ne_zero_of_injOn isOpen_ball hZ hinj (mem_ball_self hr)
  have hE : c * cexp (↑((p - 1) * (π / 6)) * I) * deriv Z 0 ≠ 0 := mul_ne_zero (mul_ne_zero hc (exp_ne_zero _)) hd0
  have key : ∀ a b : Fin 3, a ≠ b → ∃ K, InCone (c * cexp (↑((p - 1) * (π / 6)) * I) * deriv Z 0)
      ((p - 1) * (π / 6) + 4 * t / (1 - t)) K ∧ K ≠ 0 ∧ X b - X a = (W b - W a) * K := by
    intro a b hab
    have hne : W a ≠ W b := fun e => by
      have := hside a b hab
      rw [e, sub_self, norm_zero] at this
      exact zero_ne_one this
    have h0 : W a = 0 ∨ W b = 0 ∨ (0 : ℂ) ∉ segment ℝ (W a) (W b) := by
      rcases hW1 a with ha | ha
      · exact Or.inl ha
      rcases hW1 b with hb | hb
      · exact Or.inr (Or.inl hb)
      exact Or.inr (Or.inr (zero_not_mem_segment ha hb (hside a b hab).le))
    obtain ⟨K, cK, hK0, eK⟩ := exists_side_factor hZ hinj hr ht0 ht hp1 (by linarith) hc (hW a) (hW b) hne h0
      (hu a) (hu b)
    exact ⟨K, cK, hK0, by rw [hX a, hX b, eK]⟩
  have hj1 : j ≠ j + 1 := by fin_cases j <;> decide
  have hj2 : j ≠ j + 2 := by fin_cases j <;> decide
  obtain ⟨K₁, c₁, hK₁, e₁⟩ := key j (j + 1) hj1
  obtain ⟨K₂, c₂, hK₂, e₂⟩ := key j (j + 2) hj2
  have hs₁ : W (j + 1) - W j ≠ 0 := fun e => by
    have := hside j (j + 1) hj1
    rw [e, norm_zero] at this
    exact zero_ne_one this
  have hs₂ : W (j + 2) - W j ≠ 0 := fun e => by
    have := hside j (j + 2) hj2
    rw [e, norm_zero] at this
    exact zero_ne_one this
  have hω : arg ((W (j + 2) - W j) / (W (j + 1) - W j)) = π / 3 := by
    rw [hrot j, mul_div_assoc, div_self hs₁, mul_one, arg_ω]
  have hb := arg_ratio_perturb hE hK₁ hK₂ hs₁ hs₂ (by linarith) c₁ c₂ e₁ e₂ (by rw [hω]; nlinarith)
    (by rw [hω]; nlinarith)
  rw [hω] at hb
  have hbd : 2 * ((p - 1) * (π / 6) + 4 * t / (1 - t)) ≤ (p - 1) * π / 3 + 1 / 4 := by nlinarith
  obtain ⟨hlo, hhi⟩ := abs_le.1 hb
  refine ⟨im_pos_of_arg (by nlinarith) (by nlinarith), hb.trans hbd⟩


/-! ## The cone points in the cone chart -/

variable {N : Net} {o : Fin N.V}

/-- The point `e^{2πik/d} (a + bω)^{6/d}` of the cone chart for the point `(k, a, b)` of `C_d`. -/
def conePt (d : ℕ) (Q : ConeLabel) : ℂ := cexp (↑(2 * π * Q.1 / d) * I) * latPt Q.2.1 Q.2.2 ^ ((6 / d : ℝ) : ℂ)

theorem latPt_mem_sec {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) : latPt x y ∈ sec (π / 3) := by
  refine ⟨?_, ?_⟩
  · rw [latPt_im]
    have : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    positivity
  · rw [Real.cos_pi_div_three, Real.sin_pi_div_three, latPt_im, latPt_re]
    have : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    nlinarith [Real.sqrt_nonneg 3]

/-- A lattice point is `0` or of norm at least `1`. -/
theorem latZ_eq_zero_or_one_le (v : ℤ × ℤ) : latZ v = 0 ∨ 1 ≤ ‖latZ v‖ := by
  by_cases hv : v = 0
  · exact Or.inl (by rw [hv, latZ_zero])
  right
  have hq : (0 : ℤ) < v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2 := by
    rcases eq_or_ne v.2 0 with h2 | h2
    · have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 h2)
      rw [h2]
      nlinarith [mul_self_pos.2 h1]
    · nlinarith [sq_nonneg (2 * v.1 + v.2), mul_self_pos.2 h2]
  have hq1 : (1 : ℤ) ≤ v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2 := by linarith
  have hq1' : (1 : ℝ) ≤ (v.1 : ℝ) ^ 2 + v.1 * v.2 + v.2 ^ 2 := by exact_mod_cast hq1
  have hs := norm_latPt_sq v.1 v.2
  have hn : 0 ≤ ‖latZ v‖ := norm_nonneg _
  unfold latZ at hn ⊢
  nlinarith

theorem latZ_rot (v : ℤ × ℤ) : latZ (v.1 + v.2, -v.1) * ω = latZ v := by
  simp only [latZ_eq]
  push_cast
  linear_combination (-(v.1 : ℂ)) * ω_sq

theorem norm_conePt (d : ℕ) (Q : ConeLabel) : ‖conePt d Q‖ = coneR Q ^ (6 / d : ℝ) := by
  unfold conePt coneR
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_cpow_real]

/-- A cone point read in the labelling `k₁`, its picture `ω^i (a + bω)`, `i ≤ 2`, `k₁ + i ≡ k (mod d)`. -/
theorem conePt_eq {d : ℕ} (hd : 0 < d) {k₁ : ℕ} {i : Fin 6} (hi : (i : ℕ) ≤ 2) {Q : ConeLabel}
    (hk : k₁ + i = Q.1 ∨ k₁ + i = Q.1 + d) :
    conePt d Q = cexp (↑(2 * π * k₁ / d) * I) * latZ (secPt i Q.2.1 Q.2.2) ^ ((6 / d : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  have hz := latPt_mem_sec (x := (Q.2.1 : ℤ)) (y := (Q.2.2 : ℤ)) (by positivity) (by positivity)
  obtain ⟨hα0, hα1⟩ := arg_mem_of_mem_sec (by positivity) hz
  have hi' : ((i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hωi : ω ^ (i : ℕ) = cexp (↑((i : ℕ) * (π / 3)) * I) := by
    rw [show ω = cexp (↑(π / 3) * I) from ω₆_eq, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [latZ_secPt, hωi, mul_comm (cexp (↑((i : ℕ) * (π / 3)) * I)), cpow_mul_exp _ (by nlinarith) (by nlinarith)]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hE : cexp (↑(2 * π * Q.1 / d) * I) =
      cexp (↑(2 * π * k₁ / d) * I) * cexp (↑(6 / d * ((i : ℕ) * (π / 3))) * I) := by
    rw [← Complex.exp_add]
    rcases hk with hk | hk
    · have hk' : (k₁ : ℂ) + (i : ℕ) = Q.1 := by exact_mod_cast hk
      congr 1
      push_cast
      linear_combination (-(2 * π * I / d)) * hk'
    · have hk' : (k₁ : ℂ) + (i : ℕ) = Q.1 + d := by exact_mod_cast hk
      have hdd : (d : ℂ) * (d : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hd0
      have e : (↑(2 * π * k₁ / d) * I + ↑(6 / d * ((i : ℕ) * (π / 3))) * I : ℂ) =
          ↑(2 * π * Q.1 / d) * I + 2 * π * I := by
        push_cast
        linear_combination (2 * π * I / d) * hk' + 2 * π * I * hdd
      rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  unfold conePt
  rw [hE]
  ring

/-- **The cone points are the vertices**: the cone chart at `o` carries `conePt (deg o) Q` to the label of `Q`, for
`Q` the apex or off it. -/
theorem coneChart_conePt (h : N.IsTriSurface) {Q : ConeLabel} (hQ : Q.2 = (0, 0) ∨ 1 ≤ Q.2.1) :
    coneChart N h.1 o (conePt (N.deg o) Q) = N.vtxPt h.1 (coneLab N o Q) := by
  obtain ⟨k, a, b⟩ := Q
  rcases hQ with hQ | ha
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hQ
    have hd : (0 : ℝ) < N.deg o := by exact_mod_cast deg_pos h.1 (h.2.1 o)
    have h6 : (((6 / (N.deg o : ℝ) : ℝ)) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    have hl : conePt (N.deg o) (k, 0, 0) = 0 := by
      unfold conePt
      simp only [Nat.cast_zero, latPt, Int.cast_zero, zero_mul, add_zero]
      rw [zero_cpow h6, mul_zero]
    rw [hl, coneChart_zero h, coneLab_apex]
  · simp only at ha
    show coneChart N h.1 o (conePt (N.deg o) (k, a, b)) = N.vtxPt h.1 (devQuad N o k a b)
    have h3 := h.2.2 o
    have hd : (3 : ℝ) ≤ N.deg o := by exact_mod_cast h3
    have hd0 : (0 : ℝ) < N.deg o := by linarith
    have hπ := Real.pi_pos
    have hp0 := coneExp_pos h.1 (h.2.1 o)
    have hzsec := latPt_mem_sec (x := (a : ℤ)) (y := (b : ℤ)) (by positivity) (by positivity)
    obtain ⟨hα0, hα1⟩ := arg_mem_of_mem_sec (by positivity) hzsec
    have hz := norm_mul_exp_arg_mul_I (latPt (a : ℤ) (b : ℤ))
    have e : latPt (a : ℤ) (b : ℤ) = latZ (secPt 0 a b) := by
      rw [(secPt_vals a b).1]
      rfl
    have hcp : conePt (N.deg o) (k, a, b) = ↑(‖latPt (a : ℤ) (b : ℤ)‖ ^ N.coneExp o) *
        cexp (↑(2 * π * k / N.deg o + N.coneExp o * arg (latPt (a : ℤ) (b : ℤ))) * I) := by
      simp only [conePt, Net.coneExp]
      rw [cpow_ofReal_eq_polar, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hcp]
    generalize hzdef : latPt (a : ℤ) (b : ℤ) = z at hz hα0 hα1 ⊢
    generalize arg z = α at hz hα0 hα1 ⊢
    have hr : 0 ≤ ‖z‖ := norm_nonneg z
    generalize ‖z‖ = r at hz hr ⊢
    have he : ↑(r ^ N.coneExp o) * cexp (↑(2 * π * k / N.deg o + N.coneExp o * α) * I) *
        cexp (-(↑(2 * π * k / N.deg o) * I)) = ↑(r ^ N.coneExp o) * cexp (↑(N.coneExp o * α) * I) := by
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hpα1 : N.coneExp o * α ≤ 2 * π / N.deg o := by
      calc N.coneExp o * α ≤ N.coneExp o * (π / 3) := mul_le_mul_of_nonneg_left hα1 hp0.le
        _ = 2 * π / N.deg o := by unfold Net.coneExp; ring
    obtain ⟨hmem, hpos⟩ := sector_polar h3 (Real.rpow_nonneg hr _) (mul_nonneg hp0.le hα0) hpα1 he
    have hpd := coneExp_mul_deg h o
    rw [coneChart_eq_sector' h hmem, hpos, ← Real.rpow_mul hr, hpd, Real.rpow_one,
      show (N.deg o : ℝ) / 6 * (N.coneExp o * α) = α by rw [← mul_assoc, mul_comm _ (N.coneExp o), hpd, one_mul],
      hz, ← hzdef, e, latChart_latZ_vtxPt, devLabel_secPt_pos 0 ha b]
    simp

/-! ## The picture of a face -/

/-- Each face of `C_d` at `(k, a, b)`, `a ≥ 1`, has its picture in planar sector `1` (`m ≤ 0 ≤ m + n`) of the
labelling `k + d − 1`, or, when `b = 0` and `j ∈ {0, 4, 5}`, in sector `0` (`0 ≤ m, n`). -/
theorem face_sector (a b : ℕ) (ha : 1 ≤ a) (j : Fin 6) :
    (∀ v ∈ ({secPt 1 a b, secPt 1 a b + ustep j, secPt 1 a b + ustep (j + 1)} : Set (ℤ × ℤ)),
        v.1 ≤ 0 ∧ 0 ≤ v.1 + v.2) ∨
      ∀ v ∈ ({secPt 1 a b, secPt 1 a b + ustep j, secPt 1 a b + ustep (j + 1)} : Set (ℤ × ℤ)),
        0 ≤ v.1 ∧ 0 ≤ v.2 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb <;> fin_cases j <;>
    first
    | (left; rintro v (rfl | rfl | rfl) <;> simp [secPt, ustep] <;> omega)
    | (right; rintro v (rfl | rfl | rfl) <;> simp [secPt, ustep] <;> omega)

/-- **The picture of a face**: the corners of `C_d`'s face `j` at `P = (k, a, b)`, `a ≥ 1`, are `C (W i)^{6/d}` for
a unit `C` and a positively oriented unit equilateral triangle `W` in `sec (π/3)`, each corner `0` or of norm at
least `1` and at most `coneR P + 1`. -/
theorem exists_face_picture {d : ℕ} (hd : 0 < d) {P : ConeLabel} (ha : 1 ≤ P.2.1) (j : Fin 6) :
    ∃ C : ℂ, ‖C‖ = 1 ∧ ∃ W : Fin 3 → ℂ, (∀ i, W i ∈ sec (π / 3)) ∧ (∀ i, W i = 0 ∨ 1 ≤ ‖W i‖) ∧
      W 2 - W 0 = ω * (W 1 - W 0) ∧ ‖W 1 - W 0‖ = 1 ∧ (∀ i, ‖W i‖ ≤ coneR P + 1) ∧
      ∀ i, conePt d (corner (coneFace d P j) i) = C * W i ^ ((6 / d : ℝ) : ℂ) := by
  obtain ⟨k, a, b⟩ := P
  simp only at ha
  have hπ := Real.pi_pos
  have hd1 : 1 ≤ d := hd
  set v : Fin 3 → ℤ × ℤ := ![secPt 1 a b, secPt 1 a b + ustep j, secPt 1 a b + ustep (j + 1)] with hv
  set C₀ : ℂ := cexp (↑(2 * π * ((k + (d - 1) : ℕ) : ℝ) / d) * I) with hC₀
  have hpic : ∀ i, conePt d (corner (coneFace d (k, a, b) j) i) = C₀ * latZ (v i) ^ ((6 / d : ℝ) : ℂ) := by
    intro i
    fin_cases i
    · have := conePt_eq (d := d) hd (k₁ := k + (d - 1)) (i := 1) (by decide) (Q := (k, a, b))
        (Or.inr (by simp; omega))
      simpa [coneFace, hv, hC₀] using this
    · obtain ⟨i', hi', hs, hk⟩ := coneNbr_plane hd1 j k ha b
      have := conePt_eq hd hi' hk
      rw [← hs] at this
      simpa [coneFace, hv, hC₀] using this
    · obtain ⟨i', hi', hs, hk⟩ := coneNbr_plane hd1 (j + 1) k ha b
      have := conePt_eq hd hi' hk
      rw [← hs] at this
      simpa [coneFace, hv, hC₀] using this
  have hmem : ∀ i, v i ∈ ({secPt 1 a b, secPt 1 a b + ustep j, secPt 1 a b + ustep (j + 1)} : Set (ℤ × ℤ)) := by
    intro i
    fin_cases i <;> simp [hv]
  have h0 : ‖latZ (v 0)‖ = coneR (k, a, b) := by
    simp only [hv, Matrix.cons_val_zero, coneR]
    rw [latZ_secPt, norm_mul, norm_ω_pow, one_mul]
  have e1 : latZ (v 1) - latZ (v 0) = ω ^ (j : ℕ) := by
    simp only [hv, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [latZ_add, latZ_ustep]
    ring
  have e2 : latZ (v 2) - latZ (v 0) = ω ^ ((j : ℕ) + 1) := by
    simp only [hv, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
    rw [latZ_add, latZ_ustep_succ]
    ring
  have heqw : latZ (v 2) - latZ (v 0) = ω * (latZ (v 1) - latZ (v 0)) := by rw [e1, e2, pow_succ']
  have hunitw : ‖latZ (v 1) - latZ (v 0)‖ = 1 := by rw [e1, norm_ω_pow]
  have hnw : ∀ i, ‖latZ (v i)‖ ≤ coneR (k, a, b) + 1 := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [h0]
      linarith
    · have : latZ (v 1) = latZ (v 0) + ω ^ (j : ℕ) := by rw [← e1]; ring
      simp only [Fin.mk_one]
      rw [this, ← h0, ← norm_ω_pow (j : ℕ)]
      exact norm_add_le _ _
    · have : latZ (v 2) = latZ (v 0) + ω ^ ((j : ℕ) + 1) := by rw [← e2]; ring
      show ‖latZ (v 2)‖ ≤ _
      rw [this, ← h0, ← norm_ω_pow ((j : ℕ) + 1)]
      exact norm_add_le _ _
  have hC₀n : ‖C₀‖ = 1 := norm_exp_ofReal_mul_I _
  rcases face_sector a b ha j with hs1 | hs0
  · -- sector 1: rotate by `ω⁻¹`
    have hω0 : ω ≠ 0 := by
      intro e
      have := norm_ω
      rw [e, norm_zero] at this
      exact zero_ne_one this
    have hωe : ω = cexp (↑(π / 3) * I) := ω₆_eq
    set W : Fin 3 → ℂ := fun i => latZ ((v i).1 + (v i).2, -(v i).1) with hW
    have hWr : ∀ i, W i * ω = latZ (v i) := fun i => latZ_rot (v i)
    have hWs : ∀ i, W i ∈ sec (π / 3) := by
      intro i
      obtain ⟨h1, h2⟩ := hs1 (v i) (hmem i)
      exact latPt_mem_sec h2 (by linarith)
    have hWn : ∀ i, ‖W i‖ = ‖latZ (v i)‖ := fun i => by rw [← hWr i, norm_mul, norm_ω, mul_one]
    refine ⟨C₀ * cexp (↑(6 / d * (π / 3)) * I), by rw [norm_mul, hC₀n, norm_exp_ofReal_mul_I, one_mul], W, hWs,
      fun i => latZ_eq_zero_or_one_le _, ?_, ?_, fun i => (hWn i).trans_le (hnw i), fun i => ?_⟩
    · apply mul_right_cancel₀ hω0
      have := heqw
      rw [← hWr 0, ← hWr 1, ← hWr 2] at this
      linear_combination this
    · have h := hunitw
      rw [← hWr 0, ← hWr 1, ← sub_mul, norm_mul, norm_ω, mul_one] at h
      exact h
    · obtain ⟨hα0, hα1⟩ := arg_mem_of_mem_sec (by positivity) (hWs i)
      rw [hpic i, ← hWr i, hωe, cpow_mul_exp _ (by linarith) (by linarith)]
      ring
  · -- sector 0
    refine ⟨C₀, hC₀n, fun i => latZ (v i), fun i => ?_, fun i => latZ_eq_zero_or_one_le _, heqw, hunitw, hnw, hpic⟩
    obtain ⟨h1, h2⟩ := hs0 (v i) (hmem i)
    exact latPt_mem_sec h1 h2

/-! ## The angles of the faces near a cone point -/

theorem coneR_le_level (P : ConeLabel) : coneR P ≤ ((P.2.1 + P.2.2 : ℕ) : ℝ) := by
  unfold coneR
  have hs := norm_latPt_sq (P.2.1 : ℤ) (P.2.2 : ℤ)
  have h1 : (0 : ℝ) ≤ ((P.2.1 : ℤ) : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ ((P.2.2 : ℤ) : ℝ) := by positivity
  have hn := norm_nonneg (latPt (P.2.1 : ℤ) (P.2.2 : ℤ))
  push_cast at hs h1 h2 ⊢
  nlinarith [mul_nonneg h1 h2]

/-- **The angles of a face from its picture**, on the net: if the corners of `F` (each the apex or off it) sit at
`conePt (deg o) (corner F i) = C (W i)^p` for a unit `C` and a picture `W` as in `face_angles` with `40 ‖W i‖ ≤ ρ`,
and `u ↦ f (coneChart o (p u))` is holomorphic and injective on `ball 0 (ρ^p/p)`, `1 ≤ p ≤ 3/2`, then every corner
ratio of `f`'s chord triangle on `F` has positive imaginary part and its chord angle is within `(p − 1)π/3 + 1/4` of
`π/3`. -/
theorem angles_of_picture (h : N.IsTriSurface) {f : N.FlatPt → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hp1 : 1 ≤ N.coneExp o)
    (hp2 : N.coneExp o ≤ 3 / 2)
    (hZ : DifferentiableOn ℂ (fun u => f (coneChart N h.1 o (N.coneExp o * u)))
      (ball 0 (ρ ^ N.coneExp o / N.coneExp o)))
    (hinj : InjOn (fun u => f (coneChart N h.1 o (N.coneExp o * u))) (ball 0 (ρ ^ N.coneExp o / N.coneExp o)))
    {F : ConeLabel × ConeLabel × ConeLabel} (hF : ∀ i, (corner F i).2 = (0, 0) ∨ 1 ≤ (corner F i).2.1)
    {C : ℂ} (hC : ‖C‖ = 1) {W : Fin 3 → ℂ} (hW : ∀ i, W i ∈ sec (π / 3)) (hW1 : ∀ i, W i = 0 ∨ 1 ≤ ‖W i‖)
    (heq : W 2 - W 0 = ω * (W 1 - W 0)) (hunit : ‖W 1 - W 0‖ = 1) (hWρ : ∀ i, 40 * ‖W i‖ ≤ ρ)
    (hpic : ∀ i, conePt (N.deg o) (corner F i) = C * W i ^ ((6 / (N.deg o : ℝ) : ℝ) : ℂ)) (j : Fin 3) :
    0 < (cornerRatio (fun Q => f (N.vtxPt h.1 (coneLab N o Q))) F j).im ∧
      |chordAngle (fun Q => f (N.vtxPt h.1 (coneLab N o Q))) F j - π / 3| ≤ (N.coneExp o - 1) * π / 3 + 1 / 4 := by
  have hp0 : 0 < N.coneExp o := by linarith
  have hpe : (6 / (N.deg o : ℝ)) = N.coneExp o := rfl
  have hC0 : C ≠ 0 := fun e => by
    rw [e, norm_zero] at hC
    exact zero_ne_one hC
  have hpc : (N.coneExp o : ℂ) ≠ 0 := ofReal_ne_zero.2 hp0.ne'
  set X : Fin 3 → ℂ := fun i => f (N.vtxPt h.1 (coneLab N o (corner F i))) with hXd
  have hX : ∀ i, X i = (fun u => f (coneChart N h.1 o (N.coneExp o * u)))
      (C / N.coneExp o * W i ^ (N.coneExp o : ℂ)) := by
    intro i
    simp only [hXd]
    rw [← coneChart_conePt h (hF i), hpic i, hpe]
    congr 2
    field_simp
  have hr : 0 < ρ ^ N.coneExp o / N.coneExp o := div_pos (Real.rpow_pos_of_pos hρ _) hp0
  have hu : ∀ i, ‖C / N.coneExp o * W i ^ (N.coneExp o : ℂ)‖ ≤ 1 / 40 * (ρ ^ N.coneExp o / N.coneExp o) := by
    intro i
    rw [norm_mul, norm_div, hC, Complex.norm_real, Real.norm_of_nonneg hp0.le, norm_cpow_real]
    have h1 : ‖W i‖ ≤ ρ / 40 := by linarith [hWρ i]
    have h2 : ‖W i‖ ^ N.coneExp o ≤ (ρ / 40) ^ N.coneExp o := Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le
    have h3 : (ρ / 40) ^ N.coneExp o = ρ ^ N.coneExp o / 40 ^ N.coneExp o := Real.div_rpow hρ.le (by norm_num) _
    have h4 : (40 : ℝ) ≤ 40 ^ N.coneExp o := by
      calc (40 : ℝ) = 40 ^ (1 : ℝ) := (Real.rpow_one 40).symm
        _ ≤ 40 ^ N.coneExp o := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
    have h5 : ρ ^ N.coneExp o / 40 ^ N.coneExp o ≤ ρ ^ N.coneExp o / 40 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hρ.le _) (by norm_num) h4
    have h6 : ‖W i‖ ^ N.coneExp o ≤ ρ ^ N.coneExp o / 40 := h2.trans (h3 ▸ h5)
    calc 1 / N.coneExp o * ‖W i‖ ^ N.coneExp o = ‖W i‖ ^ N.coneExp o / N.coneExp o := by ring
      _ ≤ ρ ^ N.coneExp o / 40 / N.coneExp o := div_le_div_of_nonneg_right h6 hp0.le
      _ = 1 / 40 * (ρ ^ N.coneExp o / N.coneExp o) := by ring
  have hfa := face_angles (r := ρ ^ N.coneExp o / N.coneExp o) (t := 1 / 40) (X := X) hZ hinj hr (by norm_num)
    le_rfl hp1 hp2 (div_ne_zero hC0 hpc) hW hW1 heq hunit hu hX j
  have e : cornerRatio (fun Q => f (N.vtxPt h.1 (coneLab N o Q))) F j = (X (j + 2) - X j) / (X (j + 1) - X j) :=
    rfl
  rw [chordAngle_eq_arg (by rw [e]; exact hfa.1), e]
  exact hfa

/-- **The argument range on `C_d`'s faces**: on the image of `C_d`'s face `j` at `P`, `a ≥ 1`,
`40 (coneR P + 1) ≤ ρ`, every corner ratio of `f`'s chord triangle has positive imaginary part and its chord angle
is within `(p − 1)π/3 + 1/4` of `π/3`. -/
theorem coneFace_angles (h : N.IsTriSurface) {f : N.FlatPt → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hp1 : 1 ≤ N.coneExp o)
    (hp2 : N.coneExp o ≤ 3 / 2)
    (hZ : DifferentiableOn ℂ (fun u => f (coneChart N h.1 o (N.coneExp o * u)))
      (ball 0 (ρ ^ N.coneExp o / N.coneExp o)))
    (hinj : InjOn (fun u => f (coneChart N h.1 o (N.coneExp o * u))) (ball 0 (ρ ^ N.coneExp o / N.coneExp o)))
    {P : ConeLabel} (ha : 1 ≤ P.2.1) (hP : 40 * (coneR P + 1) ≤ ρ) (j : Fin 6) (i : Fin 3) :
    0 < (cornerRatio (fun Q => f (N.vtxPt h.1 (coneLab N o Q))) (coneFace (N.deg o) P j) i).im ∧
      |chordAngle (fun Q => f (N.vtxPt h.1 (coneLab N o Q))) (coneFace (N.deg o) P j) i - π / 3| ≤
        (N.coneExp o - 1) * π / 3 + 1 / 4 := by
  obtain ⟨C, hC, W, hW, hW1, heq, hunit, hWn, hpic⟩ := exists_face_picture (deg_pos h.1 (h.2.1 o)) ha j
  exact angles_of_picture h hρ hp1 hp2 hZ hinj (fun i => (coneFace_corner ha j i).1) hC hW hW1 heq hunit
    (fun i => by linarith [hWn i]) hpic i

/-- **The argument range near a cone point**: for a face `g` of `N` at the label of a point `P` of `C_d` (the apex or
off it) of level `ℓ`, with `40 (ℓ + 2) ≤ ρ` and the cone hypotheses at `M > ℓ + 2`, every corner ratio of `f`'s chord
triangle on `g` has positive imaginary part and its chord angle is within `(p − 1)π/3 + 1/4` of `π/3`. -/
theorem face_angles_near (h : N.IsTriSurface) {M : ℝ}
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M → N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) {f : N.FlatPt → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hp1 : 1 ≤ N.coneExp o) (hp2 : N.coneExp o ≤ 3 / 2)
    (hZ : DifferentiableOn ℂ (fun u => f (coneChart N h.1 o (N.coneExp o * u)))
      (ball 0 (ρ ^ N.coneExp o / N.coneExp o)))
    (hinj : InjOn (fun u => f (coneChart N h.1 o (N.coneExp o * u))) (ball 0 (ρ ^ N.coneExp o / N.coneExp o)))
    {P : ConeLabel} (hP : P.2 = (0, 0) ∨ 1 ≤ P.2.1) (hPρ : 40 * (((P.2.1 + P.2.2 : ℕ) : ℝ) + 2) ≤ ρ)
    (hPM : ((P.2.1 + P.2.2 : ℕ) : ℝ) + 2 < M) {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {a : Fin 3}
    (hga : N.faceVertex g a = coneLab N o P) (i : Fin 3) :
    0 < (cornerRatio (fun v => f (N.vtxPt h.1 v)) g i).im ∧
      |chordAngle (fun v => f (N.vtxPt h.1 v)) g i - π / 3| ≤ (N.coneExp o - 1) * π / 3 + 1 / 4 := by
  obtain ⟨P', a', hP', hP'L, hga'⟩ := exists_corner_off_apex (L := P.2.1 + P.2.2 + 3) h hP (by omega) hg hga
  have hl : ((P'.2.1 + P'.2.2 : ℕ) : ℝ) + 1 ≤ ((P.2.1 + P.2.2 : ℕ) : ℝ) + 2 := by
    have : P'.2.1 + P'.2.2 + 1 ≤ P.2.1 + P.2.2 + 2 := by omega
    exact_mod_cast this
  obtain ⟨j, hj⟩ := exists_coneFace_of_faceVertex h hcone hret hP' (by linarith) hg hga'
  have hc := coneFace_angles h hρ hp1 hp2 hZ hinj hP' (by linarith [coneR_le_level P']) j (i - a')
  have e1 := cornerRatio_rot (r := a') hj (fun v => f (N.vtxPt h.1 v)) (i - a')
  have e2 := TubeNet.chordAngle_rot (r := a') hj (fun v => f (N.vtxPt h.1 v)) (i - a')
  rw [sub_add_cancel] at e1 e2
  rw [e1, e2]
  exact hc

/-! ## Flat chord stars -/

theorem arg_pos_of_im_pos {z : ℂ} (h : 0 < z.im) : 0 < arg z :=
  lt_of_le_of_ne (arg_nonneg_iff.2 h.le) fun e => by
    have := (arg_eq_zero_iff.1 e.symm).2
    linarith

/-- **A star of positive angles below `2π/3` is flat**: at a vertex of degree at most `6` whose star faces have corner
ratios at the vertex of positive imaginary part and chord angles below `2π/3`, the chord angles at the vertex sum to
`2π` (around the link they sum to `0` mod `2π`, and they lie in `(0, 4π)`). -/
theorem chordStar_flat (h : N.IsTriSurface) (X : Fin N.V → ℂ) (v : Fin N.V) (hd : N.deg v ≤ 6)
    (hpos : ∀ k < N.deg v, 0 < (cornerRatio X (N.starFace v k) 0).im)
    (hlt : ∀ k < N.deg v, chordAngle X (N.starFace v k) 0 < 2 * π / 3) :
    (N.faces.map fun g => ∑ j, if N.faceVertex g j = v then chordAngle X g j else 0).sum = 2 * π := by
  rw [vertex_star_sum h v (fun g j => chordAngle X g j) (fun k => chordAngle X (N.starFace v k) 0)
    (fun k _ g _ r hr => by
      have e := TubeNet.chordAngle_rot (φ := id) hr X 0
      rw [zero_add] at e
      exact e)]
  have hπ := Real.pi_pos
  have hL := h.2.1 v
  have hd0 : 0 < N.deg v := deg_pos h.1 hL
  set c : ℕ → ℂ := fun k => X (N.lv v k) - X v with hc
  have hratio : ∀ k, cornerRatio X (N.starFace v k) 0 = c (k + 1) / c k := fun k => rfl
  have hne : ∀ k < N.deg v, c k ≠ 0 ∧ c (k + 1) ≠ 0 := by
    intro k hk
    have hp := hpos k hk
    rw [hratio] at hp
    exact ne_zero_of_im_div_pos hp
  have hθ : ∀ k < N.deg v, chordAngle X (N.starFace v k) 0 = arg (c (k + 1) / c k) := fun k hk => by
    rw [chordAngle_eq_arg (hpos k hk), hratio]
  have hcm : c (N.deg v) = c 0 := by
    simp only [hc]
    rw [(lv_eq_lv_iff h.1 hL (N.deg v) 0).2 (by simp)]
  have hsum : ((∑ k ∈ Finset.range (N.deg v), chordAngle X (N.starFace v k) 0 : ℝ) : Real.Angle) = 0 := by
    rw [coe_angle_sum]
    have e1 : ∑ k ∈ Finset.range (N.deg v), ((chordAngle X (N.starFace v k) 0 : ℝ) : Real.Angle) =
        ∑ k ∈ Finset.range (N.deg v), ((arg (c (k + 1)) : Real.Angle) - (arg (c k) : Real.Angle)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [hθ k hk', Complex.arg_div_coe_angle (hne k hk').2 (hne k hk').1]
    rw [e1, Finset.sum_range_sub (fun k => (arg (c k) : Real.Angle)), hcm, sub_self]
  obtain ⟨n, hn⟩ := Real.Angle.coe_eq_zero_iff.1 hsum
  rw [zsmul_eq_mul] at hn
  have hpos' : 0 < ∑ k ∈ Finset.range (N.deg v), chordAngle X (N.starFace v k) 0 := by
    refine Finset.sum_pos (fun k hk => ?_) (Finset.nonempty_range_iff.2 hd0.ne')
    rw [chordAngle_eq_arg (hpos k (Finset.mem_range.1 hk))]
    exact arg_pos_of_im_pos (hpos k (Finset.mem_range.1 hk))
  have hlt' : ∑ k ∈ Finset.range (N.deg v), chordAngle X (N.starFace v k) 0 <
      ∑ k ∈ Finset.range (N.deg v), 2 * π / 3 :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hd0.ne') fun k hk => hlt k (Finset.mem_range.1 hk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt'
  have hd' : (N.deg v : ℝ) ≤ 6 := by exact_mod_cast hd
  have h1 : (0 : ℝ) < n := by nlinarith
  have h2 : (n : ℝ) < 2 := by nlinarith
  have hn1 : n = 1 := by
    have : 0 < n := by exact_mod_cast h1
    have : n < 2 := by exact_mod_cast h2
    omega
  rw [← hn, hn1]
  push_cast
  ring

/-- An angle within `(p − 1)π/3 + 1/4` of `π/3`, `p ≤ 3/2`, lies in `[π/6 − 1/4, π/2 + 1/4]`. -/
theorem mem_range_of_abs_le {θ p : ℝ} (hp2 : p ≤ 3 / 2) (hθ : |θ - π / 3| ≤ (p - 1) * π / 3 + 1 / 4) :
    π / 6 - 1 / 4 ≤ θ ∧ θ ≤ π / 2 + 1 / 4 := by
  have hpπ : p * π ≤ 3 / 2 * π := mul_le_mul_of_nonneg_right hp2 Real.pi_pos.le
  obtain ⟨h1, h2⟩ := abs_le.1 hθ
  constructor <;> linarith

/-- **The sine margin**: an angle within `(p − 1)π/3 + 1/4` of `π/3`, `p ≤ 3/2`, has sine at least `1/4`. -/
theorem quarter_le_sin {θ p : ℝ} (hp2 : p ≤ 3 / 2) (hθ : |θ - π / 3| ≤ (p - 1) * π / 3 + 1 / 4) :
    1 / 4 ≤ Real.sin θ := by
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  obtain ⟨hlo, hhi⟩ := mem_range_of_abs_le hp2 hθ
  have hsx : 1 / 4 ≤ Real.sin (π / 6 - 1 / 4) := by
    have hx0 : 0 < π / 6 - 1 / 4 := by linarith
    have hs := Real.sin_gt_sub_cube hx0 (by linarith)
    have hx2 : (π / 6 - 1 / 4) ^ 2 ≤ 0.08 := by nlinarith
    have hx3 : (π / 6 - 1 / 4) ^ 3 ≤ 0.08 * (π / 6 - 1 / 4) := by
      nlinarith [mul_le_mul_of_nonneg_left hx2 hx0.le]
    nlinarith
  rcases le_total θ (π / 2) with hθ2 | hθ2
  · exact hsx.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ2 hlo)
  · rw [← Real.sin_pi_sub]
    exact hsx.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith))

/-- **`f`'s chord stars are flat near a cone point**: at the label of a point `P` of `C_d` (the apex or off it) of
level `ℓ`, with `40 (ℓ + 2) ≤ ρ` and the cone hypotheses at `M > ℓ + 2`, the chord angles of `f` at that vertex sum
to `2π`. -/
theorem chordStar_flat_near (h : N.IsTriSurface) {M : ℝ}
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M → N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o) {f : N.FlatPt → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hp1 : 1 ≤ N.coneExp o) (hp2 : N.coneExp o ≤ 3 / 2) (hd6 : N.deg o ≤ 6)
    (hZ : DifferentiableOn ℂ (fun u => f (coneChart N h.1 o (N.coneExp o * u)))
      (ball 0 (ρ ^ N.coneExp o / N.coneExp o)))
    (hinj : InjOn (fun u => f (coneChart N h.1 o (N.coneExp o * u))) (ball 0 (ρ ^ N.coneExp o / N.coneExp o)))
    {P : ConeLabel} (hP : P.2 = (0, 0) ∨ 1 ≤ P.2.1) (hPρ : 40 * (((P.2.1 + P.2.2 : ℕ) : ℝ) + 2) ≤ ρ)
    (hPM : ((P.2.1 + P.2.2 : ℕ) : ℝ) + 2 < M) :
    (N.faces.map fun g => ∑ j, if N.faceVertex g j = coneLab N o P then
      chordAngle (fun v => f (N.vtxPt h.1 v)) g j else 0).sum = 2 * π := by
  have hdeg : N.deg (coneLab N o P) ≤ 6 := by
    rcases hP with hP | hP
    · obtain ⟨k, a, b⟩ := P
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hP
      rw [coneLab_apex]
      exact hd6
    · exact (exists_lv_coneNbr h hcone hret hP (by linarith)).1.le
  have hstar : ∀ k : ℕ, 0 < (cornerRatio (fun v => f (N.vtxPt h.1 v)) (N.starFace (coneLab N o P) k) 0).im ∧
      chordAngle (fun v => f (N.vtxPt h.1 v)) (N.starFace (coneLab N o P) k) 0 < 2 * π / 3 := by
    intro k
    obtain ⟨g, hg, r, hr⟩ := exists_face_starFace h.1 (h.2.1 _) k
    have hga : N.faceVertex g r = coneLab N o P := by
      have := hr 0
      rw [zero_add] at this
      exact this
    obtain ⟨hb1, hb2⟩ := face_angles_near h hcone hret hρ hp1 hp2 hZ hinj hP hPρ hPM hg hga r
    have e1 := cornerRatio_rot (φ := id) hr (fun v => f (N.vtxPt h.1 v)) 0
    have e2 := TubeNet.chordAngle_rot (φ := id) hr (fun v => f (N.vtxPt h.1 v)) 0
    rw [zero_add] at e1 e2
    rw [e1] at hb1
    rw [e2] at hb2
    refine ⟨hb1, ?_⟩
    have := (mem_range_of_abs_le hp2 hb2).2
    have hπ3 := Real.pi_gt_three
    exact lt_of_le_of_lt this (by linarith)
  exact chordStar_flat h _ _ hdeg (fun k _ => (hstar k).1) (fun k _ => (hstar k).2)

/-! ## Under flat separation -/

/-- **The outer fans' hypotheses under flat separation**: for a prime 6-net with at least `5` vertices whose cone
points are `s ≥ 328050` apart, a uniformizer `f` whose pole `h₀` is at flat distance at least `s/8` from every cone
point, and a cone point `o`, with `K = s/50`: the cone hypotheses hold at `M = 2K − 161 + √3/3`; the map
`u ↦ f (coneChart o (p u))` is holomorphic and injective on `ball 0 (ρ^p/p)`, `ρ = 2K − 162`, with `1 ≤ p ≤ 3/2`; and
every vertex within flat distance `3√K + 1` of `o` is the label of a point of `C_d` (the apex or off it) of level `ℓ`
with `40 (ℓ + 2) ≤ ρ` and `ℓ + 2 < M`. -/
theorem outer_hyps_of_flatSep (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) :
    (∀ v : Fin N.V, v ≠ o → edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) <
      ENNReal.ofReal (2 * (s / 50) - 162 + 1 + √3 / 3) → N.deg v = 6) ∧
    (∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < 2 * (s / 50) - 162 + 1 + √3 / 3 → devQuad N o k a b ≠ o) ∧
    0 < 2 * (s / 50) - 162 ∧ 1 ≤ N.coneExp o ∧ N.coneExp o ≤ 3 / 2 ∧ N.deg o ≤ 6 ∧
    DifferentiableOn ℂ (fun u => f (coneChart N hP.1 o (N.coneExp o * u)))
      (ball 0 ((2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o)) ∧
    InjOn (fun u => f (coneChart N hP.1 o (N.coneExp o * u)))
      (ball 0 ((2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o)) ∧
    ∀ x : Fin N.V, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal (3 * √(s / 50) + 1) →
      ∃ P : ConeLabel, (P.2 = (0, 0) ∨ 1 ≤ P.2.1) ∧ coneLab N o P = x ∧
        40 * (((P.2.1 + P.2.2 : ℕ) : ℝ) + 2) ≤ 2 * (s / 50) - 162 ∧
        ((P.2.1 + P.2.2 : ℕ) : ℝ) + 2 < 2 * (s / 50) - 162 + 1 + √3 / 3 := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have h3 : (0 : ℝ) < √3 := by positivity
  have h17 : (1.7 : ℝ) ≤ √3 := by
    rw [show (1.7 : ℝ) = √(1.7 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hR2 : √(s / 50) * √(s / 50) = s / 50 := Real.mul_self_sqrt (by linarith)
  have hR81 : 81 ≤ √(s / 50) := by
    rw [show (81 : ℝ) = √(81 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hRR : 81 * √(s / 50) ≤ √(s / 50) * √(s / 50) := mul_le_mul_of_nonneg_right hR81 (by linarith)
  obtain ⟨-, -, -, hcones⟩ := NetDiscs.net_discs hP hs hsep hfar
  obtain ⟨hcone, hemb, hR⟩ := hcones o ho
  have hret := devQuad_ne_of_injOn h hemb
  obtain ⟨hp1, hZ, hinj⟩ := cone_disc_of_disc hU hcone hemb hR (ρ := 2 * (s / 50) - 162) (by linarith) le_rfl
  have hd4 : 4 ≤ N.deg o := by rcases deg_mem hP hV o with e | e | e <;> omega
  have hd6 : N.deg o ≤ 6 := by rcases deg_mem hP hV o with e | e | e <;> omega
  have hd4' : (4 : ℝ) ≤ N.deg o := by exact_mod_cast hd4
  have hp2 : N.coneExp o ≤ 3 / 2 := by
    unfold Net.coneExp
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨hcone, hret, by linarith, hp1, hp2, hd6, hZ, hinj, fun x hx => ?_⟩
  have hx' : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) < ENNReal.ofReal (3 * √(s / 50) + 2) :=
    hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  obtain ⟨P, -, hPv, rfl, hd⟩ := exists_coneLab_of_edist h hcone hret (r := 3 * √(s / 50) + 2) (by linarith) hx'
  rw [hd] at hx
  have hcr : coneR P ≤ 3 * √(s / 50) + 1 := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 hx
  have hl := level_le_coneR P
  have hl0 : (0 : ℝ) ≤ ((P.2.1 + P.2.2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hl17 := mul_le_mul_of_nonneg_left h17 hl0
  refine ⟨P, hPv, rfl, by linarith, by linarith⟩

/-- **The argument range under flat separation** (hypotheses of `outer_hyps_of_flatSep`): on every face of `N` at a
vertex within flat distance `3√K + 1` of the cone point `o`, `K = s/50`, every corner ratio of `f`'s chord triangle
has positive imaginary part, and its chord angle is within `(p − 1)π/3 + 1/4` of `π/3`, `p = 6/deg o`. -/
theorem chordAngle_range_of_flatSep (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s)
    (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {x : Fin N.V}
    (hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal (3 * √(s / 50) + 1))
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {a : Fin 3} (hga : N.faceVertex g a = x) (i : Fin 3) :
    0 < (cornerRatio (fun v => f (N.vtxPt hP.1 v)) g i).im ∧
      |chordAngle (fun v => f (N.vtxPt hP.1 v)) g i - π / 3| ≤ (N.coneExp o - 1) * π / 3 + 1 / 4 := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨hcone, hret, hρ, hp1, hp2, -, hZ, hinj, hnear⟩ := outer_hyps_of_flatSep hP hV hU hs hsep hfar ho
  obtain ⟨P, hPv, rfl, hPρ, hPM⟩ := hnear x hx
  exact face_angles_near h hcone hret hρ hp1 hp2 hZ hinj hPv hPρ hPM hg hga i

/-- **The sine margin under flat separation**: every chord angle of `f` on a face of `N` at a vertex within flat
distance `3√K + 1` of a cone point has sine at least `1/4`. -/
theorem sin_chordAngle_of_flatSep (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s)
    (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {x : Fin N.V}
    (hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal (3 * √(s / 50) + 1))
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {a : Fin 3} (hga : N.faceVertex g a = x) (i : Fin 3) :
    1 / 4 ≤ Real.sin (chordAngle (fun v => f (N.vtxPt hP.1 v)) g i) := by
  obtain ⟨-, hb⟩ := chordAngle_range_of_flatSep hP hV hU hs hsep hfar ho hx hg hga i
  obtain ⟨-, -, -, -, hp2, -⟩ := outer_hyps_of_flatSep hP hV hU hs hsep hfar ho
  exact quarter_le_sin hp2 hb

/-- **`f`'s chord stars are flat under flat separation**: at every vertex within flat distance `3√K + 1` of a cone
point `o`, `o` itself included, the chord angles of `f` sum to `2π`. -/
theorem chordStar_flat_of_flatSep (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s)
    (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {x : Fin N.V}
    (hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)) :
    (N.faces.map fun g => ∑ j, if N.faceVertex g j = x then chordAngle (fun v => f (N.vtxPt hP.1 v)) g j
      else 0).sum = 2 * π := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨hcone, hret, hρ, hp1, hp2, hd6, hZ, hinj, hnear⟩ := outer_hyps_of_flatSep hP hV hU hs hsep hfar ho
  obtain ⟨P, hPv, rfl, hPρ, hPM⟩ := hnear x hx
  exact chordStar_flat_near h hcone hret hρ hp1 hp2 hd6 hZ hinj hPv hPρ hPM

end

end FixedSep.OuterFan
