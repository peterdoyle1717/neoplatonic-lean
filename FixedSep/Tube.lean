import FixedSep.SeamLoad
import FixedSep.DiscBound

/-!
# The tube (E4, part 2): the trial at the seams, and the flat star between the ends

On the band of a long cylinder (the hypotheses of `seam_lemmas_placed`) the proof's trial (§5, lines 142–161) is
`q_out` on the near seam and below it, Lemma P's row `rowX A B + a` on the two-sided deep vertices, and `q_out + b`
on the far seam and beyond it. Here: the trial's angles on the lattice faces at either seam against the chord angles
of `devX A B`, and the two-sided reference defect off both seams between the ends.

* `rowAngle_add_const`, `rowAngle_persist`, `seam_face_bound`: a constant does not change the angles of a row;
  margin persistence on one lattice face (`face_margin_persist` on `triNet`); a row within `Bd` of `rowX A B + a` at
  the corners of a lattice face has angles within `(64/(3√3)) Bd` of the chord angles of `devX A B`, with sines at
  least `9√3/32`;
* `dotC_sub_left`, `dotC_add_right`, `dotC_mul_right`, `dotC_div_ofReal`, `abs_dotC_le`, `strip_trial_eq`: (U5)'s
  `½ Re (λ₀ + 2πiεs/ℓ + Λ s)` at the strip point `s` of `v` is `rowX A B v + K + g Im s + ½ Re Λ s`, with `|g|` at
  most the distance of `(A, B)` from the model;
* `corner_eq_or_step`, `abs_im_corner_sub_le`, `abs_im_corner_sub_near`, `abs_im_corner_sub_far`,
  `norm_le_seamDelta`: the corners of a lattice face with a corner on a seam lie within `3` of the seam's height,
  where `‖Λ‖ ≤ seamDelta ℓ`;
* `chordExcess_eq_zero_of_strip`: chord excess `0` at strip heights in `[2ℓ + 2, H − 2ℓ − 2]`;
* `seam_dterm_le`: `(64/(3√3))(3κ³ + seamDelta ℓ/2) ≤ 9200/ℓ³` for `ℓ ≥ 4644`;
* `qOut_bandLabel_eq`: `qOut` at a band label is (U5)'s `½ Re (λ₀ + 2πiεs/ℓ + Λ s)` at its strip point;
* `rowAngle_rowX_add`: the row plus a constant has the chord angles of `devX A B`;
* `deep2_all_or_none`, `deep2_face_seam_or_deep`: off both seams a star is all two-sided deep or all not, so a
  two-sided deep face has a corner on a seam or all six sectors two-sided deep at each of its corners;
* `tube_placed`: the statement of record.
-/

set_option autoImplicit false

namespace FixedSep.Tube

noncomputable section

open FixedSep Net Complex Seam LatChart LatDev LatBand FixedSep.EdgeForm FixedSep.SeamBand
  FixedSep.SeamAssembly FixedSep.SeamLoad DiscBound
open scoped Real

variable {N : Net} {x₀ : Fin N.V} {k₀ : ℕ}

/-! ## Rows on one lattice face -/

/-- Adding a constant to a row scales every product length by the same factor, so the angles do not change. -/
theorem rowAngle_add_const {ι : Type*} (q : ι → ℝ) (a : ℝ) (F : ι × ι × ι) (j : Fin 3) :
    rowAngle (fun v => q v + a) F j = rowAngle q F j := by
  have e : ∀ x y : ℝ, Real.exp (x + a + (y + a)) = Real.exp (2 * a) * Real.exp (x + y) := by
    intro x y; rw [← Real.exp_add]; ring_nf
  unfold rowAngle
  simp only [e]
  exact triAngle_smul (Real.exp_pos _) _ _ _

/-- **Margin persistence on a lattice face** (`face_margin_persist` through `triNet`). -/
theorem rowAngle_persist {ι : Type*} {q φ : ι → ℝ} {F : ι × ι × ι} {τ B : ℝ} (hτ : 0 < τ)
    (hF : ∀ j, τ ≤ Real.sin (rowAngle q F j))
    (hB : ∀ j k, |φ (corner F j) - φ (corner F k)| ≤ B) (hBτ : B ≤ τ ^ 2 / 16) :
    (∀ j, 3 * τ / 4 ≤ Real.sin (rowAngle (q + φ) F j)) ∧
      ∀ j, |rowAngle (q + φ) F j - rowAngle q F j| ≤ 4 / τ * B := by
  have hfv : ∀ j : Fin 3, triNet.faceVertex (0, 1, 2) j = j := by
    intro j; fin_cases j <;> rfl
  obtain ⟨h1, h2⟩ := face_margin_persist (N := triNet) (q := fun i => q (corner F i))
    (φ := fun i => φ (corner F i)) (f := (0, 1, 2)) hτ
    (fun j => by rw [← rowAngle_eq_triNet]; exact hF j)
    (fun j k => by rw [hfv, hfv]; exact hB j k) hBτ (s := 1) ⟨zero_le_one, le_rfl⟩
  have e2 : (fun i => q (corner F i)) + (1 : ℝ) • (fun i => φ (corner F i)) =
      fun i => (q + φ) (corner F i) := by
    funext i; simp
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have := h1 j
    rwa [e2, ← rowAngle_eq_triNet] at this
  · have := h2 j
    rwa [e2, ← rowAngle_eq_triNet, ← rowAngle_eq_triNet, mul_one] at this

/-- **The seam term on one face.** For Lemma P's pair and a row `t` within `Bd` of `rowX A B + a`
at the corners of a lattice face, with `2 Bd ≤ τ²/16` for `τ = 3√3/8`, the angles of `t` are within
`(64/(3√3)) Bd` of the chord angles of `devX A B`, with sines at least `9√3/32`. -/
theorem seam_face_bound {mc nc : ℤ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hℓ : 32 * π ≤ ellOf mc nc)
    {A B : ℂ} (hM : ModulusEq A B) (hS : 0 < sinhSq (A / 2))
    (hc : ‖A - expE mc nc ε‖ + ‖B - ω * expE mc nc ε‖ ≤ kappaOf mc nc ^ 3)
    {F : LatFace} (hF : IsLatFace F) {t : ℤ × ℤ → ℝ} {a Bd : ℝ}
    (ht : ∀ i, |t (corner F i) - (rowX A B (corner F i) + a)| ≤ Bd)
    (hBd : 2 * Bd ≤ (3 * √3 / 8) ^ 2 / 16) (j : Fin 3) :
    9 * √3 / 32 ≤ Real.sin (rowAngle t F j) ∧
      |rowAngle t F j - chordAngle (devX A B) F j| ≤ 64 / (3 * √3) * Bd := by
  have hs3 : (0 : ℝ) < √3 := by positivity
  have hτ : (0 : ℝ) < 3 * √3 / 8 := by positivity
  have hq : t = (fun v => rowX A B v + a) + (t - fun v => rowX A B v + a) := by
    funext v; simp
  obtain ⟨h1, h2⟩ := rowAngle_persist (q := fun v => rowX A B v + a)
    (φ := t - fun v => rowX A B v + a) (F := F) (B := 2 * Bd) hτ
    (fun k => by rw [rowAngle_add_const]; exact (lemmaP_rowAngle hε hℓ hc hF k).2)
    (fun k k' => by
      simp only [Pi.sub_apply]
      have a1 := ht k
      have a2 := ht k'
      calc |t (corner F k) - (rowX A B (corner F k) + a) -
            (t (corner F k') - (rowX A B (corner F k') + a))|
          ≤ |t (corner F k) - (rowX A B (corner F k) + a)| +
              |t (corner F k') - (rowX A B (corner F k') + a)| := abs_sub _ _
        _ ≤ Bd + Bd := add_le_add a1 a2
        _ = 2 * Bd := by ring) hBd
  rw [← hq] at h1 h2
  refine ⟨by have := h1 j; linarith, ?_⟩
  have h := h2 j
  rw [rowAngle_add_const, ← chordAngle_devX_eq_rowAngle hM hS hF] at h
  calc _ ≤ 4 / (3 * √3 / 8) * (2 * Bd) := h
    _ = 64 / (3 * √3) * Bd := by field_simp; ring

/-! ## (U5)'s `q_out` against Lemma P's row -/

theorem dotC_sub_left (g g' z : ℂ) : dotC (g - g') z = dotC g z - dotC g' z := by
  simp only [dotC, Complex.sub_re, Complex.sub_im]; ring

theorem dotC_add_right (g z z' : ℂ) : dotC g (z + z') = dotC g z + dotC g z' := by
  simp only [dotC, Complex.add_re, Complex.add_im]; ring

theorem dotC_mul_right (g u s : ℂ) : dotC g (u * s) = s.re * dotC g u + s.im * dotC g (I * u) := by
  simp only [dotC, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring

theorem dotC_div_ofReal (g z : ℂ) (r : ℝ) : dotC g (z / (r : ℂ)) = dotC g z / r := by
  simp only [dotC, Complex.div_ofReal_re, Complex.div_ofReal_im]; ring

theorem abs_dotC_le (g z : ℂ) : |dotC g z| ≤ ‖g‖ * ‖z‖ := by
  rw [dotC_eq_re_conj_mul]
  calc _ ≤ ‖(starRingEnd ℂ) g * z‖ := Complex.abs_re_le_norm _
    _ = ‖g‖ * ‖z‖ := by rw [norm_mul, Complex.norm_conj]

/-- **The strip trial against the linear row.** For `(A, B)` with Lemma P's closing equation,
(U5)'s `½ Re (λ₀ + 2πiεs/ℓ + Λ s)` at the strip point `s` of `v` is `rowX A B v` plus a constant,
plus a multiple `g` of the height `Im s` with `|g|` at most the distance of `(A, B)` from the model,
plus `½ Re Λ s`. -/
theorem strip_trial_eq {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (z₀ : ℂ) (ε : ℤ) (lam₀ : ℂ)
    (Λ : ℂ → ℂ) {A B : ℂ} (hcl : (c.1 : ℂ) * A + c.2 * B = 2 * π * I * ((ε : ℝ) : ℂ)) :
    ∃ K g : ℝ, |g| ≤ ‖A - expE c.1 c.2 ε‖ + ‖B - ω * expE c.1 c.2 ε‖ ∧
      ∀ v : ℤ × ℤ,
        (lam₀ + 2 * π * I * ε * stripPt c z₀ v / ‖latZ c‖ + Λ (stripPt c z₀ v)).re / 2 =
          rowX A B v + K + g * (stripPt c z₀ v).im + (Λ (stripPt c z₀ v)).re / 2 := by
  have hz : latZ c = latPt c.1 c.2 := rfl
  have hc0 : latPt c.1 c.2 ≠ 0 := norm_pos_iff.1 hc
  have hn : ((‖latPt c.1 c.2‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc0)
  set AE := expE c.1 c.2 ε with hAE
  set G := slopeG AE (ω * AE) - slopeG A B with hG
  have hAEc : AE * latPt c.1 c.2 = 2 * π * I * ((ε : ℝ) : ℂ) := by
    rw [hAE, expE]; field_simp
  have hclE : ((c.1 : ℂ) * AE + c.2 * (ω * AE)).re = 0 := by
    have : (c.1 : ℂ) * AE + c.2 * (ω * AE) = AE * latPt c.1 c.2 := by rw [latPt]; ring
    rw [this, hAEc]; simp
  have hclA : ((c.1 : ℂ) * A + c.2 * B).re = 0 := by rw [hcl]; simp
  have hG0 : dotC G (latPt c.1 c.2) = 0 := by
    rw [hG, dotC_sub_left, dotC_slopeG_eq_zero _ _ hclE, dotC_slopeG_eq_zero _ _ hclA, sub_zero]
  refine ⟨(lam₀.re - (AE * z₀).re) / 2 + dotC G z₀, dotC G (I * (latZ c / ‖latZ c‖)), ?_, ?_⟩
  · calc |dotC G (I * (latZ c / ‖latZ c‖))| ≤ ‖G‖ * ‖I * (latZ c / ‖latZ c‖)‖ := abs_dotC_le _ _
      _ = ‖G‖ := by
          rw [norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_norm, div_self hc.ne', mul_one]
      _ ≤ ‖AE - A‖ + ‖ω * AE - B‖ := norm_slopeG_sub_le _ _ _ _
      _ = _ := by rw [norm_sub_rev AE, norm_sub_rev (ω * AE)]
  · intro v
    have hs := stripPt_spec hc0 z₀ v
    have e1 : 2 * π * I * (ε : ℂ) * stripPt c z₀ v / ((‖latZ c‖ : ℝ) : ℂ) =
        AE * (latPt v.1 v.2 - z₀) := by
      rw [hAE, expE, stripPt, hz]
      push_cast
      field_simp
    have e2 : (AE * latPt v.1 v.2).re / 2 = rowX AE (ω * AE) v := by
      rw [rowX_eq_re]; congr 2; rw [latPt]; ring
    have e3 : rowX AE (ω * AE) v - rowX A B v = dotC G (latPt v.1 v.2) := by
      obtain ⟨m, n⟩ := v
      rw [rowX_eq_dotC, rowX_eq_dotC, hG, dotC_sub_left]
    have e4 : dotC G (latPt v.1 v.2) =
        dotC G z₀ + (stripPt c z₀ v).im * dotC G (I * (latZ c / ‖latZ c‖)) := by
      rw [← hs, dotC_add_right, dotC_mul_right, hz, dotC_div_ofReal, hG0, zero_div, mul_zero,
        zero_add]
    rw [Complex.add_re, Complex.add_re, e1, mul_sub, Complex.sub_re]
    linarith [e2, e3, e4]

/-! ## Heights at the seams -/

/-- Two corners of a lattice face are equal or one unit step apart. -/
theorem corner_eq_or_step {F : LatFace} (hF : IsLatFace F) (i i' : Fin 3) :
    corner F i = corner F i' ∨ ∃ k : Fin 6, corner F i = corner F i' + ustep k := by
  obtain ⟨p, r, rfl | rfl⟩ := hF <;> fin_cases i <;> fin_cases i' <;>
    simp [upFace, downFace, corner, ustep, Fin.exists_fin_succ, Prod.ext_iff]

/-- Corners of a lattice face have strip heights within `1` of each other. -/
theorem abs_im_corner_sub_le {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (z₀ : ℂ) {F : LatFace}
    (hF : IsLatFace F) (i i' : Fin 3) :
    |(stripPt c z₀ (corner F i)).im - (stripPt c z₀ (corner F i')).im| ≤ 1 := by
  have hc0 : latPt c.1 c.2 ≠ 0 := norm_pos_iff.1 hc
  rcases corner_eq_or_step hF i i' with h | ⟨k, h⟩
  · rw [h, sub_self, abs_zero]; exact zero_le_one
  · rw [h, ← Complex.sub_im, ← norm_stripPt_step hc0 z₀ (corner F i') k]
    exact Complex.abs_im_le_norm _

/-- A lattice face with a corner on the near seam has every corner within `3` of `y_s`. -/
theorem abs_im_corner_sub_near {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (z₀ : ℂ) {T : ℤ}
    (t2 : seamHt ‖latZ c‖ < thrHt c z₀ T) (t3 : thrHt c z₀ T < seamHt ‖latZ c‖ + 1)
    {F : LatFace} (hF : IsLatFace F) {i₀ : Fin 3} (hi₀ : IsSeam c T (corner F i₀)) (i : Fin 3) :
    |(stripPt c z₀ (corner F i)).im - seamHt ‖latZ c‖| ≤ 3 := by
  have h1 := abs_le.1 (abs_im_stripPt_sub_le hc z₀ (abs_three_cH_sub_le hi₀))
  have h2 := abs_le.1 (abs_im_corner_sub_le hc z₀ hF i i₀)
  have h3 : √3 / 3 ≤ 1 := by
    have : √3 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  rw [abs_le]; constructor <;> linarith

/-- A lattice face with a corner on the far seam has every corner within `3` of `y_f`. -/
theorem abs_im_corner_sub_far {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (z₀ : ℂ) {H : ℝ} {Tf : ℤ}
    (t4 : H - seamHt ‖latZ c‖ - 1 ≤ thrHt c z₀ (Tf - 1))
    (t5 : thrHt c z₀ (Tf - 1) < H - seamHt ‖latZ c‖)
    {F : LatFace} (hF : IsLatFace F) {i₀ : Fin 3} (hi₀ : IsSeam (-c.1, -c.2) (1 - Tf) (corner F i₀))
    (i : Fin 3) :
    |(stripPt c z₀ (corner F i)).im - (H - seamHt ‖latZ c‖)| ≤ 3 := by
  have hw : |3 * cH c (corner F i₀) - (Tf - 1)| ≤ offsBound c := by
    have := abs_three_cH_add_le hi₀
    rwa [show -(1 - Tf) = Tf - 1 by ring] at this
  have h1 := abs_le.1 (abs_im_stripPt_sub_le hc z₀ hw)
  have h2 := abs_le.1 (abs_im_corner_sub_le hc z₀ hF i i₀)
  have h3 : √3 / 3 ≤ 1 := by
    have : √3 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  rw [abs_le]; constructor <;> linarith

/-- (U5)'s `Λ` within `3` of either seam height is at most `seamDelta ℓ`. -/
theorem norm_le_seamDelta {ℓ H : ℝ} {Λ : ℂ → ℂ} (hℓ : 32 ≤ ℓ) (hH : 2 * seamHt ℓ + ℓ ≤ H)
    (hb : ∀ z : ℂ, ℓ ≤ z.im → z.im ≤ H - ℓ → ‖Λ z‖ + ℓ * ‖deriv Λ z‖ ≤ 269 * Cyl.cylEta ℓ H z.im)
    {z : ℂ} (hz : |z.im - seamHt ℓ| ≤ 3 ∨ |z.im - (H - seamHt ℓ)| ≤ 3) : ‖Λ z‖ ≤ seamDelta ℓ := by
  have hlog : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
  have ha : 2 * ℓ ≤ seamHt ℓ := by unfold seamHt; nlinarith
  have h1 : ℓ ≤ z.im ∧ z.im ≤ H - ℓ := by
    rcases hz with h | h <;> obtain ⟨h1, h2⟩ := abs_le.1 h <;> constructor <;> linarith
  have hb' := hb z h1.1 h1.2
  have hd : 0 ≤ ℓ * ‖deriv Λ z‖ := by positivity
  have he := cylEta_seam hℓ hH hz
  unfold seamDelta
  linarith

/-! ## The flat star between the ends -/

/-- **The flat star from (U5)** (spec obligation (ii) of the seam-load packet). For `G` with (U5)'s
representation on the strip of height `H`, every lattice point whose strip height lies in
`[2ℓ + 2, H − 2ℓ − 2]` has chord excess `0` for `G` read in the strip coordinate: on its star
`‖Λ‖ ≤ 538 e^{−4π} ≤ 1/20`, so `seam_star_of_cyl` gives the six sectors positively oriented and
within `13 · 538 e^{−4π}` of the model's angles. -/
theorem chordExcess_eq_zero_of_strip {G Λ : ℂ → ℂ} {lam₀ z₀ : ℂ} {mc nc ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hℓ : 32 * π ≤ ellOf mc nc) {H : ℝ}
    (hG : ∀ z ∈ Cyl.strip H, deriv G z = cexp (lam₀ + 2 * π * I * ε * z / ellOf mc nc + Λ z))
    (hΛ : ∀ z : ℂ, ellOf mc nc ≤ z.im → z.im ≤ H - ellOf mc nc →
      ‖Λ z‖ + ellOf mc nc * ‖deriv Λ z‖ ≤ 269 * Cyl.cylEta (ellOf mc nc) H z.im)
    {v : ℤ × ℤ} (hv1 : 2 * ellOf mc nc + 2 ≤ (stripPt (mc, nc) z₀ v).im)
    (hv2 : (stripPt (mc, nc) z₀ v).im ≤ H - 2 * ellOf mc nc - 2) :
    chordExcess (fun u => G (stripPt (mc, nc) z₀ u)) v = 0 := by
  have hπ := Real.pi_pos
  have hℓ0 : 0 < ellOf mc nc := by linarith
  have hc : latPt mc nc ≠ 0 := latPt_ne_zero_of_ell hℓ0
  have hs3 : √3 / 3 ≤ 1 := by
    have : √3 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hs0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have he : Real.exp (-4 * π) ≤ 1 / 160000 := by
    rw [neg_mul]; exact FixedSep.GermCylTests.exp_neg_four_pi_le
  have he0 := Real.exp_pos (-4 * π)
  set t := (stripPt (mc, nc) z₀ v).im with ht
  set δ := 269 * (2 * Real.exp (-4 * π)) with hδdef
  have hδ : δ ≤ 1 / 20 := by rw [hδdef]; linarith
  have hslab : CylRep G Λ lam₀ (ellOf mc nc) ε δ (slab t (1 + √3 / 3)) := by
    refine cylRep_slab hℓ0 hG hΛ (by linarith) (by linarith) fun y hy => ?_
    obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    have e1 : Real.exp (-2 * π * y / ellOf mc nc) ≤ Real.exp (-4 * π) := by
      apply Real.exp_le_exp.2
      rw [div_le_iff₀ hℓ0]
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * ellOf mc nc ≤ y by linarith) hπ.le]
    have e2 : Real.exp (-2 * π * (H - y) / ellOf mc nc) ≤ Real.exp (-4 * π) := by
      apply Real.exp_le_exp.2
      rw [div_le_iff₀ hℓ0]
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * ellOf mc nc ≤ H - y by linarith) hπ.le]
    unfold Cyl.cylEta
    rw [hδdef]; linarith
  have hseg : ∀ j : Fin 6, CylRep G Λ lam₀ (ellOf mc nc) ε δ
      (segment ℝ (stripPt (mc, nc) z₀ v) (stripPt (mc, nc) z₀ (v + ustep j))) := by
    intro j
    refine cylRep_mono hslab fun z hz => ?_
    have hstep : |(stripPt (mc, nc) z₀ (v + ustep j)).im - t| ≤ 1 := by
      rw [ht, ← Complex.sub_im, ← norm_stripPt_step (c := (mc, nc)) hc z₀ v j]
      exact Complex.abs_im_le_norm _
    exact abs_im_sub_le_of_mem_segment hz (by rw [sub_self, abs_zero]; positivity)
      (hstep.trans (by linarith))
  have hεr : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by rcases hε with rfl | rfl <;> norm_num
  exact chordExcess_eq_zero_of_model hεr hℓ (θ := 13 * δ)
    (by rw [hδdef]; linarith [Real.pi_gt_three])
    (fun k => (seam_star_of_cyl hε hℓ hδ v k (fun j _ => hseg j)).1)
    (fun k => (seam_star_of_cyl hε hℓ hδ v k (fun j _ => hseg j)).2)

/-- The seam term's constant: `(64/(3√3)) (3κ³ + seamDelta ℓ / 2) ≤ 9200/ℓ³` for `ℓ ≥ 4644`. -/
theorem seam_dterm_le {ℓ : ℝ} (hℓ : 4644 ≤ ℓ) :
    64 / (3 * √3) * (3 * (2 * π / ℓ) ^ 3 + seamDelta ℓ / 2) ≤ 9200 / ℓ ^ 3 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hd : seamDelta ℓ ≤ 807 / ℓ ^ 6 := seamDelta_le (by linarith)
  have hs3 : (1.732 : ℝ) ≤ √3 := by
    rw [show (1.732 : ℝ) = √(1.732 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hπ := Real.pi_lt_d4
  have hπ0 := Real.pi_pos
  have hπ3 : π ^ 3 ≤ 31.0065 := by
    have : π ^ 3 ≤ 3.1416 ^ 3 := by gcongr
    linarith [show (3.1416 : ℝ) ^ 3 ≤ 31.0065 by norm_num]
  have h6 : 807 / ℓ ^ 6 ≤ 1 / ℓ ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (4644 : ℝ) ^ 3 ≤ ℓ ^ 3 := by gcongr
    have e : ℓ ^ 6 = ℓ ^ 3 * ℓ ^ 3 := by ring
    rw [e]
    nlinarith [pow_pos hℓ0 3]
  have hsd : 0 ≤ seamDelta ℓ := by unfold seamDelta; positivity
  have hk : (2 * π / ℓ) ^ 3 = 8 * π ^ 3 / ℓ ^ 3 := by rw [div_pow]; ring
  have hX0 : 0 ≤ 3 * (2 * π / ℓ) ^ 3 + seamDelta ℓ / 2 := add_nonneg (by positivity) (by linarith)
  have hXY : 3 * (2 * π / ℓ) ^ 3 + seamDelta ℓ / 2 ≤
      3 * (8 * 31.0065 / ℓ ^ 3) + 1 / ℓ ^ 3 / 2 := by
    rw [hk]
    have : 8 * π ^ 3 / ℓ ^ 3 ≤ 8 * 31.0065 / ℓ ^ 3 := by gcongr
    linarith [hd.trans h6]
  have hs : 64 / (3 * √3) ≤ 64 / (3 * 1.732) := by gcongr
  calc 64 / (3 * √3) * (3 * (2 * π / ℓ) ^ 3 + seamDelta ℓ / 2)
      ≤ 64 / (3 * 1.732) * (3 * (2 * π / ℓ) ^ 3 + seamDelta ℓ / 2) :=
        mul_le_mul_of_nonneg_right hs hX0
    _ ≤ 64 / (3 * 1.732) * (3 * (8 * 31.0065 / ℓ ^ 3) + 1 / ℓ ^ 3 / 2) :=
        mul_le_mul_of_nonneg_left hXY (by positivity)
    _ = 64 / (3 * 1.732) * (3 * (8 * 31.0065) + 1 / 2) / ℓ ^ 3 := by ring
    _ ≤ 9200 / ℓ ^ 3 := by gcongr; norm_num

/-- `q_out` at a band label, through (U5) on the strip. -/
theorem qOut_bandLabel_eq {hP : N.IsPrimeSixNet} {f : N.FlatPt → ℂ} (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    {z₀ : ℂ} {H : ℝ} (hz₀ : -Y + 1 + √3 / 3 ≤ bandY c z₀)
    (hz₀H : bandY c z₀ + H + 1 + √3 / 3 ≤ Y) {ε : ℤ} {lam₀ : ℂ} {Λ : ℂ → ℂ}
    (hd : ∀ z ∈ Cyl.strip H,
      deriv (fun z => f (latChart hP.1 (bandLabel N x₀ k₀ c) (z₀ + latZ c / ‖latZ c‖ * z))) z =
        cexp (lam₀ + 2 * π * I * ε * z / ‖latZ c‖ + Λ z))
    {v : ℤ × ℤ} (hv : stripPt c z₀ v ∈ Cyl.strip H) :
    qOut hP.1 f (bandLabel N x₀ k₀ c v) =
      (lam₀ + 2 * π * I * ε * stripPt c z₀ v / ‖latZ c‖ + Λ (stripPt c z₀ v)).re / 2 := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hc0 : latPt c.1 c.2 ≠ 0 := norm_pos_iff.1 hc
  have hy := bandY_latZ_eq hc z₀ v
  obtain ⟨hv1, hv2⟩ := hv
  have hs3 : (0 : ℝ) < √3 := by positivity
  have hvint : v ∈ latInt (bandFaces c Y) := by
    refine mem_latInt_band hc ?_
    have hb : |bandY c (latZ v)| < Y - 1 := by
      rw [hy, abs_lt]; constructor <;> linarith
    linarith
  have hφ := isLatChart_band h h6 hcone hc hcR hclose hband
  have hop := hop_band h h6 hcone hc hcR hclose hband v hvint
  have key := norm_deriv_latChart h hφ hvint hop f
  set G : ℂ → ℂ := fun z => f (latChart hP.1 (bandLabel N x₀ k₀ c) (z₀ + latZ c / ‖latZ c‖ * z))
    with hG
  have hn : ((‖latZ c‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have hcomp : (f ∘ latChart hP.1 (bandLabel N x₀ k₀ c)) =
      G ∘ fun w : ℂ => (w - z₀) * ‖latZ c‖ / latZ c := by
    funext w
    simp only [Function.comp_apply, hG]
    have hz : latZ c ≠ 0 := norm_pos_iff.1 hc
    congr 2
    field_simp
    ring
  have hGd : DifferentiableAt ℂ G (stripPt c z₀ v) :=
    differentiableAt_of_deriv_ne_zero (by rw [hd _ ⟨hv1, hv2⟩]; exact Complex.exp_ne_zero _)
  have haff : HasDerivAt (fun w : ℂ => (w - z₀) * ‖latZ c‖ / latZ c) (‖latZ c‖ / latZ c)
      (latZ v) := by
    have := (((hasDerivAt_id (latZ v)).sub_const z₀).mul_const ((‖latZ c‖ : ℝ) : ℂ)).div_const
      (latZ c)
    simpa using this
  have hder := HasDerivAt.comp (latZ v) (hh₂ := hGd.hasDerivAt) haff
  unfold qOut
  rw [← key, hcomp, hder.deriv, norm_mul, hd _ ⟨hv1, hv2⟩, Complex.norm_exp, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hc.ne', mul_one, Real.log_exp]

/-! ## Deep faces -/

/-- On a lattice face the linear row plus a constant has the chord angles of the exponential. -/
theorem rowAngle_rowX_add {A B : ℂ} (hM : ModulusEq A B) (hS : 0 < sinhSq (A / 2)) (a : ℝ)
    {F : LatFace} (hF : IsLatFace F) (j : Fin 3) :
    rowAngle (fun v => rowX A B v + a) F j = chordAngle (devX A B) F j := by
  rw [rowAngle_add_const, chordAngle_devX_eq_rowAngle hM hS hF]

/-- Off both seams a star is all two-sided deep or all not (the first step of `refDefect2_off_seams`). -/
theorem deep2_all_or_none {c : ℤ × ℤ} {T Tf : ℤ} {v : ℤ × ℤ}
    (hn : ¬IsSeam c T v) (hf : ¬IsSeam (-c.1, -c.2) (1 - Tf) v) :
    (∀ k, Deep2 c T Tf (sector v k).1) ∨ ∀ k, ¬Deep2 c T Tf (sector v k).1 := by
  simp only [IsSeam, not_and_or, not_exists, not_not] at hn hf
  simp only [deep2_iff, not_and_or]
  rcases hn with hn | hn
  · exact Or.inr fun k => Or.inl (hn k)
  · rcases hf with hf | hf
    · exact Or.inr fun k => Or.inr (hf k)
    · exact Or.inl fun k => ⟨hn k, hf k⟩

/-- A two-sided deep lattice face has a corner on one of the seams, or all six sectors at each of
its corners are two-sided deep: the faces where the trial mixes `rowX A B + a` with `qOut` are
among those `tube_placed` bounds. -/
theorem deep2_face_seam_or_deep {c : ℤ × ℤ} {T Tf : ℤ} {F : LatFace} (hF : IsLatFace F)
    (hD : Deep2 c T Tf F) :
    (∃ i, IsSeam c T (corner F i) ∨ IsSeam (-c.1, -c.2) (1 - Tf) (corner F i)) ∨
      ∀ i k, Deep2 c T Tf (sector (corner F i) k).1 := by
  by_contra h
  push Not at h
  obtain ⟨hs, i, k, hk⟩ := h
  obtain ⟨j, hj⟩ := exists_sector_corner hF i
  rcases deep2_all_or_none (hs i).1 (hs i).2 with h' | h'
  · exact hk (h' k)
  · exact h' j (by rw [hj]; exact hD)

/-! ## The tube placed -/

/-- **The tube** (E4 part 2, proof §5 lines 142–161). Under the hypotheses of `seam_lemmas_placed`:
the winding `ε` of (U5); Lemma P's pair `(A, B)` with `0 < sinhSq (A/2)`; the thresholds `T`, `Tf`
with the six height bounds and the centroid band of the two-sided deep faces; disjoint seam labels;
both seam lemmas for the two-sided reference defect of the lattice model (bound `7300/ℓ²`, cycles of
at most `4ℓ` vertices, zero sums); the reference defect `0` off both seams at strip heights in
`[2ℓ + 2, H − 2ℓ − 2]`; loads equal to it at the labels of both seams, each of dual size at most
`84300/(√ℓ τ)` on each seam; and constants `a`, `b` such that on every lattice face with a corner on
the near seam, a trial taking at each corner the value of `qOut` or of `rowX A B + a` has sines at
least `9√3/32` and row angles within `9200/ℓ³` of the chord angles of `devX A B`, and likewise at
the far seam with `qOut + b`. -/
theorem tube_placed {hP : N.IsPrimeSixNet} {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hℓ : 4644 ≤ ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c)
    (hpole : ∀ u : ℤ × ℤ, ‖latZ u‖ < R → |bandY c (latZ u)| < Y → devLabel N x₀ k₀ u ≠ h₀)
    {z₀ : ℂ} {H : ℝ} (hz₀ : -Y + 1 + √3 / 3 ≤ bandY c z₀)
    (hz₀H : bandY c z₀ + H + 1 + √3 / 3 ≤ Y) (hH : 2 * seamHt ‖latZ c‖ + ‖latZ c‖ ≤ H) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    ∃ A B : ℂ, (c.1 : ℂ) * A + c.2 * B = 2 * π * I * ((ε : ℝ) : ℂ) ∧ ModulusEq A B ∧
      0 < sinhSq (A / 2) ∧
      ‖A - expE c.1 c.2 ε‖ + ‖B - ω * expE c.1 c.2 ε‖ ≤ kappaOf c.1 c.2 ^ 3 ∧
    ∃ T Tf : ℤ, T + 2 * offsBound c < Tf ∧
      thrHt c z₀ (T - 1) ≤ seamHt ‖latZ c‖ ∧ seamHt ‖latZ c‖ < thrHt c z₀ T ∧
      thrHt c z₀ T < seamHt ‖latZ c‖ + 1 ∧
      H - seamHt ‖latZ c‖ - 1 ≤ thrHt c z₀ (Tf - 1) ∧ thrHt c z₀ (Tf - 1) < H - seamHt ‖latZ c‖ ∧
      H - seamHt ‖latZ c‖ ≤ thrHt c z₀ Tf ∧
      (∀ F : LatFace, Deep2 c T Tf F ↔ seamHt ‖latZ c‖ < centroidHt c z₀ F ∧
        centroidHt c z₀ F < H - seamHt ‖latZ c‖) ∧
      Disjoint (seamSet (bandLabel N x₀ k₀ c) c T)
        (seamSet (bandLabel N x₀ k₀ c) (-c.1, -c.2) (1 - Tf)) ∧
      (∀ v, IsSeam c T v →
        |refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf v| ≤ 7300 / ‖latZ c‖ ^ 2) ∧
      (∀ v, IsSeam c T v → ∃ n : ℕ, ∃ j : ℤ, 1 ≤ n ∧ (n : ℝ) ≤ 4 * ‖latZ c‖ ∧ 0 < j ∧
        (seamNext c T)^[n] v = v + j • c) ∧
      (∀ v, IsSeam c T v → ∀ (n : ℕ) (j : ℤ), 1 ≤ n → (n : ℝ) ≤ 4 * ‖latZ c‖ →
        (seamNext c T)^[n] v = v + j • c →
        ∑ i ∈ Finset.range n,
          refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf ((seamNext c T)^[i] v) = 0) ∧
      (∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v →
        |refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf v| ≤ 7300 / ‖latZ c‖ ^ 2) ∧
      (∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → ∃ n : ℕ, ∃ j : ℤ, 1 ≤ n ∧
        (n : ℝ) ≤ 4 * ‖latZ c‖ ∧ 0 < j ∧
        (seamNext (-c.1, -c.2) (1 - Tf))^[n] v = v + j • (-c.1, -c.2)) ∧
      (∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → ∀ (n : ℕ) (j : ℤ), 1 ≤ n →
        (n : ℝ) ≤ 4 * ‖latZ c‖ →
        (seamNext (-c.1, -c.2) (1 - Tf))^[n] v = v + j • (-c.1, -c.2) →
        ∑ i ∈ Finset.range n, refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf
          ((seamNext (-c.1, -c.2) (1 - Tf))^[i] v) = 0) ∧
      (∀ v, ¬IsSeam c T v → ¬IsSeam (-c.1, -c.2) (1 - Tf) v →
        2 * ‖latZ c‖ + 2 ≤ (stripPt c z₀ v).im → (stripPt c z₀ v).im ≤ H - 2 * ‖latZ c‖ - 2 →
        refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf v = 0) ∧
      (∃ x : Fin N.V → ℝ,
        (∀ v, IsSeam c T v → x (bandLabel N x₀ k₀ c v) =
          refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf v) ∧
        ∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → x (bandLabel N x₀ k₀ c v) =
          refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf v) ∧
      (∀ (free : Finset (Fin N.V)) (q : Fin N.V → ℝ) (τ : ℝ), 0 < τ → N.SineMargin q τ →
        ∀ x : Fin N.V → ℝ,
        (∀ v, IsSeam c T v → x (bandLabel N x₀ k₀ c v) =
          refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf v) →
        (∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → x (bandLabel N x₀ k₀ c v) =
          refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf v) →
        N.DualLe free q (fun y => if y ∈ seamSet (bandLabel N x₀ k₀ c) c T then x y else 0)
          (84300 / √‖latZ c‖ / τ) ∧
        N.DualLe free q
          (fun y => if y ∈ seamSet (bandLabel N x₀ k₀ c) (-c.1, -c.2) (1 - Tf) then x y else 0)
          (84300 / √‖latZ c‖ / τ)) ∧
    ∃ a b : ℝ,
      (∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam c T (corner F i₀) →
        ∀ t : ℤ × ℤ → ℝ,
        (∀ i, t (corner F i) = qOut hP.1 f (bandLabel N x₀ k₀ c (corner F i)) ∨
          t (corner F i) = rowX A B (corner F i) + a) →
        ∀ j, 9 * √3 / 32 ≤ Real.sin (rowAngle t F j) ∧
          |rowAngle t F j - chordAngle (devX A B) F j| ≤ 9200 / ‖latZ c‖ ^ 3) ∧
      ∀ F : LatFace, IsLatFace F → ∀ i₀ : Fin 3, IsSeam (-c.1, -c.2) (1 - Tf) (corner F i₀) →
        ∀ t : ℤ × ℤ → ℝ,
        (∀ i, t (corner F i) = qOut hP.1 f (bandLabel N x₀ k₀ c (corner F i)) + b ∨
          t (corner F i) = rowX A B (corner F i) + a) →
        ∀ j, 9 * √3 / 32 ≤ Real.sin (rowAngle t F j) ∧
          |rowAngle t F j - chordAngle (devX A B) F j| ≤ 9200 / ‖latZ c‖ ^ 3 := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hπ := Real.pi_pos
  have hℓ1 : 1 ≤ ‖latZ c‖ := by linarith
  have hc0 : 0 < ‖latZ c‖ := by linarith
  have hc2 : 2 < ‖latZ c‖ := by linarith
  have hR : 1 ≤ R := by linarith [norm_nonneg (latZ c)]
  have hcne : latPt c.1 c.2 ≠ 0 := norm_pos_iff.1 hc0
  have hell : ellOf c.1 c.2 = ‖latZ c‖ := rfl
  have hℓ32 : 32 * π ≤ ellOf c.1 c.2 := by rw [hell]; linarith [Real.pi_lt_d2]
  have hlog : 0 ≤ Real.log ‖latZ c‖ := Real.log_nonneg (by linarith)
  have ha2 : 2 * ‖latZ c‖ ≤ seamHt ‖latZ c‖ := by unfold seamHt; nlinarith
  -- (U5) on the strip, one call; the seams placed on it, one call (obligation (i))
  obtain ⟨ε, hε, lam₀, Λ, -, hd, hb⟩ :=
    strip_latChart_cylinder_band hU h6 hcone hc2 hcR hclose hband hembc hpole hz₀ hz₀H
      (by linarith)
  have hεr : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨T, Tf, hTT, t1, t2, t3, t4, t5, t6, hD, hn1, hn2, hf1, hf2, -, -, hsm⟩ :=
    seam_hyps_strip (mc := c.1) (nc := c.2) (z₀ := z₀) hε (by rw [hell]; exact hℓ) hd hb hH
  replace hTT : T + 2 * offsBound c < Tf := hTT
  replace t1 : thrHt c z₀ (T - 1) ≤ seamHt ‖latZ c‖ := t1
  replace t2 : seamHt ‖latZ c‖ < thrHt c z₀ T := t2
  replace t3 : thrHt c z₀ T < seamHt ‖latZ c‖ + 1 := t3
  replace t4 : H - seamHt ‖latZ c‖ - 1 ≤ thrHt c z₀ (Tf - 1) := t4
  replace t5 : thrHt c z₀ (Tf - 1) < H - seamHt ‖latZ c‖ := t5
  replace t6 : H - seamHt ‖latZ c‖ ≤ thrHt c z₀ Tf := t6
  replace hD : ∀ F : LatFace, Deep2 c T Tf F ↔ seamHt ‖latZ c‖ < centroidHt c z₀ F ∧
      centroidHt c z₀ F < H - seamHt ‖latZ c‖ := hD
  -- Lemma P (obligation (iii))
  obtain ⟨A, B, hcl, hM, hS, hκ, -⟩ := lemmaP (mc := c.1) (nc := c.2) hεr (by linarith)
  -- both seam lemmas for the lattice model
  have hmod : latModel hP.1 f x₀ k₀ c = fun u =>
      f (latChart hP.1 (bandLabel N x₀ k₀ c) (z₀ + latZ c / ‖latZ c‖ * stripPt c z₀ u)) :=
    funext fun v => latModel_eq_stripPt hP.1 f hcne z₀ v
  have hZper : ∀ v, latModel hP.1 f x₀ k₀ c (v + c) = latModel hP.1 f x₀ k₀ c v :=
    latModel_add hP.1 f hc0
  have hZper' : ∀ v, latModel hP.1 f x₀ k₀ c (v + (c.1, c.2)) = latModel hP.1 f x₀ k₀ c v :=
    fun v => hZper v
  obtain ⟨n1, n2, n3, f1, f2, f3, o⟩ :=
    seam_lemmas_two_sided (mc := c.1) (nc := c.2) hεr hℓ32 hcl hM hκ (T := T) (Tf := Tf)
      (θ := 13 * seamDelta (ellOf c.1 c.2)) (Z := latModel hP.1 f x₀ k₀ c) hTT.le hZper'
      (by rw [hmod]; exact hn1) (by rw [hmod]; exact hn2) (by rw [hmod]; exact hf1)
      (by rw [hmod]; exact hf2) hsm
  have hbd := seam_bound_le (mc := c.1) (nc := c.2) (by rw [hell]; exact hℓ)
  rw [hell] at hbd
  -- off both seams, between the ends (obligation (ii))
  have hflat : ∀ v, ¬IsSeam c T v → ¬IsSeam (-c.1, -c.2) (1 - Tf) v →
      2 * ‖latZ c‖ + 2 ≤ (stripPt c z₀ v).im → (stripPt c z₀ v).im ≤ H - 2 * ‖latZ c‖ - 2 →
      refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf v = 0 := by
    intro v hn hf hv1 hv2
    rcases o v hn hf with h0 | h0
    · exact h0
    · refine h0.trans ?_
      rw [hmod]
      exact chordExcess_eq_zero_of_strip (mc := c.1) (nc := c.2) hε hℓ32 hd hb hv1 hv2
  -- the seam labels and their loads
  have hdisj := disjoint_seamSet hℓ1 hcR hband hembc hz₀ hz₀H hH hTT.le t2 t3 t4 t5
  have hnear : ∀ v, IsSeam c T v → |bandY c (latZ v)| + 1 < Y :=
    fun v hv => abs_bandY_add_one_lt_near hℓ1 hz₀ hz₀H hH t2 t3 hv
  have hfar : ∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → |bandY c (latZ v)| + 1 < Y :=
    fun v hv => abs_bandY_add_one_lt_far hℓ1 hz₀ hz₀H hH t4 t5 hv
  have hPper : ∀ v, devX A B (v + c) = devX A B v := fun v =>
    devX_add_period A B (exp_eq_one_of_winding A B (k := ε) (by rw [hcl, Complex.ofReal_intCast])) v
  -- the trial at the seams
  obtain ⟨K, g, hg, hQ⟩ := strip_trial_eq hc0 z₀ ε lam₀ Λ hcl
  have hκdef : kappaOf c.1 c.2 = 2 * π / ‖latZ c‖ := rfl
  have hκ0 : 0 ≤ kappaOf c.1 c.2 := by rw [hκdef]; positivity
  have hg' : |g| ≤ kappaOf c.1 c.2 ^ 3 := hg.trans hκ
  have hsd0 : 0 ≤ seamDelta ‖latZ c‖ := by unfold seamDelta; positivity
  obtain ⟨Bd, hBd_def⟩ : ∃ Bd : ℝ, Bd = 3 * kappaOf c.1 c.2 ^ 3 + seamDelta ‖latZ c‖ / 2 :=
    ⟨_, rfl⟩
  have hBd0 : 0 ≤ Bd := by rw [hBd_def]; linarith [pow_nonneg hκ0 3]
  have hBd : 2 * Bd ≤ (3 * √3 / 8) ^ 2 / 16 := by
    have hk : kappaOf c.1 c.2 ≤ 1 / 16 := by
      rw [hκdef, div_le_iff₀ hc0]; linarith [Real.pi_lt_d2]
    have hk3 : kappaOf c.1 c.2 ^ 3 ≤ (1 / 16) ^ 3 := pow_le_pow_left₀ hκ0 hk 3
    have hsd : seamDelta ‖latZ c‖ ≤ 1 / 1000 := by
      refine (seamDelta_le hℓ1).trans ?_
      have : (4644 : ℝ) ^ 6 ≤ ‖latZ c‖ ^ 6 := by gcongr
      calc 807 / ‖latZ c‖ ^ 6 ≤ 807 / 4644 ^ 6 := by gcongr
        _ ≤ 1 / 1000 := by norm_num
    have h3 : (3 * √3 / 8) ^ 2 = 27 / 64 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h3, hBd_def]; linarith
  have hfin : 64 / (3 * √3) * Bd ≤ 9200 / ‖latZ c‖ ^ 3 := by
    rw [hBd_def, hκdef]; exact seam_dterm_le hℓ
  have htilt : ∀ y s r : ℝ, |y - s| ≤ 3 → |r| ≤ seamDelta ‖latZ c‖ → |g * (y - s) + r / 2| ≤ Bd := by
    intro y s r hy hr
    have h1 : |g * (y - s)| ≤ kappaOf c.1 c.2 ^ 3 * 3 := by
      rw [abs_mul]; exact mul_le_mul hg' hy (abs_nonneg _) (pow_nonneg hκ0 3)
    have h2 : |r / 2| = |r| / 2 := by rw [abs_div, abs_two]
    rw [hBd_def]
    calc |g * (y - s) + r / 2| ≤ |g * (y - s)| + |r / 2| := abs_add_le _ _
      _ ≤ _ := by rw [h2]; linarith
  refine ⟨ε, hε, A, B, hcl, hM, hS, hκ, T, Tf, hTT, t1, t2, t3, t4, t5, t6, hD, hdisj,
    fun v hv => (n1 v hv).trans hbd, n2, n3, fun v hv => (f1 v hv).trans hbd, f2, f3, hflat,
    exists_seam_loads
      (fun v w hv hw e => hmod_band hc0 hR hband hembc v
        (mem_latVerts_band hc0 (hnear v hv)) w (mem_latVerts_band hc0 (hnear w hw)) e)
      (fun v w hv hw e => hmod_band hc0 hR hband hembc v
        (mem_latVerts_band hc0 (hfar v hv)) w (mem_latVerts_band hc0 (hfar w hw)) e)
      hdisj (refDefect2_add hZper hPper),
    fun free q τ hτ hq x hxn hxf =>
      ⟨dualLe_seam_near hτ hq h h6 hcone hℓ1 hcR hclose hband hembc hz₀ hz₀H hH t2 t3 hxn
          (fun v hv => (n1 v hv).trans hbd) n2 n3,
        dualLe_seam_far hτ hq h h6 hcone hℓ1 hcR hclose hband hembc hz₀ hz₀H hH t4 t5 hxf
          (fun v hv => (f1 v hv).trans hbd) f2 f3⟩,
    K + g * seamHt ‖latZ c‖, g * (2 * seamHt ‖latZ c‖ - H), ?_, ?_⟩
  · intro F hF i₀ hi₀ t ht j
    have hcor : ∀ i, |t (corner F i) - (rowX A B (corner F i) + (K + g * seamHt ‖latZ c‖))| ≤
        Bd := by
      intro i
      have hy := abs_im_corner_sub_near hc0 z₀ t2 t3 hF hi₀ i
      obtain ⟨hy1, hy2⟩ := abs_le.1 hy
      rcases ht i with e | e
      · have hmem : stripPt c z₀ (corner F i) ∈ Cyl.strip H := ⟨by linarith, by linarith⟩
        have hΛ := norm_le_seamDelta (by linarith) hH hb (Or.inl hy)
        have key : t (corner F i) - (rowX A B (corner F i) + (K + g * seamHt ‖latZ c‖)) =
            g * ((stripPt c z₀ (corner F i)).im - seamHt ‖latZ c‖) +
              (Λ (stripPt c z₀ (corner F i))).re / 2 := by
          rw [e, qOut_bandLabel_eq (hP := hP) h6 hcone hc0 hcR hclose hband hz₀ hz₀H hd hmem, hQ]; ring
        rw [key]
        exact htilt _ _ _ hy ((Complex.abs_re_le_norm _).trans hΛ)
      · rw [e, sub_self, abs_zero]; exact hBd0
    obtain ⟨hs, hdiff⟩ := seam_face_bound hεr hℓ32 hM hS hκ hF hcor hBd j
    exact ⟨hs, hdiff.trans hfin⟩
  · intro F hF i₀ hi₀ t ht j
    have hcor : ∀ i, |t (corner F i) - (rowX A B (corner F i) + (K + g * seamHt ‖latZ c‖))| ≤
        Bd := by
      intro i
      have hy := abs_im_corner_sub_far hc0 z₀ t4 t5 hF hi₀ i
      obtain ⟨hy1, hy2⟩ := abs_le.1 hy
      rcases ht i with e | e
      · have hmem : stripPt c z₀ (corner F i) ∈ Cyl.strip H := ⟨by linarith, by linarith⟩
        have hΛ := norm_le_seamDelta (by linarith) hH hb (Or.inr hy)
        have key : t (corner F i) - (rowX A B (corner F i) + (K + g * seamHt ‖latZ c‖)) =
            g * ((stripPt c z₀ (corner F i)).im - (H - seamHt ‖latZ c‖)) +
              (Λ (stripPt c z₀ (corner F i))).re / 2 := by
          rw [e, qOut_bandLabel_eq (hP := hP) h6 hcone hc0 hcR hclose hband hz₀ hz₀H hd hmem, hQ]; ring
        rw [key]
        exact htilt _ _ _ hy ((Complex.abs_re_le_norm _).trans hΛ)
      · rw [e, sub_self, abs_zero]; exact hBd0
    obtain ⟨hs, hdiff⟩ := seam_face_bound hεr hℓ32 hM hS hκ hF hcor hBd j
    exact ⟨hs, hdiff.trans hfin⟩

end

end FixedSep.Tube
