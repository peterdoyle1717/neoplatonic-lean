import FixedSep.SeamBand
import FixedSep.EdgeFormTests

/-!
# The seam hypotheses on the band of a long cylinder (C4c part 3b): controls

The exact model `μ E` with the period `(5000, 0)` and `Λ = 0`, on the strip of height
`2ℓ(2 + log ℓ) + ℓ`, meets every hypothesis of `seam_hyps_strip` (positive control). At the seam
vertex `0` of `c = (1, 0)` with threshold `−1`, the one-sided and two-sided deep faces agree on its
star for `Tf = T + 2 offsBound c` and not for `Tf = T + 2 offsBound c − 1` (negative control: the gap
of `deep_iff_deep2_near` is sharp). At `ℓ = 4600` the curvature term of `hsmall` alone exceeds `2π`
(negative control: `hsmall_seam`'s threshold `4644` cannot be lowered to `4600`). At `ℓ = 8` the seam
bound of `cylEta_seam` fails (negative control: its hypothesis `32 ≤ ℓ` cannot be dropped). When both
seam heights are threshold heights, the placed thresholds are the next level up at the near seam and
the level itself at the far one, so that faces with centroid on a seam height are not two-sided deep
(control, general and on an instance for the period `(32, 0)`). A far cutoff strictly below `y_f`, as
the frozen witness's was, leaves faces with centroid in `(y_s, y_f)` outside the two-sided deep region
(negative control).
-/

set_option autoImplicit false

namespace FixedSep.SeamBandTests

noncomputable section

open FixedSep Complex Seam FixedSep.EdgeForm FixedSep.SeamBand
open scoped Real

theorem ell_5000 : ellOf 5000 0 = 5000 := by
  simp [ellOf, latPt]

theorem ell_4600 : ellOf 4600 0 = 4600 := by
  simp [ellOf, latPt]

/-- **Positive control.** The exact model `μ E` with the period `(5000, 0)` and `Λ = 0`, on the strip
of height `2ℓ(2 + log ℓ) + ℓ`, meets every hypothesis of `seam_hyps_strip`: the seams are placed with
the gap, its triangles at the stars of both seams are positively oriented, and `hsmall` holds. -/
theorem seam_hyps_model (lam₀ z₀ : ℂ) :
    ∃ T Tf : ℤ, T + 2 * offsBound (5000, 0) < Tf ∧
      (∀ v, IsSeam (5000, 0) T v → ∀ k, ¬Deep (5000, 0) T (sector v k).1 →
        Ccw (fun u => cylMu (ellOf 5000 0) 1 lam₀ * cylE (ellOf 5000 0) 1 (stripPt (5000, 0) z₀ u))
          v k) ∧
      (∀ v, IsSeam (-5000, -0) (1 - Tf) v → ∀ k, ¬Deep (-5000, -0) (1 - Tf) (sector v k).1 →
        Ccw (fun u => cylMu (ellOf 5000 0) 1 lam₀ * cylE (ellOf 5000 0) 1 (stripPt (5000, 0) z₀ u))
          v k) ∧
      24 * ellOf 5000 0 * (13 * seamDelta (ellOf 5000 0) + 160 / (3 * √3) * kappaOf 5000 0 ^ 2) <
        2 * π := by
  have hℓ : (4644 : ℝ) ≤ ellOf 5000 0 := by rw [ell_5000]; norm_num
  have hℓ0 : (0 : ℝ) < ellOf 5000 0 := by linarith
  obtain ⟨T, Tf, hTT, -, -, -, -, -, -, -, hn, -, hf, -, -, -, hs⟩ :=
    seam_hyps_strip (G := fun z => cylMu (ellOf 5000 0) 1 lam₀ * cylE (ellOf 5000 0) 1 z)
      (Λ := fun _ => 0) (lam₀ := lam₀) (z₀ := z₀) (mc := 5000) (nc := 0) (ε := 1)
      (H := 2 * seamHt (ellOf 5000 0) + ellOf 5000 0) (Or.inl rfl) hℓ
      (fun z _ =>
        (EdgeFormTests.cylRep_model hℓ0 (Or.inl rfl) lam₀ Set.univ z (Set.mem_univ z)).2.1)
      (fun z _ _ => by
        simp only [deriv_const, norm_zero, mul_zero, add_zero]
        exact mul_nonneg (by norm_num) (Cyl.cylEta_nonneg _ _ _))
      le_rfl
  exact ⟨T, Tf, hTT, hn, hf, hs⟩

/-- **Negative control: the gap is sharp.** At the seam vertex `0` of `c = (1, 0)` with threshold
`−1` (`offsBound c = 2`), the one-sided deep faces of its star are the two-sided ones for
`Tf = 3 = T + 2 offsBound c` (`deep_iff_deep2_near`), and not for `Tf = 2`: the sector `1` is deep
but not two-sided deep. -/
theorem deep2_gap_sharp :
    offsBound (1, 0) = 2 ∧ IsSeam (1, 0) (-1) (0, 0) ∧
      (∀ k, Deep (1, 0) (-1) (sector (0, 0) k).1 ↔ Deep2 (1, 0) (-1) 3 (sector (0, 0) k).1) ∧
      ¬(Deep (1, 0) (-1) (sector (0, 0) 1).1 ↔ Deep2 (1, 0) (-1) 2 (sector (0, 0) 1).1) := by
  have hb : offsBound (1, 0) = 2 := by norm_num [offsBound]
  have hs : IsSeam (1, 0) (-1) (0, 0) := by
    refine ⟨⟨0, ?_⟩, ⟨4, ?_⟩⟩ <;> simp [Deep, fH_sector, offs, cH]
  refine ⟨hb, hs, fun k => deep_iff_deep2_near (by rw [hb]; norm_num) hs k, ?_⟩
  simp [Deep, Deep2, fH_sector, offs, cH]

/-- **Negative control.** At `ℓ = 4600` the curvature term of `hsmall` alone exceeds `2π`, so `hsmall`
fails for every `θ ≥ 0`: the threshold `4644` of `hsmall_seam` cannot be lowered to `4600`. -/
theorem hsmall_fails_4600 (θ : ℝ) (hθ : 0 ≤ θ) :
    ¬24 * ellOf 4600 0 * (θ + 160 / (3 * √3) * kappaOf 4600 0 ^ 2) < 2 * π := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_gt_d4
  have hs3 : √3 < 17321 / 10000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3' : √3 ≤ 17321 / 10000 := hs3.le
  rw [kappaOf, ell_4600, not_lt]
  have e : (24 : ℝ) * 4600 * (160 / (3 * √3) * (2 * π / 4600) ^ 2) =
      5120 * π ^ 2 / (√3 * 4600) := by
    field_simp
    ring
  have h1 : 2 * π ≤ 5120 * π ^ 2 / (√3 * 4600) := by
    rw [le_div_iff₀ (by positivity)]
    have h2 : 2 * π * (√3 * 4600) ≤ 2 * π * (17321 / 10000 * 4600) := by gcongr
    nlinarith [mul_pos hπ (sub_pos.2 hπ4)]
  have h3 : 0 ≤ 24 * (4600 : ℝ) * θ := by positivity
  have e2 : 24 * (4600 : ℝ) * (θ + 160 / (3 * √3) * (2 * π / 4600) ^ 2) =
      24 * 4600 * θ + 24 * 4600 * (160 / (3 * √3) * (2 * π / 4600) ^ 2) := by ring
  rw [e2, e]
  linarith

/-- **Negative control.** At `ℓ = 8` the seam bound of `cylEta_seam` fails at the height
`ℓ(2 + log ℓ) − 3`, on the strip of height `2ℓ(2 + log ℓ) + ℓ`: its hypothesis `32 ≤ ℓ` cannot be
dropped. -/
theorem cylEta_seam_needs_hℓ :
    ¬Cyl.cylEta 8 (2 * seamHt 8 + 8) (seamHt 8 - 3) ≤ 3 * Real.exp (-4 * π) * 8 ^ (-2 * π) := by
  have hπ := Real.pi_gt_three
  have e1 : Real.exp (-2 * π * (seamHt 8 - 3) / 8) =
      Real.exp (-2 * π * seamHt 8 / 8) * Real.exp (3 * π / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : 3 < Real.exp (3 * π / 4) := by
    have := Real.add_one_le_exp (3 * π / 4)
    linarith
  have hA : 0 < Real.exp (-4 * π) * (8 : ℝ) ^ (-2 * π) := by positivity
  have hB := Real.exp_pos (-2 * π * (2 * seamHt 8 + 8 - (seamHt 8 - 3)) / 8)
  have h4 := mul_lt_mul_of_pos_left h3 hA
  unfold Cyl.cylEta
  rw [e1, exp_seamHt (by norm_num : (0 : ℝ) < 8), not_le]
  linarith

/-- **Control: grid-aligned seam heights.** When the near seam height is exactly the height of the
threshold `T₀` and the far one exactly that of `T₁`, the placed thresholds are `T = T₀ + 1` and
`Tf = T₁`: a face whose centroid lies exactly on either seam height (`fH = T₀` or `fH = T₁`) is not
two-sided deep, and the faces one level inside (`fH = T₀ + 1` and `fH = T₁ − 1`) are. -/
theorem placement_grid_aligned {c : ℤ × ℤ} (hc : latPt c.1 c.2 ≠ 0) (hℓ : 32 ≤ ‖latPt c.1 c.2‖)
    (z₀ : ℂ) {H : ℝ} (hH : 2 * seamHt ‖latPt c.1 c.2‖ + ‖latPt c.1 c.2‖ ≤ H) {T₀ T₁ : ℤ}
    (h₀ : thrHt c z₀ T₀ = seamHt ‖latPt c.1 c.2‖)
    (h₁ : thrHt c z₀ T₁ = H - seamHt ‖latPt c.1 c.2‖) :
    ∃ T Tf : ℤ, T = T₀ + 1 ∧ Tf = T₁ ∧
      (∀ F : LatFace, Deep2 c T Tf F ↔ seamHt ‖latPt c.1 c.2‖ < centroidHt c z₀ F ∧
        centroidHt c z₀ F < H - seamHt ‖latPt c.1 c.2‖) ∧
      ∀ F : LatFace, (fH c F = T₀ → ¬Deep2 c T Tf F) ∧ (fH c F = T₁ → ¬Deep2 c T Tf F) ∧
        (fH c F = T₀ + 1 → Deep2 c T Tf F) ∧ (fH c F = T₁ - 1 → Deep2 c T Tf F) := by
  obtain ⟨T, Tf, hTT, hT1, hT2, -, -, hf2, hTf1, hD⟩ := seam_placement hc hℓ z₀ hH
  rw [← h₀] at hT1 hT2
  rw [← h₁] at hf2 hTf1
  have e1 : T₀ < T := by
    by_contra h
    exact absurd (thrHt_le_thrHt c z₀ (not_lt.1 h)) (not_le.2 hT2)
  have e2 : T - 1 ≤ T₀ := by
    by_contra h
    exact absurd (thrHt_lt_thrHt hc z₀ (not_le.1 h)) (not_lt.2 hT1)
  have e3 : T₁ ≤ Tf := by
    by_contra h
    exact absurd (thrHt_lt_thrHt hc z₀ (not_le.1 h)) (not_lt.2 hTf1)
  have e4 : Tf - 1 < T₁ := by
    by_contra h
    exact absurd (thrHt_le_thrHt c z₀ (not_lt.1 h)) (not_le.2 hf2)
  have hob : 0 ≤ offsBound c := by
    unfold offsBound
    exact le_trans (abs_nonneg _) (le_max_right _ _)
  refine ⟨T, Tf, by omega, by omega, hD, fun F => ⟨fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_⟩⟩ <;> unfold Deep2 <;> omega

theorem norm_latPt_32 : ‖latPt 32 0‖ = 32 := by
  simp [latPt]

theorem thrHt_grid (t : ℝ) (T : ℤ) :
    thrHt (32, 0) (-(t : ℂ) * I) T = √3 / 6 * T / 32 + t := by
  have e : latPt 32 0 = 32 := by simp [latPt]
  show (√3 / 6 * T - (-(t : ℂ) * I * (starRingEnd ℂ) (latPt 32 0)).im) / ‖latPt 32 0‖ = _
  rw [norm_latPt_32, e, map_ofNat]
  simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- **Control: a grid-aligned instance.** For the period `(32, 0)`, the origin `z₀ = −y_s i` and the
strip of height `2 y_s + 75√3/4` (`y_s = 32(2 + log 32)`), both seam heights are threshold heights
(those of `0` and `3600`); the placed thresholds are `1` and `3600`, and the faces with centroid on a
seam height are not two-sided deep while those one level inside are. -/
theorem placement_grid_model :
    ∃ T Tf : ℤ, T = 1 ∧ Tf = 3600 ∧
      ∀ F : LatFace, (fH (32, 0) F = 0 → ¬Deep2 (32, 0) T Tf F) ∧
        (fH (32, 0) F = 3600 → ¬Deep2 (32, 0) T Tf F) ∧
        (fH (32, 0) F = 1 → Deep2 (32, 0) T Tf F) ∧ (fH (32, 0) F = 3599 → Deep2 (32, 0) T Tf F) := by
  have e := norm_latPt_32
  have hc : latPt 32 0 ≠ 0 := by
    intro h
    rw [h, norm_zero] at e
    norm_num at e
  have hs3 : (128 : ℝ) / 75 < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hH : 2 * seamHt ‖latPt 32 0‖ + ‖latPt 32 0‖ ≤ 2 * seamHt 32 + 75 * √3 / 4 := by
    rw [e]
    linarith
  have h₀ : thrHt (32, 0) (-(seamHt 32 : ℂ) * I) 0 = seamHt ‖latPt 32 0‖ := by
    rw [e, thrHt_grid]
    simp
  have h₁ : thrHt (32, 0) (-(seamHt 32 : ℂ) * I) 3600 =
      2 * seamHt 32 + 75 * √3 / 4 - seamHt ‖latPt 32 0‖ := by
    rw [e, thrHt_grid]
    push_cast
    ring
  obtain ⟨T, Tf, h1, h2, -, h3⟩ :=
    placement_grid_aligned (c := (32, 0)) hc e.ge (-(seamHt 32 : ℂ) * I) hH h₀ h₁
  refine ⟨T, Tf, by omega, h2, fun F => ⟨(h3 F).1, (h3 F).2.1, fun h => (h3 F).2.2.1 (by omega),
    fun h => (h3 F).2.2.2 (by omega)⟩⟩

/-- **Negative control: the far cutoff must reach `y_f`.** If the height of `Tf` lies strictly between
the seam heights (the frozen witness put it nearly one unit below `y_f`), the faces of level `Tf` have
their centroid in `(y_s, y_f)` and are not two-sided deep. -/
theorem deep2_misses_short_cutoff {c : ℤ × ℤ} (hc : latPt c.1 c.2 ≠ 0) (z₀ : ℂ) {T Tf : ℤ}
    {ys yf : ℝ} (h1 : ys < thrHt c z₀ Tf) (h2 : thrHt c z₀ Tf < yf) (F : LatFace) (hF : fH c F = Tf) :
    (ys < centroidHt c z₀ F ∧ centroidHt c z₀ F < yf) ∧ ¬Deep2 c T Tf F := by
  rw [centroidHt_eq hc, hF]
  refine ⟨⟨h1, h2⟩, fun h => ?_⟩
  unfold Deep2 at h
  omega

/-- In the grid-aligned instance the frozen witness was `Tf = 3491` (the checker's Part G): its height
lies between the seam heights and more than `0.98` below `y_f`. -/
theorem grid_model_short_cutoff :
    seamHt 32 < thrHt (32, 0) (-(seamHt 32 : ℂ) * I) 3491 ∧
      thrHt (32, 0) (-(seamHt 32 : ℂ) * I) 3491 <
        2 * seamHt 32 + 75 * √3 / 4 - seamHt 32 - 98 / 100 := by
  have hs3 : (173 : ℝ) / 100 < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [thrHt_grid]
  push_cast
  constructor <;> nlinarith

end

end FixedSep.SeamBandTests
