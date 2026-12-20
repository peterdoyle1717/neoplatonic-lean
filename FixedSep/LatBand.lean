import FixedSep.LatDev

/-!
# Lattice development (C4c, part 2b): the lattice chart of an embedded cone-free flat cylinder
-/

set_option autoImplicit false

namespace FixedSep.LatBand

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart LatDev
open scoped Real

variable {N : Net}

/-! ## The band coordinates -/

/-- The coordinate along `latZ c`: `Re(w · conj (latZ c)) / |latZ c|`. -/
def bandX (c : ℤ × ℤ) (w : ℂ) : ℝ := (w.re * (latZ c).re + w.im * (latZ c).im) / ‖latZ c‖

/-- The height over the line through `0` and `latZ c`: `Im(w · conj (latZ c)) / |latZ c|`. -/
def bandY (c : ℤ × ℤ) (w : ℂ) : ℝ := (w.im * (latZ c).re - w.re * (latZ c).im) / ‖latZ c‖

/-- The shift bringing `u` into the fundamental domain `-|c|/2 ≤ bandX < |c|/2`
(`cX c u = 2 Re(latZ u · conj (latZ c))`). -/
def bandShift (c u : ℤ × ℤ) : ℤ := (2 * cX c u + cX c c) / (2 * cX c c)

theorem latZ_re (u : ℤ × ℤ) : (latZ u).re = u.1 + u.2 / 2 := latPt_re _ _

theorem latZ_im (u : ℤ × ℤ) : (latZ u).im = u.2 * (√3 / 2) := latPt_im _ _

theorem cX_sub (c u v : ℤ × ℤ) : cX c (u - v) = cX c u - cX c v := by
  simp only [cX, Prod.fst_sub, Prod.snd_sub]; ring

theorem sq_norm_latZ_re_im (c : ℤ × ℤ) : ‖latZ c‖ ^ 2 = (latZ c).re ^ 2 + (latZ c).im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem cX_self_eq (c : ℤ × ℤ) : (cX c c : ℝ) = 2 * ‖latZ c‖ ^ 2 := by
  rw [cX_self, show latZ c = latPt c.1 c.2 from rfl, norm_latPt_sq]
  push_cast; ring

theorem ne_zero_of_norm_pos {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) : c ≠ 0 := by
  rintro rfl
  rw [latZ_zero, norm_zero] at hc
  exact lt_irrefl _ hc

theorem bandX_latZ (c u : ℤ × ℤ) : bandX c (latZ u) = cX c u / (2 * ‖latZ c‖) := by
  have e : (latZ u).re * (latZ c).re + (latZ u).im * (latZ c).im = cX c u / 2 := by
    rw [latZ_re, latZ_re, latZ_im, latZ_im]
    simp only [cX]
    push_cast
    linear_combination ((u.2 : ℝ) * c.2 / 4) * sqrt3_mul_self
  rw [bandX, e, div_div]

theorem bandX_add (c : ℤ × ℤ) (w₁ w₂ : ℂ) : bandX c (w₁ + w₂) = bandX c w₁ + bandX c w₂ := by
  simp only [bandX, Complex.add_re, Complex.add_im]; ring

theorem bandY_add (c : ℤ × ℤ) (w₁ w₂ : ℂ) : bandY c (w₁ + w₂) = bandY c w₁ + bandY c w₂ := by
  simp only [bandY, Complex.add_re, Complex.add_im]; ring

theorem bandX_sub (c : ℤ × ℤ) (w₁ w₂ : ℂ) : bandX c (w₁ - w₂) = bandX c w₁ - bandX c w₂ := by
  simp only [bandX, Complex.sub_re, Complex.sub_im]; ring

theorem bandY_sub (c : ℤ × ℤ) (w₁ w₂ : ℂ) : bandY c (w₁ - w₂) = bandY c w₁ - bandY c w₂ := by
  simp only [bandY, Complex.sub_re, Complex.sub_im]; ring

theorem bandX_intMul {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (n : ℤ) :
    bandX c ((n : ℂ) * latZ c) = n * ‖latZ c‖ := by
  simp only [bandX, Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, sub_zero, add_zero]
  rw [div_eq_iff hc.ne']
  linear_combination (-(n : ℝ)) * sq_norm_latZ_re_im c

theorem bandY_intMul (c : ℤ × ℤ) (n : ℤ) : bandY c ((n : ℂ) * latZ c) = 0 := by
  simp only [bandY, Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, sub_zero, add_zero]
  ring

/-- **Lagrange's identity**: the band coordinates are orthonormal. -/
theorem sq_norm_eq_band {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (w : ℂ) :
    ‖w‖ ^ 2 = bandX c w ^ 2 + bandY c w ^ 2 := by
  rw [bandX, bandY, div_pow, div_pow, ← add_div, eq_div_iff (by positivity), sq_norm_latZ_re_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

theorem abs_bandY_le {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (w : ℂ) : |bandY c w| ≤ ‖w‖ := by
  have h := sq_norm_eq_band hc w
  have h0 := norm_nonneg w
  exact abs_le.2 ⟨by nlinarith [sq_nonneg (bandX c w)], by nlinarith [sq_nonneg (bandX c w)]⟩

theorem abs_bandX_le {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (w : ℂ) : |bandX c w| ≤ ‖w‖ := by
  have h := sq_norm_eq_band hc w
  have h0 := norm_nonneg w
  exact abs_le.2 ⟨by nlinarith [sq_nonneg (bandY c w)], by nlinarith [sq_nonneg (bandY c w)]⟩

/-- The strip coordinate: `z ↦ (latZ c / |latZ c|) z` has band coordinates `(Re z, Im z)`. -/
theorem bandX_strip {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (z : ℂ) :
    bandX c (latZ c / ‖latZ c‖ * z) = z.re := by
  have hl := sq_norm_latZ_re_im c
  simp only [bandX, Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
  field_simp
  linear_combination (-z.re) * hl

theorem bandY_strip {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (z : ℂ) :
    bandY c (latZ c / ‖latZ c‖ * z) = z.im := by
  have hl := sq_norm_latZ_re_im c
  simp only [bandY, Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
  field_simp
  linear_combination (-z.im) * hl

theorem bandShift_add_zsmul {c : ℤ × ℤ} (hc : 0 < cX c c) (u : ℤ × ℤ) (n : ℤ) :
    bandShift c (u + n • c) = bandShift c u + n := by
  unfold bandShift
  rw [cX_add, cX_zsmul]
  have e : 2 * (cX c u + n * cX c c) + cX c c = (2 * cX c u + cX c c) + n * (2 * cX c c) := by
    ring
  rw [e, Int.add_mul_ediv_right _ _ (by omega)]

theorem bandShift_bounds {c : ℤ × ℤ} (hc : 0 < cX c c) (u : ℤ × ℤ) :
    -cX c c ≤ 2 * cX c (u - bandShift c u • c) ∧ 2 * cX c (u - bandShift c u • c) < cX c c := by
  rw [cX_sub, cX_zsmul]
  have h1 := Int.ediv_mul_le (2 * cX c u + cX c c) (show 2 * cX c c ≠ 0 by omega)
  have h2 := Int.lt_ediv_add_one_mul_self (2 * cX c u + cX c c) (show 0 < 2 * cX c c by omega)
  unfold bandShift
  constructor <;> nlinarith

/-- The representative of `u` in the fundamental domain. -/
theorem abs_bandX_rep_le {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (u : ℤ × ℤ) :
    |bandX c (latZ (u - bandShift c u • c))| ≤ ‖latZ c‖ / 2 := by
  obtain ⟨h1, h2⟩ := bandShift_bounds (cX_self_pos (ne_zero_of_norm_pos hc)) u
  have h1' : (-cX c c : ℝ) ≤ 2 * cX c (u - bandShift c u • c) := by exact_mod_cast h1
  have h2' : (2 * cX c (u - bandShift c u • c) : ℝ) < cX c c := by exact_mod_cast h2
  rw [cX_self_eq] at h1' h2'
  rw [bandX_latZ, abs_le]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem bandY_latZ_sub_zsmul (c u : ℤ × ℤ) (n : ℤ) :
    bandY c (latZ (u - n • c)) = bandY c (latZ u) := by
  rw [latZ_sub, latZ_zsmul, bandY_sub, bandY_intMul, sub_zero]

/-! ## Local periodicity -/

variable {x₀ : Fin N.V} {k₀ : ℕ}

theorem devLabel_ustep_zero : devLabel N x₀ k₀ (ustep 0) = N.lv x₀ k₀ := by
  have e : ustep 0 = secPt 0 1 0 := by simp [secPt, ustep]
  rw [e, devLabel_secPt_zero le_rfl 0, devQuad_zero_right]
  rfl

/-- **The star step.** If the labels of `v + c` and `v` agree, and also those of one pair of
neighbours `v + c + ustep j` and `v + ustep j`, then they agree on the whole star. -/
theorem star_add_eq (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c v : ℤ × ℤ} (hv : ‖latZ v‖ < R) (hvc : ‖latZ (v + c)‖ < R)
    (e0 : devLabel N x₀ k₀ (v + c) = devLabel N x₀ k₀ v) {j : Fin 6}
    (ej : devLabel N x₀ k₀ (v + c + ustep j) = devLabel N x₀ k₀ (v + ustep j)) (i : Fin 6) :
    devLabel N x₀ k₀ (v + c + ustep i) = devLabel N x₀ k₀ (v + ustep i) := by
  have hφ := isLatChart_meetFaces h h6 hcone (k₀ := k₀)
  obtain ⟨k₁, -, hk₁⟩ := exists_lv_eq h.1 hφ (mem_latInt_meetFaces hv) (h.2.1 _)
  obtain ⟨k₂, -, hk₂⟩ := exists_lv_eq h.1 hφ (mem_latInt_meetFaces hvc) (h.2.1 _)
  have hd := deg_devLabel h h6 hcone (k₀ := k₀) v hv
  rw [e0] at hk₂
  have hL := h.2.1 (devLabel N x₀ k₀ v)
  have a1 := hk₁ j.val
  have a2 := hk₂ j.val
  rw [Fin.cast_val_eq_self] at a1 a2
  rw [← a1, ← a2, lv_eq_lv_iff h.1 hL, hd] at ej
  have b1 := hk₁ i.val
  have b2 := hk₂ i.val
  rw [Fin.cast_val_eq_self] at b1 b2
  rw [← b1, ← b2, lv_eq_lv_iff h.1 hL, hd]
  omega

/-- Every lattice point lies in a closed sector. -/
theorem exists_secPt (u : ℤ × ℤ) : ∃ (j : Fin 6) (a b : ℕ), u = secPt j a b := by
  obtain ⟨p, r⟩ := u
  rcases le_total 0 p with hp | hp <;> rcases le_total 0 r with hr | hr
  · exact ⟨0, p.toNat, r.toNat, by rw [(secPt_vals _ _).1]; ext <;> dsimp only <;> omega⟩
  · rcases le_total 0 (p + r) with hs | hs
    · exact ⟨5, (-r).toNat, (p + r).toNat, by
        rw [(secPt_vals _ _).2.2.2.2.2]; ext <;> dsimp only <;> omega⟩
    · exact ⟨4, (-p - r).toNat, p.toNat, by
        rw [(secPt_vals _ _).2.2.2.2.1]; ext <;> dsimp only <;> omega⟩
  · rcases le_total 0 (p + r) with hs | hs
    · exact ⟨1, (p + r).toNat, (-p).toNat, by
        rw [(secPt_vals _ _).2.1]; ext <;> dsimp only <;> omega⟩
    · exact ⟨2, r.toNat, (-p - r).toNat, by
        rw [(secPt_vals _ _).2.2.1]; ext <;> dsimp only <;> omega⟩
  · exact ⟨3, (-p).toNat, (-r).toNat, by
      rw [(secPt_vals _ _).2.2.2.1]; ext <;> dsimp only <;> omega⟩

/-- The zigzag from `0` to `secPt j a b`: after `m` steps it has made `⌊m a / (a + b)⌋` steps
along `ustep j` and the others along `ustep (j + 1)`. -/
def zz (j : Fin 6) (a b m : ℕ) : ℤ × ℤ := secPt j (m * a / (a + b)) (m - m * a / (a + b))

theorem zz_zero (j : Fin 6) (a b : ℕ) : zz j a b 0 = 0 := by
  simp [zz, secPt_zero_zero]

theorem zz_end (j : Fin 6) (a b : ℕ) : zz j a b (a + b) = secPt j a b := by
  have e : (a + b) * a / (a + b) = a := by
    rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
    · have ha : a = 0 := by omega
      simp [ha]
    · exact Nat.mul_div_cancel_left a hpos
  unfold zz
  rw [e, show a + b - a = b by omega]

theorem zz_succ (j : Fin 6) (a b m : ℕ) :
    zz j a b (m + 1) = zz j a b m + ustep j ∨ zz j a b (m + 1) = zz j a b m + ustep (j + 1) := by
  have hq : m * a / (a + b) ≤ m := Nat.div_le_of_le_mul (by nlinarith)
  have hq1 : m * a / (a + b) ≤ (m + 1) * a / (a + b) :=
    Nat.div_le_div_right (Nat.mul_le_mul_right a (Nat.le_succ m))
  have hq2 : (m + 1) * a / (a + b) ≤ m * a / (a + b) + 1 := by
    rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
    · rw [h0, Nat.div_zero, Nat.div_zero]; omega
    · rw [← Nat.add_div_right _ hpos]
      exact Nat.div_le_div_right (by nlinarith)
  unfold zz
  rcases (by omega : (m + 1) * a / (a + b) = m * a / (a + b) ∨
      (m + 1) * a / (a + b) = m * a / (a + b) + 1) with e | e
  · right
    rw [e, secPt_succ_right, show m + 1 - m * a / (a + b) = m - m * a / (a + b) + 1 by omega]
  · left
    rw [e, secPt_succ_left, show m + 1 - (m * a / (a + b) + 1) = m - m * a / (a + b) by omega]

theorem latZ_secPt_eq_add (j : Fin 6) (a b : ℕ) :
    latZ (secPt j a b) = (a : ℂ) * ω ^ (j : ℕ) + (b : ℂ) * ω ^ ((j : ℕ) + 1) := by
  unfold secPt
  rw [latZ_add, latZ_zsmul, latZ_zsmul, latZ_ustep, latZ_ustep_succ]
  push_cast
  ring

/-- The zigzag stays within distance `1` of the segment: `|(a + b) zz m - m w| < a + b`. -/
theorem norm_zz_sub (j : Fin 6) {a b : ℕ} (m : ℕ) (hab : 0 < a + b) :
    ‖((a : ℂ) + b) * latZ (zz j a b m) - (m : ℂ) * latZ (secPt j a b)‖ < a + b := by
  have hq : m * a / (a + b) ≤ m := Nat.div_le_of_le_mul (by nlinarith)
  have hdm := Nat.div_add_mod (m * a) (a + b)
  have hr := Nat.mod_lt (m * a) hab
  have hdmC : ((a : ℂ) + b) * ((m * a / (a + b) : ℕ) : ℂ) + ((m * a % (a + b) : ℕ) : ℂ) =
      (m : ℂ) * a := by
    exact_mod_cast hdm
  have e : ((a : ℂ) + b) * latZ (zz j a b m) - (m : ℂ) * latZ (secPt j a b) =
      ((m * a % (a + b) : ℕ) : ℂ) * (ω ^ ((j : ℕ) + 1) - ω ^ (j : ℕ)) := by
    unfold zz
    rw [latZ_secPt_eq_add, latZ_secPt_eq_add, Nat.cast_sub hq]
    linear_combination (ω ^ (j : ℕ) - ω ^ ((j : ℕ) + 1)) * hdmC
  have hn : ‖ω ^ ((j : ℕ) + 1) - ω ^ (j : ℕ)‖ = 1 := by
    rw [pow_succ, ← mul_sub_one, norm_mul, norm_ω_pow, norm_ω_sub_one, one_mul]
  rw [e, norm_mul, Complex.norm_natCast, hn, mul_one]
  exact_mod_cast hr

/-- The zigzag and its translate by `c` stay in the open disc of radius `R` when the ends do in
the closed disc of radius `R - 1`. -/
theorem norm_zz_add_lt (j : Fin 6) {a b m : ℕ} (hab : 0 < a + b) (hm : m ≤ a + b) {c : ℤ × ℤ}
    {R : ℝ} (hc : ‖latZ c‖ + 1 ≤ R) (hw : ‖latZ (secPt j a b + c)‖ + 1 ≤ R) :
    ‖latZ (zz j a b m + c)‖ < R := by
  have hE := norm_zz_sub j m hab
  rw [latZ_add] at hw ⊢
  have hab' : (0 : ℝ) < a + b := by exact_mod_cast hab
  have hm' : (m : ℝ) ≤ a + b := by exact_mod_cast hm
  have e : ((a : ℂ) + b) * (latZ (zz j a b m) + latZ c) =
      (((a : ℂ) + b) * latZ (zz j a b m) - (m : ℂ) * latZ (secPt j a b)) +
        ((m : ℂ) * (latZ (secPt j a b) + latZ c) + ((a : ℂ) + b - m) * latZ c) := by ring
  have hn1 : ‖(a : ℂ) + b‖ = a + b := by
    rw [← Nat.cast_add, Complex.norm_natCast, Nat.cast_add]
  have hn3 : ‖(a : ℂ) + b - m‖ = a + b - m := by
    rw [← Nat.cast_add, ← Nat.cast_sub hm, Complex.norm_natCast, Nat.cast_sub hm, Nat.cast_add]
  have h2 := norm_add_le (((a : ℂ) + b) * latZ (zz j a b m) - (m : ℂ) * latZ (secPt j a b))
    ((m : ℂ) * (latZ (secPt j a b) + latZ c) + ((a : ℂ) + b - m) * latZ c)
  have h3 := norm_add_le ((m : ℂ) * (latZ (secPt j a b) + latZ c)) (((a : ℂ) + b - m) * latZ c)
  rw [norm_mul, norm_mul, Complex.norm_natCast, hn3] at h3
  rw [← e, norm_mul, hn1] at h2
  have k1 := mul_le_mul_of_nonneg_left (show ‖latZ (secPt j a b) + latZ c‖ ≤ R - 1 by linarith)
    (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have k2 := mul_le_mul_of_nonneg_left (show ‖latZ c‖ ≤ R - 1 by linarith)
    (show (0 : ℝ) ≤ a + b - m by linarith)
  have key : ((a : ℝ) + b) * ‖latZ (zz j a b m) + latZ c‖ < (a + b) * R := by nlinarith
  exact lt_of_mul_lt_mul_left key hab'.le

/-- **Local periodicity.** If the development closes up along `c` at the centre (`φ c = x₀` and
`φ (c + ustep 0) = N.lv x₀ k₀`), then `φ (w + c) = φ w` whenever `w` and `w + c` lie in the closed
disc of radius `R - 1`. -/
theorem devLabel_add_eq (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀)
    {w : ℤ × ℤ} (hw : ‖latZ w‖ + 1 ≤ R) (hwc : ‖latZ (w + c)‖ + 1 ≤ R) :
    devLabel N x₀ k₀ (w + c) = devLabel N x₀ k₀ w := by
  obtain ⟨j, a, b, rfl⟩ := exists_secPt w
  rcases Nat.eq_zero_or_pos (a + b) with hab | hab
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    rw [secPt_zero_zero, zero_add, hclose.1, devLabel_zero]
  have hc0 : ‖latZ (0 : ℤ × ℤ)‖ + 1 ≤ R := by
    rw [latZ_zero, norm_zero]; linarith [norm_nonneg (latZ c)]
  have hw0 : ‖latZ (secPt j a b + 0)‖ + 1 ≤ R := by rwa [add_zero]
  have key : ∀ m ≤ a + b, devLabel N x₀ k₀ (zz j a b m + c) = devLabel N x₀ k₀ (zz j a b m) ∧
      ∃ i, devLabel N x₀ k₀ (zz j a b m + c + ustep i) =
        devLabel N x₀ k₀ (zz j a b m + ustep i) := by
    intro m hm
    induction m with
    | zero =>
      rw [zz_zero, zero_add, hclose.1, devLabel_zero]
      exact ⟨rfl, 0, by rw [zero_add, hclose.2, devLabel_ustep_zero]⟩
    | succ m ih =>
      obtain ⟨e0, i, ei⟩ := ih (by omega)
      have hv : ‖latZ (zz j a b m)‖ < R := by
        have := norm_zz_add_lt j hab (m := m) (by omega) hc0 hw0
        rwa [add_zero] at this
      have hvc := norm_zz_add_lt j hab (m := m) (by omega) hcR hwc
      have hstar := star_add_eq h h6 hcone hv hvc e0 ei
      have step : ∀ i₀ : Fin 6, zz j a b (m + 1) = zz j a b m + ustep i₀ →
          devLabel N x₀ k₀ (zz j a b (m + 1) + c) = devLabel N x₀ k₀ (zz j a b (m + 1)) ∧
            ∃ i, devLabel N x₀ k₀ (zz j a b (m + 1) + c + ustep i) =
              devLabel N x₀ k₀ (zz j a b (m + 1) + ustep i) := by
        intro i₀ e
        rw [e]
        refine ⟨by rw [add_right_comm]; exact hstar i₀, i₀ + 3, ?_⟩
        have e1 : zz j a b m + ustep i₀ + c + ustep (i₀ + 3) = zz j a b m + c := by
          rw [add_right_comm _ (ustep i₀) c, add_assoc, ustep_add_ustep_add_three, add_zero]
        have e2 : zz j a b m + ustep i₀ + ustep (i₀ + 3) = zz j a b m := by
          rw [add_assoc, ustep_add_ustep_add_three, add_zero]
        rw [e1, e2]
        exact e0
      rcases zz_succ j a b m with e | e
      · exact step j e
      · exact step (j + 1) e
  have := (key (a + b) le_rfl).1
  rwa [zz_end] at this

/-- The closed disc of radius `R - 1` is convex along `c`: with `w` and `w + k • c` it contains
`w + i • c` for `0 ≤ i ≤ k`. -/
theorem norm_add_nsmul_le {c w : ℤ × ℤ} {R : ℝ} {k i : ℕ} (hik : i ≤ k)
    (hw : ‖latZ w‖ + 1 ≤ R) (hwk : ‖latZ (w + (k : ℤ) • c)‖ + 1 ≤ R) :
    ‖latZ (w + (i : ℤ) • c)‖ + 1 ≤ R := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : i = 0 := by omega
    subst this
    simpa using hw
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
  have e : (k : ℂ) * latZ (w + (i : ℤ) • c) =
      ((k : ℂ) - i) * latZ w + (i : ℂ) * latZ (w + (k : ℤ) • c) := by
    rw [latZ_add, latZ_add, latZ_zsmul, latZ_zsmul]; push_cast; ring
  have hn : ‖(k : ℂ) - i‖ = k - i := by
    rw [← Nat.cast_sub hik, Complex.norm_natCast, Nat.cast_sub hik]
  have h1 := norm_add_le (((k : ℂ) - i) * latZ w) ((i : ℂ) * latZ (w + (k : ℤ) • c))
  rw [← e, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, hn] at h1
  have k1 := mul_le_mul_of_nonneg_left (show ‖latZ w‖ ≤ R - 1 by linarith)
    (show (0 : ℝ) ≤ k - i by linarith)
  have k2 := mul_le_mul_of_nonneg_left (show ‖latZ (w + (k : ℤ) • c)‖ ≤ R - 1 by linarith)
    (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
  have key : (k : ℝ) * ‖latZ (w + (i : ℤ) • c)‖ ≤ k * (R - 1) := by nlinarith
  have := le_of_mul_le_mul_left key hk'
  linarith

/-- **Periodicity along `c`**: `φ (w + n • c) = φ w` when `w` and `w + n • c` lie in the closed
disc of radius `R - 1`. -/
theorem devLabel_add_zsmul_eq (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀)
    {w : ℤ × ℤ} {n : ℤ} (hw : ‖latZ w‖ + 1 ≤ R) (hwn : ‖latZ (w + n • c)‖ + 1 ≤ R) :
    devLabel N x₀ k₀ (w + n • c) = devLabel N x₀ k₀ w := by
  have key : ∀ (w : ℤ × ℤ) (k : ℕ), ‖latZ w‖ + 1 ≤ R → ‖latZ (w + (k : ℤ) • c)‖ + 1 ≤ R →
      devLabel N x₀ k₀ (w + (k : ℤ) • c) = devLabel N x₀ k₀ w := by
    intro w k hw hwk
    have : ∀ i ≤ k, devLabel N x₀ k₀ (w + (i : ℤ) • c) = devLabel N x₀ k₀ w := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
        have e : w + ((i + 1 : ℕ) : ℤ) • c = w + (i : ℤ) • c + c := by
          push_cast; rw [add_smul, one_smul, add_assoc]
        rw [e, devLabel_add_eq h h6 hcone hcR hclose (norm_add_nsmul_le (by omega) hw hwk)
          (by rw [← e]; exact norm_add_nsmul_le hi hw hwk), ih (by omega)]
    exact this k le_rfl
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact key w k hw hwn
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat hn.le
    have e : w + n • c + (k : ℤ) • c = w := by
      rw [hk, add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
    have := key (w + n • c) k hwn (by rw [e]; exact hw)
    rw [e] at this
    exact this.symm

/-! ## The band labelling -/

/-- **The band labelling**: the developed label of the representative of `u` in the fundamental
domain `-|c|/2 ≤ bandX < |c|/2`. -/
def bandLabel (N : Net) (x₀ : Fin N.V) (k₀ : ℕ) (c u : ℤ × ℤ) : Fin N.V :=
  devLabel N x₀ k₀ (u - bandShift c u • c)

/-- The lattice faces of the band of half-height `Y` about the line through `0` and `latZ c`. -/
def bandFaces (c : ℤ × ℤ) (Y : ℝ) : Set LatFace :=
  {F | IsLatFace F ∧ ∀ i, |bandY c (latZ (corner F i))| < Y}

theorem bandLabel_add {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (u : ℤ × ℤ) :
    bandLabel N x₀ k₀ c (u + c) = bandLabel N x₀ k₀ c u := by
  unfold bandLabel
  have e := bandShift_add_zsmul (cX_self_pos (ne_zero_of_norm_pos hc)) u 1
  rw [one_smul] at e
  rw [e, add_smul, one_smul]
  congr 1
  abel

/-- A shifted point of the band lies in the closed disc of radius `R - 1`. -/
theorem norm_shift_le {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {R Y : ℝ} (hR : 1 ≤ R)
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2) {u : ℤ × ℤ} {n : ℤ}
    (hX : |bandX c (latZ (u - n • c))| ≤ ‖latZ c‖ / 2 + 1) (hY : |bandY c (latZ u)| ≤ Y) :
    ‖latZ (u - n • c)‖ + 1 ≤ R := by
  have e := sq_norm_eq_band hc (latZ (u - n • c))
  rw [bandY_latZ_sub_zsmul] at e
  have h1 := sq_le_sq' (abs_le.1 hX).1 (abs_le.1 hX).2
  have h2 := sq_le_sq' (abs_le.1 hY).1 (abs_le.1 hY).2
  have h3 : ‖latZ (u - n • c)‖ ^ 2 ≤ (R - 1) ^ 2 := by linarith
  have := le_of_sq_le_sq h3 (by linarith)
  linarith

/-- **Shift independence.** In the band, the band labelling is the development at every shifted
point of the closed disc of radius `R - 1`. -/
theorem bandLabel_eq (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2) {u : ℤ × ℤ}
    (hu : |bandY c (latZ u)| ≤ Y) {n : ℤ} (hn : ‖latZ (u - n • c)‖ + 1 ≤ R) :
    bandLabel N x₀ k₀ c u = devLabel N x₀ k₀ (u - n • c) := by
  have hR : 1 ≤ R := by linarith [norm_nonneg (latZ c)]
  have hs : ‖latZ (u - bandShift c u • c)‖ + 1 ≤ R :=
    norm_shift_le hc hR hband (by linarith [abs_bandX_rep_le hc u]) hu
  have e : u - bandShift c u • c + (bandShift c u - n) • c = u - n • c := by
    rw [sub_smul]; abel
  unfold bandLabel
  rw [← e]
  exact (devLabel_add_zsmul_eq h h6 hcone hcR hclose hs (by rw [e]; exact hn)).symm

/-- The corners of a lattice face, shifted by the shift of its first corner, stay within `1` of
the fundamental domain. -/
theorem abs_bandX_corner_le {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {F : LatFace} (hF : IsLatFace F)
    (i : Fin 3) : |bandX c (latZ (corner F i - bandShift c F.1 • c))| ≤ ‖latZ c‖ / 2 + 1 := by
  have e : latZ (corner F i - bandShift c F.1 • c) =
      latZ (F.1 - bandShift c F.1 • c) + (latZ (corner F i) - latZ (corner F 0)) := by
    rw [latZ_sub, latZ_sub, corner_zero]; ring
  rw [e, bandX_add]
  have h1 := abs_bandX_rep_le hc F.1
  have h2 := (abs_bandX_le hc _).trans (norm_latZ_corner_sub_le hF i 0)
  have h3 := abs_add_le (bandX c (latZ (F.1 - bandShift c F.1 • c)))
    (bandX c (latZ (corner F i) - latZ (corner F 0)))
  linarith

/-- **The band labelling is a lattice chart** on the faces of the band. -/
theorem isLatChart_band (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2) :
    IsLatChart N (bandLabel N x₀ k₀ c) (bandFaces c Y) := by
  intro F hF
  obtain ⟨hF1, hFY⟩ := hF
  refine ⟨hF1, ?_⟩
  have hR : 1 ≤ R := by linarith [norm_nonneg (latZ c)]
  have hcorner : ∀ i, bandLabel N x₀ k₀ c (corner F i) =
      devLabel N x₀ k₀ (corner F i - bandShift c F.1 • c) := fun i =>
    bandLabel_eq h h6 hcone hc hcR hclose hband (hFY i).le
      (norm_shift_le hc hR hband (abs_bandX_corner_le hc hF1 i) (hFY i).le)
  have hG : transFace F (-(bandShift c F.1 • c)) ∈ meetFaces R := by
    refine ⟨isLatFace_transFace hF1 _, latZ (corner (transFace F (-(bandShift c F.1 • c))) 0),
      inLatFace_corner _ 0, ?_⟩
    rw [corner_transFace, ← sub_eq_add_neg]
    have := norm_shift_le hc hR hband (abs_bandX_corner_le hc hF1 0) (hFY 0).le
    linarith
  have harc := (isLatChart_meetFaces h h6 hcone (k₀ := k₀) _ hG).2
  have e0 := hcorner 0
  have e1 := hcorner 1
  have e2 := hcorner 2
  simp only [corner_zero, corner_one, corner_two] at e0 e1 e2
  rw [e0, e1, e2, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  exact harc

theorem norm_corner_sector_sub_le (v : ℤ × ℤ) (j : Fin 6) (i : Fin 3) :
    ‖latZ (corner (sector v j).1 i) - latZ v‖ ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := corner_sector v j
  have key : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  rcases key (sector v j).2 i with rfl | rfl | rfl
  · rw [h0, sub_self, norm_zero]
    exact zero_le_one
  · rw [h1, latZ_add, add_sub_cancel_left, latZ_ustep, norm_ω_pow]
  · rw [h2, latZ_add, add_sub_cancel_left, latZ_ustep_succ, norm_ω_pow]

/-- A lattice point at height `< Y - 1` is interior to the band. -/
theorem mem_latInt_band {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {Y : ℝ} {v : ℤ × ℤ}
    (hv : |bandY c (latZ v)| + 1 < Y) : v ∈ latInt (bandFaces c Y) := by
  intro j
  refine ⟨isLatFace_sector v j, fun i => ?_⟩
  have h1 := (abs_bandY_le hc _).trans (norm_corner_sector_sub_le v j i)
  rw [bandY_sub] at h1
  have h3 := abs_sub_abs_le_abs_sub (bandY c (latZ (corner (sector v j).1 i))) (bandY c (latZ v))
  linarith

theorem abs_bandY_lt_of_mem_latVerts {c : ℤ × ℤ} {Y : ℝ} {a : ℤ × ℤ}
    (ha : a ∈ latVerts (bandFaces c Y)) : |bandY c (latZ a)| < Y := by
  obtain ⟨F, hF, i, rfl⟩ := ha
  exact hF.2 i

theorem abs_bandY_lt_of_mem_latInt {c : ℤ × ℤ} {Y : ℝ} {v : ℤ × ℤ}
    (hv : v ∈ latInt (bandFaces c Y)) : |bandY c (latZ v)| < Y := by
  have := (hv 0).2 (sector v 0).2
  rwa [(corner_sector v 0).1] at this

/-- The labels of the band have degree six. -/
theorem deg_bandLabel (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2) {v : ℤ × ℤ}
    (hv : |bandY c (latZ v)| ≤ Y) : N.deg (bandLabel N x₀ k₀ c v) = 6 := by
  have hR : 1 ≤ R := by linarith [norm_nonneg (latZ c)]
  have := norm_shift_le hc hR hband (n := bandShift c v) (by linarith [abs_bandX_rep_le hc v]) hv
  unfold bandLabel
  exact deg_devLabel h h6 hcone _ (by linarith)

/-- **The hop** on the band. -/
theorem hop_band (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2) :
    ∀ v ∈ latInt (bandFaces c Y),
      bandLabel N x₀ k₀ c (v + ustep 3) ≠ bandLabel N x₀ k₀ c (v + ustep 0) := fun _ hv =>
  hop_of_deg_six h (isLatChart_band h h6 hcone hc hcR hclose hband) hv
    (deg_bandLabel h h6 hcone hc hcR hband (abs_bandY_lt_of_mem_latInt hv).le)

/-- **The band labelling is injective modulo `c`** on the vertices of the band, when the
development identifies points of the disc only modulo `c`. -/
theorem hmod_band {R : ℝ} {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (hR : 1 ≤ R) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c) :
    ∀ a ∈ latVerts (bandFaces c Y), ∀ b ∈ latVerts (bandFaces c Y),
      bandLabel N x₀ k₀ c a = bandLabel N x₀ k₀ c b → ∃ n : ℤ, a - b = n • c := by
  intro a ha b hb he
  have hna := norm_shift_le hc hR hband (n := bandShift c a)
    (by linarith [abs_bandX_rep_le hc a]) (abs_bandY_lt_of_mem_latVerts ha).le
  have hnb := norm_shift_le hc hR hband (n := bandShift c b)
    (by linarith [abs_bandX_rep_le hc b]) (abs_bandY_lt_of_mem_latVerts hb).le
  obtain ⟨n, hn⟩ := hembc (a - bandShift c a • c) (b - bandShift c b • c) (by linarith)
    (by linarith) he
  refine ⟨n + bandShift c a - bandShift c b, ?_⟩
  rw [sub_smul, add_smul, ← hn]
  abel

/-- **The pole is off the band.** -/
theorem hpole_band {R : ℝ} {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (hR : 1 ≤ R) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2) {h₀ : Fin N.V}
    (hpole : ∀ u : ℤ × ℤ, ‖latZ u‖ < R → |bandY c (latZ u)| < Y → devLabel N x₀ k₀ u ≠ h₀) :
    ∀ a ∈ latVerts (bandFaces c Y), bandLabel N x₀ k₀ c a ≠ h₀ := by
  intro a ha
  have hY := abs_bandY_lt_of_mem_latVerts ha
  have hn := norm_shift_le hc hR hband (n := bandShift c a)
    (by linarith [abs_bandX_rep_le hc a]) hY.le
  exact hpole _ (by linarith) (by rw [bandY_latZ_sub_zsmul]; exact hY)

/-- **The strip lies in the chart domain** when it keeps `1 + √3/3` from the edges of the band. -/
theorem hstrip_band {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {Y : ℝ} {z₀ : ℂ} {H : ℝ}
    (hz₀ : -Y + 1 + √3 / 3 ≤ bandY c z₀) (hz₀H : bandY c z₀ + H + 1 + √3 / 3 ≤ Y) :
    ∀ z ∈ Cyl.strip H, z₀ + latZ c / ‖latZ c‖ * z ∈ latDom (bandFaces c Y) := by
  intro z hz
  have hz' : 0 < z.im ∧ z.im < H := hz
  have hwY : bandY c (z₀ + latZ c / ‖latZ c‖ * z) = bandY c z₀ + z.im := by
    rw [bandY_add, bandY_strip hc]
  obtain ⟨v, hv⟩ := exists_latZ_near (z₀ + latZ c / ‖latZ c‖ * z)
  have h1 := (abs_bandY_le hc _).trans hv
  rw [bandY_sub, hwY] at h1
  have hd := abs_le.1 h1
  refine Set.mem_iUnion₂.2 ⟨v, mem_latInt_band hc ?_, ?_⟩
  · have : |bandY c (latZ v)| < Y - 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  · rw [Metric.mem_ball, dist_eq_norm]
    have : √3 / 3 < √3 / 2 := by have := sqrt3_pos; linarith
    linarith

/-- The disc form of `hembc`: if the chart of the disc identifies points only modulo `c`, so does
the labelling. -/
theorem hembc_of_latChart (h : N.IsTriSurface) {R : ℝ} {c : ℤ × ℤ}
    (hemb : ∀ w₁ ∈ Metric.ball (0 : ℂ) R, ∀ w₂ ∈ Metric.ball (0 : ℂ) R,
      latChart h.1 (devLabel N x₀ k₀) w₁ = latChart h.1 (devLabel N x₀ k₀) w₂ →
        ∃ n : ℤ, w₁ - w₂ = n * latZ c) :
    ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c := by
  intro u₁ u₂ h1 h2 he
  obtain ⟨n, hn⟩ := hemb _ (mem_ball_zero_iff.2 h1) _ (mem_ball_zero_iff.2 h2)
    (by rw [latChart_latZ_vtxPt, latChart_latZ_vtxPt, he])
  refine ⟨n, latZ_injective ?_⟩
  rw [latZ_sub, latZ_zsmul, hn]

/-- The disc form of `hpole`: no point of the band part of the disc goes to the pole. -/
theorem hpole_of_latChart (h : N.IsTriSurface) {R Y : ℝ} {c : ℤ × ℤ} {h₀ : Fin N.V}
    (hpole : ∀ w ∈ Metric.ball (0 : ℂ) R, |bandY c w| < Y →
      latChart h.1 (devLabel N x₀ k₀) w ≠ N.vtxPt h.1 h₀) :
    ∀ u : ℤ × ℤ, ‖latZ u‖ < R → |bandY c (latZ u)| < Y → devLabel N x₀ k₀ u ≠ h₀ :=
  fun u hu hY he => hpole _ (mem_ball_zero_iff.2 hu) hY (by rw [latChart_latZ_vtxPt, he])

/-! ## The strip -/

/-- **The band chart** (C4c part 2b). About a degree-six vertex `x₀` whose flat ball of radius `R`
is cone-free, let the development close up along the lattice vector `c` (`hclose`) and identify
points of the disc only modulo `c` (`hembc`), with the pole off the band of half-height `Y`
(`hpole`) and `(|c|/2 + 1)² + Y² ≤ (R - 1)²`. Then the band labelling has, on the faces of the
band, the hypotheses of `strip_latChart` and `strip_latChart_cylinder` other than `2 < |c|`, for
every strip that keeps `1 + √3/3` from its edges. -/
theorem latChart_band (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c) {h₀ : Fin N.V}
    (hpole : ∀ u : ℤ × ℤ, ‖latZ u‖ < R → |bandY c (latZ u)| < Y → devLabel N x₀ k₀ u ≠ h₀)
    {z₀ : ℂ} {H : ℝ} (hz₀ : -Y + 1 + √3 / 3 ≤ bandY c z₀)
    (hz₀H : bandY c z₀ + H + 1 + √3 / 3 ≤ Y) :
    IsLatChart N (bandLabel N x₀ k₀ c) (bandFaces c Y) ∧
      (∀ v ∈ latInt (bandFaces c Y),
        bandLabel N x₀ k₀ c (v + ustep 3) ≠ bandLabel N x₀ k₀ c (v + ustep 0)) ∧
      (∀ a, bandLabel N x₀ k₀ c (a + c) = bandLabel N x₀ k₀ c a) ∧
      (∀ a ∈ latVerts (bandFaces c Y), ∀ b ∈ latVerts (bandFaces c Y),
        bandLabel N x₀ k₀ c a = bandLabel N x₀ k₀ c b → ∃ n : ℤ, a - b = n • c) ∧
      (∀ a ∈ latVerts (bandFaces c Y), bandLabel N x₀ k₀ c a ≠ h₀) ∧
      ∀ z ∈ Cyl.strip H, z₀ + latZ c / ‖latZ c‖ * z ∈ latDom (bandFaces c Y) := by
  have hR : 1 ≤ R := by linarith [norm_nonneg (latZ c)]
  exact ⟨isLatChart_band h h6 hcone hc hcR hclose hband,
    hop_band h h6 hcone hc hcR hclose hband, bandLabel_add hc, hmod_band hc hR hband hembc,
    hpole_band hc hR hband hpole, hstrip_band hc hz₀ hz₀H⟩

/-- **The uniformizer on the strip** (`strip_latChart` for the band chart). -/
theorem strip_latChart_band {hP : N.IsPrimeSixNet} {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 2 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c)
    (hpole : ∀ u : ℤ × ℤ, ‖latZ u‖ < R → |bandY c (latZ u)| < Y → devLabel N x₀ k₀ u ≠ h₀)
    {z₀ : ℂ} {H : ℝ} (hz₀ : -Y + 1 + √3 / 3 ≤ bandY c z₀)
    (hz₀H : bandY c z₀ + H + 1 + √3 / 3 ≤ Y) :
    DifferentiableOn ℂ
        (fun z => f (latChart hP.1 (bandLabel N x₀ k₀ c) (z₀ + latZ c / ‖latZ c‖ * z)))
        (Cyl.strip H) ∧
      (∀ z ∈ Cyl.strip H,
        f (latChart hP.1 (bandLabel N x₀ k₀ c) (z₀ + latZ c / ‖latZ c‖ * (z + ‖latZ c‖))) =
          f (latChart hP.1 (bandLabel N x₀ k₀ c) (z₀ + latZ c / ‖latZ c‖ * z))) ∧
      ∀ z₁ ∈ Cyl.strip H, ∀ z₂ ∈ Cyl.strip H,
        f (latChart hP.1 (bandLabel N x₀ k₀ c) (z₀ + latZ c / ‖latZ c‖ * z₁)) =
          f (latChart hP.1 (bandLabel N x₀ k₀ c) (z₀ + latZ c / ‖latZ c‖ * z₂)) →
        ∃ n : ℤ, z₁ - z₂ = n * ‖latZ c‖ := by
  obtain ⟨hφ, hop, hper, hmod, hpo, hstrip⟩ := latChart_band (isTriSurface_of_isPrimeSixNet hP)
    h6 hcone (zero_lt_two.trans hc) hcR hclose hband hembc hpole hz₀ hz₀H
  exact strip_latChart hU hφ hop hper hc hmod hpo hstrip

/-- **The long cylinder** (`strip_latChart_cylinder` for the band chart). -/
theorem strip_latChart_cylinder_band {hP : N.IsPrimeSixNet} {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 2 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c)
    (hpole : ∀ u : ℤ × ℤ, ‖latZ u‖ < R → |bandY c (latZ u)| < Y → devLabel N x₀ k₀ u ≠ h₀)
    {z₀ : ℂ} {H : ℝ} (hz₀ : -Y + 1 + √3 / 3 ≤ bandY c z₀)
    (hz₀H : bandY c z₀ + H + 1 + √3 / 3 ≤ Y) (hH : 2 * ‖latZ c‖ ≤ H) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ lam₀ : ℂ, ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ (Cyl.strip H) ∧
      (∀ z ∈ Cyl.strip H,
        deriv (fun z => f (latChart hP.1 (bandLabel N x₀ k₀ c) (z₀ + latZ c / ‖latZ c‖ * z))) z =
          cexp (lam₀ + 2 * π * I * ε * z / ‖latZ c‖ + Λ z)) ∧
      (∀ z : ℂ, ‖latZ c‖ ≤ z.im → z.im ≤ H - ‖latZ c‖ →
        ‖Λ z‖ + ‖latZ c‖ * ‖deriv Λ z‖ ≤ 269 * Cyl.cylEta ‖latZ c‖ H z.im) := by
  obtain ⟨hφ, hop, hper, hmod, hpo, hstrip⟩ := latChart_band (isTriSurface_of_isPrimeSixNet hP)
    h6 hcone (zero_lt_two.trans hc) hcR hclose hband hembc hpole hz₀ hz₀H
  exact strip_latChart_cylinder hU hφ hop hper hc hmod hpo hstrip hH

/-! ## The metric on the strip -/

theorem latDevAt_comp_add (φ : ℤ × ℤ → Fin N.V) (t : ℤ × ℤ) (p r : ℤ) (s s' : ℝ) :
    latDevAt (fun u => φ (u + t)) p r s s' = latDevAt φ (p + t.1) (r + t.2) s s' := by
  obtain ⟨t₁, t₂⟩ := t
  have e1 : p + t₁ + 1 = p + 1 + t₁ := by ring
  have e2 : r + t₂ + 1 = r + 1 + t₂ := by ring
  unfold latDevAt
  rw [e1, e2]
  simp only [Prod.mk_add_mk]

/-- **Translating the labelling translates the developing map.** -/
theorem latDev_comp_add (φ : ℤ × ℤ → Fin N.V) (t : ℤ × ℤ) (w : ℂ) :
    latDev (fun u => φ (u + t)) w = latDev φ (w + latZ t) := by
  have hA : crdA (w + latZ t) = crdA w + (t.1 : ℝ) := by rw [crdA_add, crdA_latZ]
  have hB : crdB (w + latZ t) = crdB w + (t.2 : ℝ) := by rw [crdB_add, crdB_latZ]
  unfold latDev
  rw [hA, hB, Int.floor_add_intCast, Int.floor_add_intCast, latDevAt_comp_add]
  congr 1 <;> push_cast <;> ring

theorem latChart_comp_add (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) (t : ℤ × ℤ) {w : ℂ} (hw : w + latZ t ∈ latReg 𝓡) :
    latChart hN (fun u => φ (u + t)) w = latChart hN φ (w + latZ t) := by
  have hm := latDev_mem_surface hN hφ hw
  have hm' : latDev (fun u => φ (u + t)) w ∈ N.surface := by rw [latDev_comp_add]; exact hm
  apply FlatPt.ext
  rw [latChart_pt hN _ hm', latChart_pt hN φ hm, latDev_comp_add]

theorem isLatChart_comp_add {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace} (hφ : IsLatChart N φ 𝓡)
    (t : ℤ × ℤ) : IsLatChart N (fun u => φ (u + t)) {F | transFace F t ∈ 𝓡} := by
  intro F hF
  obtain ⟨h1, h2⟩ := hφ _ hF
  refine ⟨?_, h2⟩
  have := isLatFace_transFace h1 (-t)
  rwa [show transFace (transFace F t) (-t) = F by simp [transFace]] at this

theorem sector_add_fst (v t : ℤ × ℤ) (j : Fin 6) :
    (sector (v + t) j).1 = transFace (sector v j).1 t := by
  obtain ⟨a, b⟩ := v
  obtain ⟨p, q⟩ := t
  fin_cases j <;> simp [sector, transFace, upFace, downFace, Prod.ext_iff] <;> omega

theorem mem_latInt_comp_add {𝓡 : Set LatFace} {v t : ℤ × ℤ} (hv : v + t ∈ latInt 𝓡) :
    v ∈ latInt {F | transFace F t ∈ 𝓡} := fun j => by
  show transFace (sector v j).1 t ∈ 𝓡
  rw [← sector_add_fst]
  exact hv j

/-- The corners of a closed lattice face are within `1` of each of its points. -/
theorem norm_corner_sub_le_of_inLatFace {F : LatFace} (hF : IsLatFace F) {w : ℂ}
    (hw : InLatFace F w) (i : Fin 3) : ‖latZ (corner F i) - w‖ ≤ 1 := by
  obtain ⟨l, hl, hs, rfl⟩ := hw
  rw [Fin.sum_univ_three] at hs ⊢
  have hs' : (l 0 : ℂ) + l 1 + l 2 = 1 := by exact_mod_cast hs
  have e : latZ (corner F i) - ((l 0 : ℂ) * latZ (corner F 0) + (l 1 : ℂ) * latZ (corner F 1) +
      (l 2 : ℂ) * latZ (corner F 2)) = (l 0 : ℂ) * (latZ (corner F i) - latZ (corner F 0)) +
      (l 1 : ℂ) * (latZ (corner F i) - latZ (corner F 1)) +
      (l 2 : ℂ) * (latZ (corner F i) - latZ (corner F 2)) := by
    linear_combination (-(latZ (corner F i))) * hs'
  rw [e]
  have n0 := norm_latZ_corner_sub_le hF i 0
  have n1 := norm_latZ_corner_sub_le hF i 1
  have n2 := norm_latZ_corner_sub_le hF i 2
  have t1 := norm_add_le ((l 0 : ℂ) * (latZ (corner F i) - latZ (corner F 0)) +
    (l 1 : ℂ) * (latZ (corner F i) - latZ (corner F 1)))
    ((l 2 : ℂ) * (latZ (corner F i) - latZ (corner F 2)))
  have t2 := norm_add_le ((l 0 : ℂ) * (latZ (corner F i) - latZ (corner F 0)))
    ((l 1 : ℂ) * (latZ (corner F i) - latZ (corner F 1)))
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hl 0), Real.norm_of_nonneg (hl 1),
    Real.norm_of_nonneg (hl 2)] at t1 t2
  nlinarith [mul_le_mul_of_nonneg_left n0 (hl 0), mul_le_mul_of_nonneg_left n1 (hl 1),
    mul_le_mul_of_nonneg_left n2 (hl 2)]

/-- A point at height `< Y - 1` lies in the closed region of the band. -/
theorem mem_latReg_band {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {Y : ℝ} {w : ℂ}
    (hw : |bandY c w| + 1 < Y) : w ∈ latReg (bandFaces c Y) := by
  obtain ⟨ε, hε, F, hF, hFr⟩ := exists_face_ray w 1
  have hwF : InLatFace F w := by
    have := hFr 0 le_rfl hε.le
    rwa [Complex.ofReal_zero, zero_mul, add_zero] at this
  refine ⟨F, ⟨hF, fun i => ?_⟩, hwF⟩
  have h1 := (abs_bandY_le hc _).trans (norm_corner_sub_le_of_inLatFace hF hwF i)
  rw [bandY_sub] at h1
  have h3 := abs_sub_abs_le_abs_sub (bandY c (latZ (corner F i))) (bandY c w)
  linarith

theorem abs_bandY_le_add {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (w w' : ℂ) :
    |bandY c w'| ≤ |bandY c w| + ‖w' - w‖ := by
  have h1 := abs_bandY_le hc (w' - w)
  rw [bandY_sub] at h1
  have h2 := abs_sub_abs_le_abs_sub (bandY c w') (bandY c w)
  linarith

/-- **Path lifting in the band.** For a lattice chart of the band with the hop, a path from `E w₀`
of length `L` with `|bandY w₀| + L + √3 < Y - 1` ends at `E w` with `|w - w₀| ≤ L`. -/
theorem exists_lift_band (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ}
    (hc : 0 < ‖latZ c‖) {Y : ℝ} (hφ : IsLatChart N φ (bandFaces c Y))
    (hop : ∀ v ∈ latInt (bandFaces c Y), φ (v + ustep 3) ≠ φ (v + ustep 0))
    {w₀ : ℂ} {q : N.FlatPt} (γ : Path (latChart h.1 φ w₀) q) (hfin : pathLength γ ≠ ⊤)
    (hlen : |bandY c w₀| + (pathLength γ).toReal + √3 < Y - 1) :
    ∃ w, latChart h.1 φ w = q ∧ ‖w - w₀‖ ≤ (pathLength γ).toReal := by
  have h3 : 0 < √3 := by positivity
  have hL0 : 0 ≤ (pathLength γ).toReal := ENNReal.toReal_nonneg
  obtain ⟨t, ht⟩ := exists_latZ_near w₀
  have hYt : |bandY c (latZ t)| ≤ |bandY c w₀| + √3 / 3 := by
    have := abs_bandY_le_add hc w₀ (latZ t)
    rw [norm_sub_rev] at this
    linarith
  have hst : latChart h.1 (fun u => φ (u + t)) (w₀ - latZ t) = latChart h.1 φ w₀ := by
    rw [latChart_comp_add h.1 hφ t (by rw [sub_add_cancel]; exact mem_latReg_band hc (by linarith)),
      sub_add_cancel]
  have hgood : ∀ v : ℤ × ℤ, ‖latZ v‖ < Y - 1 - |bandY c (latZ t)| →
      v ∈ latInt {F | transFace F t ∈ bandFaces c Y} ∧
        (fun u => φ (u + t)) (v + ustep 3) ≠ (fun u => φ (u + t)) (v + ustep 0) := by
    intro v hv
    have hvt : |bandY c (latZ (v + t))| + 1 < Y := by
      rw [latZ_add, bandY_add]
      have := abs_add_le (bandY c (latZ v)) (bandY c (latZ t))
      have := abs_bandY_le hc (latZ v)
      linarith
    have hint := mem_latInt_band hc hvt
    refine ⟨mem_latInt_comp_add hint, ?_⟩
    show φ (v + ustep 3 + t) ≠ φ (v + ustep 0 + t)
    rw [add_right_comm v (ustep 3) t, add_right_comm v (ustep 0) t]
    exact hop _ hint
  have hcl : pathLength (γ.cast hst rfl) = pathLength γ := rfl
  obtain ⟨w', hw', hwd⟩ := exists_lift_path h (isLatChart_comp_add hφ t) hgood (γ.cast hst rfl)
    (by rw [hcl]; exact hfin) (by rw [hcl]; linarith)
  rw [hcl] at hwd
  have e : w' + latZ t - w₀ = w' - (w₀ - latZ t) := by ring
  refine ⟨w' + latZ t, ?_, by rw [e]; exact hwd⟩
  have hw'R : w' + latZ t ∈ latReg (bandFaces c Y) := by
    apply mem_latReg_band hc
    have := abs_bandY_le_add hc w₀ (w' + latZ t)
    rw [e] at this
    linarith
  rw [← latChart_comp_add h.1 hφ t hw'R]
  exact hw'

/-- **The flat tube is the image of the strip**: for a lattice chart of the band with the hop,
every point at flat distance `< r` from `E w₀` is `E w` with `|w - w₀| < r`, when
`|bandY w₀| + r + √3 ≤ Y - 1`. -/
theorem exists_latChart_band_eq_of_edist_lt (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V}
    {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {Y : ℝ} (hφ : IsLatChart N φ (bandFaces c Y))
    (hop : ∀ v ∈ latInt (bandFaces c Y), φ (v + ustep 3) ≠ φ (v + ustep 0))
    {w₀ : ℂ} {r : ℝ} (hr : |bandY c w₀| + r + √3 ≤ Y - 1) {p : N.FlatPt}
    (hp : edist (latChart h.1 φ w₀) p < ENNReal.ofReal r) :
    ∃ w : ℂ, ‖w - w₀‖ < r ∧ latChart h.1 φ w = p := by
  obtain ⟨γ, hγ⟩ := exists_shortest_path (ne_top_of_lt hp)
  have hL : (pathLength γ).toReal < r := by
    rw [hγ]
    exact ENNReal.toReal_lt_of_lt_ofReal hp
  obtain ⟨w, hw, hwd⟩ := exists_lift_band h hc hφ hop γ (by rw [hγ]; exact ne_top_of_lt hp)
    (by linarith)
  exact ⟨w, by linarith, hw⟩

/-- Nearest translates: if `|bandX x| ≤ |c|/2`, no translate of `x` by a multiple of `latZ c` is
shorter. -/
theorem norm_le_norm_sub_intMul {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {x : ℂ}
    (hx : |bandX c x| ≤ ‖latZ c‖ / 2) (n : ℤ) : ‖x‖ ≤ ‖x - n * latZ c‖ := by
  have e1 := sq_norm_eq_band hc x
  have e2 := sq_norm_eq_band hc (x - n * latZ c)
  rw [bandX_sub, bandY_sub, bandX_intMul hc, bandY_intMul, sub_zero] at e2
  have hx' := abs_le.1 hx
  have key : bandX c x ^ 2 ≤ (bandX c x - n * ‖latZ c‖) ^ 2 := by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ -n * ‖latZ c‖ by nlinarith)
        (show (0 : ℝ) ≤ 2 * bandX c x - n * ‖latZ c‖ by nlinarith)]
    · simp
    · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ n * ‖latZ c‖ by nlinarith)
        (show (0 : ℝ) ≤ n * ‖latZ c‖ - 2 * bandX c x by nlinarith)]
  have : ‖x‖ ^ 2 ≤ ‖x - n * latZ c‖ ^ 2 := by linarith
  exact le_of_sq_le_sq this (norm_nonneg _)

/-- **The strip chart is a local isometry**: for a periodic lattice chart of the band with the hop,
injective modulo `c` on the vertices, `d(E w₁, E w₂) = |w₁ - w₂|` when `w₂` is a nearest translate
(`|bandX (w₁ - w₂)| ≤ |c|/2`) and `|bandY w₁| + |w₁ - w₂| + √3 < Y - 1`. -/
theorem edist_latChart_band_eq (h : N.IsTriSurface) {φ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ}
    (hc : 2 < ‖latZ c‖) {Y : ℝ} (hφ : IsLatChart N φ (bandFaces c Y))
    (hop : ∀ v ∈ latInt (bandFaces c Y), φ (v + ustep 3) ≠ φ (v + ustep 0))
    (hper : ∀ a, φ (a + c) = φ a)
    (hmod : ∀ a ∈ latVerts (bandFaces c Y), ∀ b ∈ latVerts (bandFaces c Y), φ a = φ b →
      ∃ n : ℤ, a - b = n • c)
    {w₁ w₂ : ℂ} (hX : |bandX c (w₁ - w₂)| ≤ ‖latZ c‖ / 2)
    (hw : |bandY c w₁| + ‖w₁ - w₂‖ + √3 < Y - 1) :
    edist (latChart h.1 φ w₁) (latChart h.1 φ w₂) = edist w₁ w₂ := by
  have hc0 : 0 < ‖latZ c‖ := by linarith
  have h3 : 0 < √3 := by positivity
  have hD : edist (latChart h.1 φ w₁) (latChart h.1 φ w₂) ≤ edist w₁ w₂ := by
    apply edist_latChart_le h.1 hφ
    intro F hF τ₁ τ₂ h0 h12 h2 hF1 _
    refine ⟨hF, fun i => ?_⟩
    have hs : ‖segPt w₁ w₂ τ₁ - w₁‖ ≤ ‖w₁ - w₂‖ := by
      rw [segPt, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0,
        norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have hb := abs_bandY_le_add hc0 w₁ (segPt w₁ w₂ τ₁)
    have hci := abs_bandY_le_add hc0 (segPt w₁ w₂ τ₁) (latZ (corner F i))
    have := norm_corner_sub_le_of_inLatFace hF hF1 i
    linarith
  refine le_antisymm hD ?_
  have hfin : edist (latChart h.1 φ w₁) (latChart h.1 φ w₂) ≠ ⊤ :=
    ne_top_of_le_ne_top (edist_ne_top w₁ w₂) hD
  obtain ⟨γ, hγ⟩ := exists_shortest_path hfin
  have hL : (pathLength γ).toReal ≤ ‖w₁ - w₂‖ := by
    rw [hγ]
    refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) ?_
    rwa [edist_dist, dist_eq_norm] at hD
  obtain ⟨w, hw', hwd⟩ := exists_lift_band h hc0 hφ hop γ (by rw [hγ]; exact hfin) (by linarith)
  have hwR : w ∈ latReg (bandFaces c Y) := by
    apply mem_latReg_band hc0
    have := abs_bandY_le_add hc0 w₁ w
    linarith
  have hw₂R : w₂ ∈ latReg (bandFaces c Y) := by
    apply mem_latReg_band hc0
    have := abs_bandY_le_add hc0 w₁ w₂
    rw [norm_sub_rev] at this
    linarith
  obtain ⟨n, hn⟩ := exists_zsmul_of_latChart_eq h.1 hφ hper hc hmod hwR hw₂R hw'
  have e : w₁ - w₂ - (n : ℂ) * latZ c = -(w - w₁) := by rw [← hn]; ring
  have key := norm_le_norm_sub_intMul hc0 hX n
  rw [e, norm_neg] at key
  rw [edist_dist w₁ w₂, dist_eq_norm, ← hγ]
  exact (ENNReal.ofReal_le_iff_le_toReal (by rw [hγ]; exact hfin)).2 (key.trans hwd)

/-! ## The band chart -/

/-- The pole hypothesis from the flat distance of the pole, as in `disc_latChart_of_disc`. -/
theorem hpole_of_edist (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {h₀ : Fin N.V}
    (hR : ENNReal.ofReal R ≤ edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 h₀)) (c : ℤ × ℤ) (Y : ℝ) :
    ∀ u : ℤ × ℤ, ‖latZ u‖ < R → |bandY c (latZ u)| < Y → devLabel N x₀ k₀ u ≠ h₀ := by
  intro u hu _ he
  have h1 := edist_vtxPt_latChart_le h h6 hcone (k₀ := k₀) hu
  rw [latChart_latZ_vtxPt, he] at h1
  have h2 : ENNReal.ofReal ‖latZ u‖ < ENNReal.ofReal R :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (norm_nonneg _) hu)).2 hu
  exact absurd (h1.trans_lt h2) (not_lt.2 hR)

/-- **The band chart is periodic**: `E (w + c) = E w`. -/
theorem latChart_bandLabel_add_latZ (hN : N.ClosedOriented) {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖)
    (w : ℂ) :
    latChart hN (bandLabel N x₀ k₀ c) (w + latZ c) = latChart hN (bandLabel N x₀ k₀ c) w :=
  latChart_add_latZ hN (bandLabel_add hc) w

/-- **The band chart is injective modulo `c`** on the closed region of the band. -/
theorem exists_zsmul_of_latChart_bandLabel_eq (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 2 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ latReg (bandFaces c Y)) (hw₂ : w₂ ∈ latReg (bandFaces c Y))
    (he : latChart h.1 (bandLabel N x₀ k₀ c) w₁ = latChart h.1 (bandLabel N x₀ k₀ c) w₂) :
    ∃ n : ℤ, w₁ - w₂ = n * latZ c := by
  have hc0 : 0 < ‖latZ c‖ := by linarith
  have hR : 1 ≤ R := by linarith [norm_nonneg (latZ c)]
  exact exists_zsmul_of_latChart_eq h.1 (isLatChart_band h h6 hcone hc0 hcR hclose hband)
    (bandLabel_add hc0) hc (hmod_band hc0 hR hband hembc) hw₁ hw₂ he

/-- **The flat tube about the band chart**: every point at flat distance `< r` from `E w₀` is
`E w` with `|w - w₀| < r`, when `|bandY w₀| + r + √3 ≤ Y - 1`. -/
theorem exists_latChart_bandLabel_eq_of_edist_lt (h : N.IsTriSurface) (h6 : N.deg x₀ = 6)
    {R : ℝ} (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2) {w₀ : ℂ} {r : ℝ}
    (hr : |bandY c w₀| + r + √3 ≤ Y - 1) {p : N.FlatPt}
    (hp : edist (latChart h.1 (bandLabel N x₀ k₀ c) w₀) p < ENNReal.ofReal r) :
    ∃ w : ℂ, ‖w - w₀‖ < r ∧ latChart h.1 (bandLabel N x₀ k₀ c) w = p :=
  exists_latChart_band_eq_of_edist_lt h hc (isLatChart_band h h6 hcone hc hcR hclose hband)
    (hop_band h h6 hcone hc hcR hclose hband) hr hp

/-- **The band chart is a local isometry**: `d(E w₁, E w₂) = |w₁ - w₂|` when `w₂` is a nearest
translate of `w₁` (`|bandX (w₁ - w₂)| ≤ |c|/2`) and `|bandY w₁| + |w₁ - w₂| + √3 < Y - 1`. -/
theorem edist_latChart_bandLabel (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 2 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c)
    {w₁ w₂ : ℂ} (hX : |bandX c (w₁ - w₂)| ≤ ‖latZ c‖ / 2)
    (hw : |bandY c w₁| + ‖w₁ - w₂‖ + √3 < Y - 1) :
    edist (latChart h.1 (bandLabel N x₀ k₀ c) w₁) (latChart h.1 (bandLabel N x₀ k₀ c) w₂) =
      edist w₁ w₂ := by
  have hc0 : 0 < ‖latZ c‖ := by linarith
  have hR : 1 ≤ R := by linarith [norm_nonneg (latZ c)]
  exact edist_latChart_band_eq h hc (isLatChart_band h h6 hcone hc0 hcR hclose hband)
    (hop_band h h6 hcone hc0 hcR hclose hband) (bandLabel_add hc0)
    (hmod_band hc0 hR hband hembc) hX hw

/-! ## The frame of a return (G1 fix 2) -/

/-- **A return along a long vector carries its frame** (G1 fix 2). If the development returns to
`x₀` along `c` with `2 < |c|` and identifies lattice points of the disc only modulo `c` (hembc),
then the star of `c` is the star of `0` unrotated: `φ (c + ustep 0) = N.lv x₀ k₀`. The star of
`c` is that of `0` turned by some `k`, so `φ (c + ustep j) = φ (ustep i)` with `i ≡ j + k`; for a
`j` with `c + ustep j` in the disc, (hembc) makes `ustep j - ustep i` a multiple of `c`, which is
`0` since its norm is at most `2 < |c|`. -/
theorem devLabel_frame_of_hembc (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hc : 2 < ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hx : devLabel N x₀ k₀ c = x₀)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c) :
    devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀ := by
  -- `c + ustep 0` or `c + ustep 3` lies in the open disc of radius `R` (parallelogram law)
  obtain ⟨j, hj⟩ : ∃ j : Fin 6, ‖latZ (c + ustep j)‖ < R := by
    by_contra hno
    push Not at hno
    have u0 : latZ (ustep 0) = 1 := by
      rw [show ustep 0 = (1, 0) by decide]; simp [latZ, latPt]
    have u3 : latZ (ustep 3) = -1 := by
      rw [show ustep 3 = (-1, 0) by decide]; simp [latZ, latPt]
    have h0 := hno 0
    have h3 := hno 3
    rw [latZ_add, u0] at h0
    rw [latZ_add, u3, ← sub_eq_add_neg] at h3
    have hpar : ‖latZ c + 1‖ ^ 2 + ‖latZ c - 1‖ ^ 2 = 2 * ‖latZ c‖ ^ 2 + 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      ring
    have hA := pow_le_pow_left₀ (by positivity) (hcR.trans h0) 2
    have hB := pow_le_pow_left₀ (by positivity) (hcR.trans h3) 2
    nlinarith
  -- the label of `c + ustep j` is a neighbour of `x₀`, so it is the label of some `ustep i`
  have hφ := isLatChart_meetFaces h h6 hcone (k₀ := k₀)
  have h0R : ‖latZ (0 : ℤ × ℤ)‖ < R := by
    rw [latZ_zero, norm_zero]; linarith [norm_nonneg (latZ c)]
  have hcR' : ‖latZ c‖ < R := by linarith
  obtain ⟨k₁, -, hk₁⟩ := exists_lv_eq h.1 hφ (mem_latInt_meetFaces h0R) (h.2.1 _)
  obtain ⟨k₂, -, hk₂⟩ := exists_lv_eq h.1 hφ (mem_latInt_meetFaces hcR') (h.2.1 _)
  rw [devLabel_zero] at hk₁
  rw [hx] at hk₂
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i = (k₂ + j.val + 5 * k₁) % 6 := ⟨_, rfl⟩
  have ei : devLabel N x₀ k₀ (c + ustep j) = devLabel N x₀ k₀ (ustep (i : Fin 6)) := by
    have a2 := hk₂ j.val
    rw [Fin.cast_val_eq_self] at a2
    have a1 := hk₁ i
    rw [zero_add] at a1
    rw [← a2, ← a1, lv_eq_lv_iff h.1 (h.2.1 x₀), h6]
    omega
  -- by (hembc), `ustep j - ustep i` is a multiple of `c`; its norm is at most `2 < |c|`
  have hiR : ‖latZ (ustep (i : Fin 6))‖ < R := by
    rw [latZ_ustep, norm_ω_pow]; linarith
  obtain ⟨n, hn⟩ := hembc _ _ hj hiR ei
  have hn1 : n = 1 := by
    by_contra hne
    have e : latZ (ustep j) - latZ (ustep (i : Fin 6)) = ((n - 1 : ℤ) : ℂ) * latZ c := by
      have := congrArg latZ hn
      rw [latZ_sub, latZ_add, latZ_zsmul] at this
      push_cast
      linear_combination this
    have hle : ‖latZ (ustep j) - latZ (ustep (i : Fin 6))‖ ≤ 2 := by
      calc _ ≤ ‖latZ (ustep j)‖ + ‖latZ (ustep (i : Fin 6))‖ := norm_sub_le _ _
        _ = 2 := by rw [latZ_ustep, latZ_ustep, norm_ω_pow, norm_ω_pow]; norm_num
    have h1 : (1 : ℝ) ≤ ‖((n - 1 : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    rw [e, norm_mul] at hle
    nlinarith [norm_nonneg (latZ c)]
  subst hn1
  rw [one_smul] at hn
  have eu : ustep j = ustep (i : Fin 6) := add_left_cancel (sub_eq_iff_eq_add.mp hn)
  -- so the stars of `c` and `0` agree at `ustep j`, hence everywhere (the star step)
  have e0 : devLabel N x₀ k₀ (0 + c) = devLabel N x₀ k₀ 0 := by
    rw [zero_add, hx, devLabel_zero]
  have ej : devLabel N x₀ k₀ (0 + c + ustep j) = devLabel N x₀ k₀ (0 + ustep j) := by
    rw [zero_add, zero_add, ei, ← eu]
  have hst := star_add_eq h h6 hcone h0R (by rw [zero_add]; exact hcR') e0 ej 0
  rwa [zero_add, zero_add, devLabel_ustep_zero] at hst

end

end FixedSep.LatBand
