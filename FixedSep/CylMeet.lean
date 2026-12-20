import FixedSep.ThinCyl

/-!
# Lemma S: a shared deep vertex makes two cylinders one

B3, Lemma T (ii): G1 spec `notes/g1-specs/2026-10-30-fixedsep-thincyl.md`; informal proof
`notes/b3-cylinder/lemma-T-ii.md` §7.
-/

set_option autoImplicit false

namespace FixedSep.Topo

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart LatDev LatBand ConeChart DiscBound Deck Sweep
  NetDiscs LongCyl Kite
open scoped Real

variable {N : Net}

/-! ## Rotations of the lattice -/

theorem cH_rotZ (k : Fin 6) (a b : ℤ × ℤ) : cH (rotZ k a) (rotZ k b) = cH a b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  fin_cases k
  · simp only [Fin.zero_eta, rotZ_zero_left]
  · simp only [Fin.mk_one, rotZ_one_mk, cH]; ring
  · show cH (rotZ 2 _) (rotZ 2 _) = _
    simp only [rotZ_two_mk, cH]; ring
  · show cH (rotZ 3 _) (rotZ 3 _) = _
    simp only [rotZ_three_mk, cH]; ring
  · show cH (rotZ 4 _) (rotZ 4 _) = _
    simp only [rotZ_four_mk, cH]; ring
  · show cH (rotZ 5 _) (rotZ 5 _) = _
    simp only [rotZ_five_mk, cH]; ring

theorem norm_latZ_rotZ (k : Fin 6) (v : ℤ × ℤ) : ‖latZ (rotZ k v)‖ = ‖latZ v‖ := by
  rw [latZ_rotZ, norm_mul, norm_pow, norm_ω, one_pow, one_mul]

theorem rotZ_neg (k : Fin 6) (v : ℤ × ℤ) : rotZ k (-v) = -rotZ k v := by
  rw [show -v = (-1 : ℤ) • v by rw [neg_one_smul], rotZ_zsmul, neg_one_smul]

theorem rotZ_sub (k : Fin 6) (v w : ℤ × ℤ) : rotZ k (v - w) = rotZ k v - rotZ k w := by
  rw [sub_eq_add_neg, rotZ_add, rotZ_neg, ← sub_eq_add_neg]

theorem rotZ_neg_rotZ (k : Fin 6) (v : ℤ × ℤ) : rotZ k (rotZ (-k) v) = v := by
  rw [rotZ_rotZ, neg_add_cancel, rotZ_zero_left]

theorem rotZ_rotZ_neg (k : Fin 6) (v : ℤ × ℤ) : rotZ (-k) (rotZ k v) = v := by
  rw [rotZ_rotZ, add_neg_cancel, rotZ_zero_left]

theorem cStep_rotZ (k : Fin 6) (c : ℤ × ℤ) : cStep (rotZ k c) = cStep c := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_ustep_cH_eq (rotZ k c)
    rw [← hi, show ustep i = rotZ k (ustep (i - k)) by rw [rotZ_ustep, sub_add_cancel], cH_rotZ]
    exact le_trans (le_abs_self _) (abs_cH_ustep_le c _)
  · obtain ⟨i, hi⟩ := exists_ustep_cH_eq c
    rw [← hi, ← cH_rotZ k, rotZ_ustep]
    exact le_trans (le_abs_self _) (abs_cH_ustep_le _ _)

theorem bandY_latZ_rotZ (k : Fin 6) (c v : ℤ × ℤ) :
    bandY (rotZ k c) (latZ (rotZ k v)) = bandY c (latZ v) := by
  rw [bandY_latZ, bandY_latZ, cH_rotZ, norm_latZ_rotZ]

/-! ## (a), (b): the star match and propagation between two cylinders -/

/-- The stars of one label of degree six in two charts differ by a rotation. -/
theorem exists_star_match (h : N.IsTriSurface) {φ ψ : ℤ × ℤ → Fin N.V} {𝓡 𝓢 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) (hψ : IsLatChart N ψ 𝓢) {u u' : ℤ × ℤ} (hu : u ∈ latInt 𝓡)
    (hu' : u' ∈ latInt 𝓢) (hd : N.deg (φ u) = 6) (e : ψ u' = φ u) :
    ∃ k : Fin 6, ∀ i : Fin 6, ψ (u' + ustep (i + k)) = φ (u + ustep i) := by
  obtain ⟨k₁, -, hk₁⟩ := exists_lv_eq h.1 hφ hu (h.2.1 _)
  obtain ⟨k₂, -, hk₂⟩ := exists_lv_eq h.1 hψ hu' (h.2.1 _)
  rw [e] at hk₂
  have hL := h.2.1 (φ u)
  refine ⟨((k₁ + 5 * k₂ : ℕ) : Fin 6), fun i => ?_⟩
  have b1 := hk₁ i.val
  have b2 := hk₂ (i + ((k₁ + 5 * k₂ : ℕ) : Fin 6)).val
  rw [Fin.cast_val_eq_self] at b1 b2
  rw [← b1, ← b2, lv_eq_lv_iff h.1 hL, hd, Fin.val_add, Fin.val_natCast]
  omega

/-- **(b) Propagation.** Where both cylinders are deep, the deck motion `g` carries the labels and stars
of the first cylinder to those of the second. -/
theorem deck_two (h : N.IsTriSurface) {σ σ' : ℤ × ℤ → Fin N.V} {c c' : ℤ × ℤ} {L₀ L₁ L₀' L₁' : ℤ}
    (hC : IsCyl N σ c L₀ L₁) (hC' : IsCyl N σ' c' L₀' L₁') {P Q : ℤ × ℤ} {k : Fin 6}
    (e0 : σ' Q = σ P) (hstar : ∀ i, σ' (Q + ustep (i + k)) = σ (P + ustep i))
    (hP : cylIn c L₀ L₁ 2 P) (hQ : cylIn c' L₀' L₁' 2 Q) {w : ℤ × ℤ} (hw : cylIn c L₀ L₁ 2 w)
    (hgw : cylIn c' L₀' L₁' 2 (Q + rotZ k (w - P))) :
    σ' (Q + rotZ k (w - P)) = σ w ∧
      ∀ i, σ' (Q + rotZ k (w - P) + ustep (i + k)) = σ (w + ustep i) := by
  apply deck_eq₂ h hC.chart hC'.chart (G := cylIn c L₀ L₁ 1) (G' := cylIn c' L₀' L₁' 1)
    (fun v hv => ⟨mem_latInt_cylFaces hv, hC.deg_in hv⟩) (fun v hv => mem_latInt_cylFaces hv)
    e0 hstar
  intro j a b hab m hm
  show cylIn c L₀ L₁ 1 (P + zz j a b m) ∧ cylIn c' L₀' L₁' 1 (Q + zz (j + k) a b m)
  have ew : P + secPt j a b = w := by rw [← hab]; abel
  have ew' : Q + secPt (j + k) a b = Q + rotZ k (w - P) := by rw [hab, rotZ_secPt]
  rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
  · have hm0 : m = 0 := by omega
    subst hm0
    rw [zz_zero, zz_zero, add_zero, add_zero]
    exact ⟨cylIn_mono (by norm_num) hP, cylIn_mono (by norm_num) hQ⟩
  · have z1 := cH_zz_mem (c := c) (u := P) (j := j) h0 hm (lo := L₀ + 2 * cStep c)
      (hi := L₁ - 2 * cStep c) hP (by rw [ew]; exact hw)
    have z2 := cH_zz_mem (c := c') (u := Q) (j := j + k) h0 hm (lo := L₀' + 2 * cStep c')
      (hi := L₁' - 2 * cStep c') hQ (by rw [ew']; exact hgw)
    exact ⟨⟨by linarith [z1.1], by linarith [z1.2]⟩, ⟨by linarith [z2.1], by linarith [z2.2]⟩⟩

/-! ## (c): the two closing vectors agree up to sign -/

/-- Over two non-parallel lines, a point at prescribed heights over both. -/
theorem exists_bandY_eq {c d : ℤ × ℤ} (hcd : cH d c ≠ 0) (Y₁ Y₂ : ℝ) :
    ∃ z : ℂ, bandY c z = Y₁ ∧ bandY d z = Y₂ := by
  have hc0 : c ≠ 0 := by rintro rfl; simp [cH] at hcd
  have hd0 : d ≠ 0 := by rintro rfl; simp [cH] at hcd
  have hc := norm_latZ_pos hc0
  have hd := norm_latZ_pos hd0
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = latZ c / ‖latZ c‖ := ⟨_, rfl⟩
  have hβ : bandY d a ≠ 0 := by
    rw [ha, div_eq_inv_mul, ← Complex.ofReal_inv, ThinCyl.bandY_ofReal_mul, bandY_latZ]
    have h3 : (0 : ℝ) < √3 := by positivity
    have hcd' : (cH d c : ℝ) ≠ 0 := by exact_mod_cast hcd
    exact mul_ne_zero (inv_ne_zero hc.ne') (div_ne_zero (mul_ne_zero h3.ne' hcd') (by positivity))
  refine ⟨a * ⟨(Y₂ - Y₁ * bandY d (a * I)) / bandY d a, Y₁⟩, by rw [ha]; exact bandY_strip hc _, ?_⟩
  have e : a * ⟨(Y₂ - Y₁ * bandY d (a * I)) / bandY d a, Y₁⟩ =
      (((Y₂ - Y₁ * bandY d (a * I)) / bandY d a : ℝ) : ℂ) * a + (Y₁ : ℂ) * (a * I) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.add_re]
      ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.add_im]
      ring
  rw [e, bandY_add, ThinCyl.bandY_ofReal_mul, ThinCyl.bandY_ofReal_mul, div_mul_cancel₀ _ hβ]
  ring

/-- **The parallelogram.** Two non-parallel strips of half-width `√3/3` about given heights share a
lattice point. -/
theorem exists_latZ_two_strips {c d : ℤ × ℤ} (hcd : cH d c ≠ 0) (Y₁ Y₂ : ℝ) :
    ∃ w : ℤ × ℤ, |bandY c (latZ w) - Y₁| ≤ √3 / 3 ∧ |bandY d (latZ w) - Y₂| ≤ √3 / 3 := by
  have hc0 : c ≠ 0 := by rintro rfl; simp [cH] at hcd
  have hd0 : d ≠ 0 := by rintro rfl; simp [cH] at hcd
  obtain ⟨z, hz1, hz2⟩ := exists_bandY_eq hcd Y₁ Y₂
  obtain ⟨w, hw⟩ := exists_latZ_near z
  refine ⟨w, ?_, ?_⟩
  · rw [← hz1, ← bandY_sub]
    exact le_trans (abs_bandY_le (norm_latZ_pos hc0) _) (by rw [norm_sub_rev]; exact hw)
  · rw [← hz2, ← bandY_sub]
    exact le_trans (abs_bandY_le (norm_latZ_pos hd0) _) (by rw [norm_sub_rev]; exact hw)

/-- A lattice point within `√3/3` of a height `δ` over the bottom, with `δ` at least `2 + √3/3` from
both ends, is two level steps inside. -/
theorem cylIn_two_of_near {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {L₀ L₁ : ℤ} {v : ℤ × ℤ} {δ : ℝ}
    (hv : |bandY c (latZ v) - (√3 * L₀ / (2 * ‖latZ c‖) + δ)| ≤ √3 / 3)
    (hδ0 : 2 + √3 / 3 ≤ δ) (hδ1 : 2 + √3 / 3 ≤ √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) - δ) :
    cylIn c L₀ L₁ 2 v := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have e0 : √3 * ((cH c v : ℝ) - L₀) / (2 * ‖latZ c‖) =
      bandY c (latZ v) - √3 * L₀ / (2 * ‖latZ c‖) := by
    rw [bandY_latZ]; ring
  have e1 : √3 * ((L₁ : ℝ) - cH c v) / (2 * ‖latZ c‖) =
      √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) + √3 * L₀ / (2 * ‖latZ c‖) - bandY c (latZ v) := by
    rw [bandY_latZ]; ring
  apply cylIn_of_ht hc (by norm_num)
  · rw [e0]; push_cast; linarith
  · rw [e1]; push_cast; linarith

/-- **(c)** The rotated closing vector of the thinner cylinder is `±` the other's. -/
theorem rotZ_eq_or_neg (h : N.IsTriSurface) {σ σ' : ℤ × ℤ → Fin N.V} {c c' : ℤ × ℤ}
    {L₀ L₁ L₀' L₁' : ℤ} (hC : IsCyl N σ c L₀ L₁) (hC' : IsCyl N σ' c' L₀' L₁')
    (hH' : c'.1 ^ 2 + c'.1 * c'.2 + c'.2 ^ 2 + 12 * cStep c' ≤ L₁' - L₀')
    (hcc : ‖latZ c‖ ≤ ‖latZ c'‖)
    (hT : 4 + 2 * (√3 / 3) ≤ √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖))
    (hT' : ‖latZ c'‖ + 4 + 2 * (√3 / 3) ≤ √3 * ((L₁' : ℝ) - L₀') / (2 * ‖latZ c'‖))
    {P Q : ℤ × ℤ} {k : Fin 6} (e0 : σ' Q = σ P)
    (hstar : ∀ i, σ' (Q + ustep (i + k)) = σ (P + ustep i))
    (hP : cylIn c L₀ L₁ 2 P) (hQ : cylIn c' L₀' L₁' 2 Q) :
    rotZ k c = c' ∨ rotZ k c = -c' := by
  have hc := norm_latZ_pos hC.ne
  have hc' := norm_latZ_pos hC'.ne
  have key : ∃ w, cylIn c L₀ L₁ 2 w ∧ cylIn c' L₀' L₁' 2 (Q + rotZ k (w - P)) ∧
      cylIn c' L₀' L₁' 2 (Q + rotZ k (w - P) + rotZ k c) := by
    by_cases ht : cH c' (rotZ k c) = 0
    · refine ⟨P, hP, by rw [sub_self, rotZ_zero_right, add_zero]; exact hQ, ?_⟩
      rw [sub_self, rotZ_zero_right, add_zero]
      unfold cylIn
      rw [cH_add, ht, add_zero]
      exact hQ
    · obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = rotZ (-k) c' := ⟨_, rfl⟩
      have ec' : c' = rotZ k c₂ := by rw [hc₂, rotZ_neg_rotZ]
      have hn₂ : ‖latZ c₂‖ = ‖latZ c'‖ := by rw [ec', norm_latZ_rotZ]
      have ht₂ : cH c₂ c ≠ 0 := by rwa [ec', cH_rotZ] at ht
      have hg : ∀ v, bandY c' (latZ (Q + rotZ k (v - P))) =
          bandY c' (latZ Q) - bandY c₂ (latZ P) + bandY c₂ (latZ v) := by
        intro v
        rw [latZ_add, bandY_add, ec', bandY_latZ_rotZ, latZ_sub, bandY_sub]; ring
      obtain ⟨τ, hτ⟩ : ∃ τ, τ = bandY c₂ (latZ c) := ⟨_, rfl⟩
      have hτc : bandY c' (latZ (rotZ k c)) = τ := by rw [hτ, ec', bandY_latZ_rotZ]
      have hτb : |τ| ≤ ‖latZ c‖ := by rw [hτ]; exact abs_bandY_le (by rw [hn₂]; exact hc') _
      have hτ1 := (abs_le.1 hτb).1
      have hτ2 := (abs_le.1 hτb).2
      obtain ⟨H', hH'd⟩ : ∃ H', H' = √3 * ((L₁' : ℝ) - L₀') / (2 * ‖latZ c'‖) := ⟨_, rfl⟩
      obtain ⟨w, hw1, hw2⟩ := exists_latZ_two_strips ht₂
        (√3 * L₀ / (2 * ‖latZ c‖) + √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) / 2)
        (√3 * L₀' / (2 * ‖latZ c'‖) + (H' - τ) / 2 - bandY c' (latZ Q) + bandY c₂ (latZ P))
      refine ⟨w, cylIn_two_of_near hc hw1 (by linarith) (by linarith), ?_, ?_⟩
      · apply cylIn_two_of_near hc' (δ := (H' - τ) / 2)
        · rw [hg]
          convert hw2 using 2; ring
        · linarith
        · linarith
      · apply cylIn_two_of_near hc' (δ := (H' + τ) / 2)
        · rw [latZ_add, bandY_add, hg, hτc]
          convert hw2 using 2; ring
        · linarith
        · linarith
  obtain ⟨w, hw, hgw, hgwc⟩ := key
  have hwc : cylIn c L₀ L₁ 2 (w + c) := by
    unfold cylIn; rw [cH_add, cH_self, add_zero]; exact hw
  have eg : Q + rotZ k (w + c - P) = Q + rotZ k (w - P) + rotZ k c := by
    rw [show w + c - P = (w - P) + c by abel, rotZ_add, add_assoc]
  have d1 := (deck_two h hC hC' e0 hstar hP hQ hw hgw).1
  have d2 := (deck_two h hC hC' e0 hstar hP hQ hwc (by rw [eg]; exact hgwc)).1
  rw [eg, hC.per] at d2
  obtain ⟨n, hn⟩ := cyl_embedded h hC' hH' hgwc hgw (d2.trans d1.symm)
  rw [add_sub_cancel_left] at hn
  have hnorm : |(n : ℝ)| * ‖latZ c'‖ = ‖latZ c‖ := by
    rw [← norm_latZ_rotZ k c, hn, latZ_zsmul, norm_mul, norm_intCast]
  have hn1 : |(n : ℝ)| ≤ 1 := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, abs_zero, zero_mul] at hnorm
    linarith
  have hn1' : |n| ≤ 1 := by
    have : ((|n| : ℤ) : ℝ) ≤ 1 := by rw [Int.cast_abs]; exact hn1
    exact_mod_cast this
  obtain ⟨a, b⟩ := abs_le.1 hn1'
  have : n = 1 ∨ n = -1 := by omega
  rcases this with rfl | rfl
  · left; rw [hn, one_smul]
  · right; rw [hn, neg_one_smul]

/-! ## (d)–(f): the levels, the ends, the overlap -/

/-- **(d)** The deck motion shifts the levels by `Δ = cH c' Q - cH c P`. -/
theorem cH_deck {c c' : ℤ × ℤ} {k : Fin 6} (hcc : rotZ k c = c') (P Q v : ℤ × ℤ) :
    cH c' (Q + rotZ k (v - P)) = cH c v + (cH c' Q - cH c P) := by
  rw [cH_add, ← hcc, cH_rotZ, cH_sub]; ring

section Core

variable {σ σ' : ℤ × ℤ → Fin N.V} {c c' : ℤ × ℤ} {L₀ L₁ L₀' L₁' : ℤ}

/-- **(e), the bottom end.** The deck motion does not carry the bottom cone point of `C` strictly
inside `C'`. -/
theorem bot_shift_le (h : N.IsTriSurface) (hC : IsCyl N σ c L₀ L₁) (hC' : IsCyl N σ' c' L₀' L₁')
    {P Q : ℤ × ℤ} {k : Fin 6} (hcc : rotZ k c = c') (e0 : σ' Q = σ P)
    (hstar : ∀ i, σ' (Q + ustep (i + k)) = σ (P + ustep i))
    (hP : cylIn c L₀ L₁ 2 P) (hQ : cylIn c' L₀' L₁' 2 Q) :
    L₀ + (cH c' Q - cH c P) ≤ L₀' := by
  by_contra hlt
  rw [not_le] at hlt
  have hM : cStep c' = cStep c := by rw [← hcc, cStep_rotZ]
  have hA := cStep_pos hC.ne
  have hP1 := hP.1
  have hP2 := hP.2
  have hQ2 : cH c' Q ≤ L₁' - 2 * cStep c := by rw [← hM]; exact hQ.2
  obtain ⟨w₀, hw₀, hw₀d⟩ := hC.bot
  obtain ⟨i, hi⟩ := exists_ustep_cH_eq c
  have hl := cH_deck hcc P Q
  have hgadd : ∀ v j, Q + rotZ k (v + ustep j - P) = Q + rotZ k (v - P) + ustep (j + k) := by
    intro v j
    rw [show v + ustep j - P = (v - P) + ustep j by abel, rotZ_add, rotZ_ustep, add_assoc]
  have hz : ∀ j : Fin 6, ustep j + ustep (j + 3) = 0 := fun j => ustep_add_ustep_add_three j
  have hP₂ : cylIn c L₀ L₁ 2 (w₀ + ustep i + ustep i) := by
    unfold cylIn; rw [cH_add, cH_add, hi, hw₀]; constructor <;> linarith
  have hgP₂ : cylIn c' L₀' L₁' 2 (Q + rotZ k (w₀ + ustep i + ustep i - P)) := by
    unfold cylIn; rw [hl, cH_add, cH_add, hi, hw₀, hM]; constructor <;> linarith
  obtain ⟨d1, d2⟩ := deck_two h hC hC' e0 hstar hP hQ hP₂ hgP₂
  rw [hgadd] at d1
  rw [hgadd] at d2
  have ev : σ' (Q + rotZ k (w₀ + ustep i - P)) = σ (w₀ + ustep i) := by
    have := d2 (i + 3)
    rw [add_assoc (Q + rotZ k (w₀ + ustep i - P)), add_right_comm i 3 k, hz, add_zero,
      add_assoc (w₀ + ustep i), hz, add_zero] at this
    exact this
  have hP₁ : cylIn c L₀ L₁ 1 (w₀ + ustep i) := by
    unfold cylIn; rw [cH_add, hi, hw₀]; constructor <;> linarith
  have hgP₁ : cylIn c' L₀' L₁' 1 (Q + rotZ k (w₀ + ustep i - P)) := by
    unfold cylIn; rw [hl, cH_add, hi, hw₀, hM]; constructor <;> linarith
  have sr := star_rot_eq₂ h hC.chart hC'.chart (mem_latInt_cylFaces hP₁) (mem_latInt_cylFaces hgP₁)
    (hC.deg_in hP₁) ev d1 (i + 3)
  rw [hgadd, add_assoc (Q + rotZ k (w₀ - P)), add_right_comm i 3 k, hz, add_zero,
    add_assoc w₀, hz, add_zero] at sr
  apply hw₀d
  rw [← sr]
  apply hC'.deg
  · rw [hl, hw₀]; exact hlt
  · rw [hl, hw₀]; linarith

/-- **(e)** The ends shift by `Δ`. -/
theorem ends_eq (h : N.IsTriSurface) (hC : IsCyl N σ c L₀ L₁) (hC' : IsCyl N σ' c' L₀' L₁')
    {P Q : ℤ × ℤ} {k : Fin 6} (hcc : rotZ k c = c') (e0 : σ' Q = σ P)
    (hstar : ∀ i, σ' (Q + ustep (i + k)) = σ (P + ustep i))
    (hP : cylIn c L₀ L₁ 2 P) (hQ : cylIn c' L₀' L₁' 2 Q) :
    L₀' = L₀ + (cH c' Q - cH c P) ∧ L₁' = L₁ + (cH c' Q - cH c P) := by
  have hcc' : rotZ (-k) c' = c := by rw [← hcc, rotZ_rotZ_neg]
  have hstar' : ∀ i, σ (P + ustep (i + -k)) = σ' (Q + ustep i) := by
    intro i
    have := hstar (i + -k)
    rw [neg_add_cancel_right] at this
    exact this.symm
  have a1 := bot_shift_le h hC hC' hcc e0 hstar hP hQ
  have a2 := bot_shift_le h hC' hC hcc' e0.symm hstar' hQ hP
  have b1 := bot_shift_le h hC.flip hC'.flip (by rw [rotZ_neg, hcc]) e0 hstar (cylIn_flip hP) (cylIn_flip hQ)
  have b2 := bot_shift_le h hC'.flip hC.flip (by rw [rotZ_neg, hcc']) e0.symm hstar' (cylIn_flip hQ)
    (cylIn_flip hP)
  rw [cH_neg_left, cH_neg_left] at b1 b2
  constructor <;> linarith

/-- **(f)** The deck motion matches the two cylinders' deep parts. -/
theorem mem_deck_iff (h : N.IsTriSurface) (hC : IsCyl N σ c L₀ L₁) (hC' : IsCyl N σ' c' L₀' L₁')
    {P Q : ℤ × ℤ} {k : Fin 6} (hcc : rotZ k c = c') (e0 : σ' Q = σ P)
    (hstar : ∀ i, σ' (Q + ustep (i + k)) = σ (P + ustep i))
    (hP : cylIn c L₀ L₁ 2 P) (hQ : cylIn c' L₀' L₁' 2 Q) (r : ℤ) (v : ℤ × ℤ) :
    cylIn c L₀ L₁ r v ↔ cylIn c' L₀' L₁' r (Q + rotZ k (v - P)) := by
  obtain ⟨e1, e2⟩ := ends_eq h hC hC' hcc e0 hstar hP hQ
  have hM : cStep c' = cStep c := by rw [← hcc, cStep_rotZ]
  unfold cylIn
  rw [cH_deck hcc P Q v, hM, e1, e2]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

theorem overlap (h : N.IsTriSurface) (hC : IsCyl N σ c L₀ L₁) (hC' : IsCyl N σ' c' L₀' L₁')
    {P Q : ℤ × ℤ} {k : Fin 6} (hcc : rotZ k c = c') (e0 : σ' Q = σ P)
    (hstar : ∀ i, σ' (Q + ustep (i + k)) = σ (P + ustep i))
    (hP : cylIn c L₀ L₁ 2 P) (hQ : cylIn c' L₀' L₁' 2 Q) {w : ℤ × ℤ} (hw : cylIn c L₀ L₁ 2 w) :
    σ' (Q + rotZ k (w - P)) = σ w :=
  (deck_two h hC hC' e0 hstar hP hQ hw
    ((mem_deck_iff h hC hC' hcc e0 hstar hP hQ 2 w).1 hw)).1

end Core

/-! ## Lemma S -/

/-- **Lemma S** (note §7). Two cylinders, the first no wider than the second, of heights at least
`4 + 2/√3` and `|c'| + 4 + 2/√3`, sharing a label two level steps inside both: after reading the second
from its other end if needed, a lattice rotation `k` and level shift `Δ` carry the first onto the second,
ends to ends, and the labels agree on the first one's deep part. -/
theorem lemmaS (h : N.IsTriSurface) {σ σ' : ℤ × ℤ → Fin N.V} {c c' : ℤ × ℤ} {L₀ L₁ L₀' L₁' : ℤ}
    (hC : IsCyl N σ c L₀ L₁) (hC' : IsCyl N σ' c' L₀' L₁')
    (hH' : c'.1 ^ 2 + c'.1 * c'.2 + c'.2 ^ 2 + 12 * cStep c' ≤ L₁' - L₀')
    (hcc : ‖latZ c‖ ≤ ‖latZ c'‖)
    (hT : 4 + 2 * (√3 / 3) ≤ √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖))
    (hT' : ‖latZ c'‖ + 4 + 2 * (√3 / 3) ≤ √3 * ((L₁' : ℝ) - L₀') / (2 * ‖latZ c'‖))
    {P Q : ℤ × ℤ} (e0 : σ' Q = σ P) (hP : cylIn c L₀ L₁ 2 P) (hQ : cylIn c' L₀' L₁' 2 Q) :
    ∃ (c'' : ℤ × ℤ) (L₀'' L₁'' : ℤ) (k : Fin 6),
      ((c'' = c' ∧ L₀'' = L₀' ∧ L₁'' = L₁') ∨ (c'' = -c' ∧ L₀'' = -L₁' ∧ L₁'' = -L₀')) ∧
      IsCyl N σ' c'' L₀'' L₁'' ∧ rotZ k c = c'' ∧
      L₀'' = L₀ + (cH c'' Q - cH c P) ∧ L₁'' = L₁ + (cH c'' Q - cH c P) ∧
      (∀ v, cH c'' (Q + rotZ k (v - P)) = cH c v + (cH c'' Q - cH c P)) ∧
      (∀ r v, cylIn c L₀ L₁ r v ↔ cylIn c'' L₀'' L₁'' r (Q + rotZ k (v - P))) ∧
      ∀ w, cylIn c L₀ L₁ 2 w → σ' (Q + rotZ k (w - P)) = σ w := by
  have hP1 : cylIn c L₀ L₁ 1 P := cylIn_mono (by norm_num) hP
  have hQ1 : cylIn c' L₀' L₁' 1 Q := cylIn_mono (by norm_num) hQ
  obtain ⟨k, hk⟩ := exists_star_match h hC.chart hC'.chart (mem_latInt_cylFaces hP1)
    (mem_latInt_cylFaces hQ1) (hC.deg_in hP1) e0
  have fin : ∀ {c'' : ℤ × ℤ} {L₀'' L₁'' : ℤ}, IsCyl N σ' c'' L₀'' L₁'' → rotZ k c = c'' →
      cylIn c'' L₀'' L₁'' 2 Q →
      IsCyl N σ' c'' L₀'' L₁'' ∧ rotZ k c = c'' ∧
      L₀'' = L₀ + (cH c'' Q - cH c P) ∧ L₁'' = L₁ + (cH c'' Q - cH c P) ∧
      (∀ v, cH c'' (Q + rotZ k (v - P)) = cH c v + (cH c'' Q - cH c P)) ∧
      (∀ r v, cylIn c L₀ L₁ r v ↔ cylIn c'' L₀'' L₁'' r (Q + rotZ k (v - P))) ∧
      ∀ w, cylIn c L₀ L₁ 2 w → σ' (Q + rotZ k (w - P)) = σ w := by
    intro c'' L₀'' L₁'' hC'' hk'' hQ''
    obtain ⟨e1, e2⟩ := ends_eq h hC hC'' hk'' e0 hk hP hQ''
    exact ⟨hC'', hk'', e1, e2, cH_deck hk'' P Q, mem_deck_iff h hC hC'' hk'' e0 hk hP hQ'',
      fun w hw => overlap h hC hC'' hk'' e0 hk hP hQ'' hw⟩
  rcases rotZ_eq_or_neg h hC hC' hH' hcc hT hT' e0 hk hP hQ with e | e
  · exact ⟨c', L₀', L₁', k, Or.inl ⟨rfl, rfl, rfl⟩, fin hC' e hQ⟩
  · exact ⟨-c', -L₁', -L₀', k, Or.inr ⟨rfl, rfl, rfl⟩, fin hC'.flip e (cylIn_flip hQ)⟩

end

end FixedSep.Topo
