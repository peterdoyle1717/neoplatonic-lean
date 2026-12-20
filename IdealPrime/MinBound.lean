import IdealPrime.LemmaA

/-!
# The global minimum bound `q > 543/1000` (second proof, structural theorem §7)

nw2920 §7, repaired. Step 1 (`step_one`) is taken over the corners of `Q` itself, so the two sides with large
sweep are actual sides of `Q`, not edges of the inverse corner hull. Then the side's own distance from `0` is small
(`side_low`, from `Q`'s perimeter `6`), and the far arc keeps the boundary at radius `≥ √3/2` over a half turn
(`half_far`). Lemma S, Corollary S′, the elevation comparison and `R < 2` are not needed. Nothing here uses `K`
(`lemma_M`, `lemma_A_bound`); the general polygon tools of `Polygon.lean` are shared.
-/

open Complex Finset FixedSep.ConvexTurn
open scoped Real

namespace IdealPrime

/-- Two points of a chord in polar form: the sine rule for the point at angle `ψ`. -/
theorem chord_cross {a a' : ℂ} {t ρ ψ : ℝ} (hz : a + (t : ℂ) * (a' - a) = (ρ : ℂ) * cis ψ) :
    cross a ((ρ : ℂ) * cis ψ) + cross ((ρ : ℂ) * cis ψ) a' = cross a a' := by
  rw [← hz]
  simp only [cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
  ring

/-- Subadditivity of `sin` on `[0, π]`. -/
theorem sin_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ π) : Real.sin (x + y) ≤ Real.sin x + Real.sin y := by
  rw [Real.sin_add]
  have sx := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith)
  have sy := Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith)
  nlinarith [Real.cos_le_one x, Real.cos_le_one y]

theorem sin_sum_le (s : Finset ℕ) (f : ℕ → ℝ) (h0 : ∀ k ∈ s, 0 ≤ f k) (hs : ∑ k ∈ s, f k ≤ π) :
    Real.sin (∑ k ∈ s, f k) ≤ ∑ k ∈ s, Real.sin (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha] at *
    have h0a := h0 a (mem_insert_self a s)
    have h0s : ∀ k ∈ s, 0 ≤ f k := fun k hk => h0 k (mem_insert_of_mem hk)
    have hss := sum_nonneg h0s
    exact (sin_add_le h0a hss hs).trans (by linarith [ih h0s (by linarith)])

/-- `Real.cos a + Real.cos b ≥ 1 + Real.cos (a + b)` for `a, b ≥ 0`, `a + b ≤ π`. -/
theorem cos_add_cos_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ π) :
    1 + Real.cos (a + b) ≤ Real.cos a + Real.cos b := by
  have e : Real.cos a + Real.cos b - 1 - Real.cos (a + b) = 4 * Real.sin (a / 2) * Real.sin (b / 2) * Real.cos ((a + b) / 2) := by
    have h1 : a = 2 * (a / 2) := by ring
    have h2 : b = 2 * (b / 2) := by ring
    have h3 : (a + b) / 2 = a / 2 + b / 2 := by ring
    rw [h3]
    conv_lhs => rw [h1, h2]
    rw [← mul_add, Real.cos_two_mul, Real.cos_two_mul, Real.cos_two_mul, Real.cos_add (a / 2) (b / 2)]
    linear_combination (2 * Real.sin (b / 2) ^ 2) * Real.sin_sq_add_cos_sq (a / 2) +
      (2 - 2 * Real.cos (a / 2) ^ 2) * Real.sin_sq_add_cos_sq (b / 2)
  have hpi := Real.pi_pos
  have s1 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ a / 2 by linarith) (by linarith)
  have s2 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ b / 2 by linarith) (by linarith)
  have c3 := Real.cos_nonneg_of_mem_Icc (show (a + b) / 2 ∈ Set.Icc (-(π / 2)) (π / 2) by
    constructor <;> linarith)
  have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) s1) s2) c3
  linarith

/-- **The two long gaps.** Gaps in `(0, π)` adding up to `2π`, with `(∑ sin (g/2))² ≤ 4.887`: two of them leave
less than `1/2`. -/
theorem gaps_two (Cs : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ k ∈ Cs, 0 < g k ∧ g k < π) (hsum : ∑ k ∈ Cs, g k = 2 * π)
    (hS : (∑ k ∈ Cs, Real.sin (g k / 2)) ^ 2 ≤ 4887 / 1000) :
    ∃ k1 ∈ Cs, ∃ k2 ∈ Cs, k1 ≠ k2 ∧ 2 * π - g k1 - g k2 < 1 / 2 := by
  classical
  have hpi := Real.pi_pos
  have hpi3 : (157 / 50 : ℝ) < π := by have := Real.pi_gt_d2; norm_num at this; exact this
  have hpi4 : π < (3927 / 1250 : ℝ) := by have := Real.pi_lt_d4; norm_num at this; exact this
  have hne : Cs.Nonempty := by
    rcases Finset.eq_empty_or_nonempty Cs with h | h
    · rw [h, sum_empty] at hsum; linarith
    · exact h
  obtain ⟨k1, hk1, hmax1⟩ := Cs.exists_max_image g hne
  have hne2 : (Cs.erase k1).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (Cs.erase k1) with h | h
    · rw [← add_sum_erase Cs g hk1, h, sum_empty] at hsum
      linarith [(hg k1 hk1).2]
    · exact h
  obtain ⟨k2, hk2, hmax2⟩ := (Cs.erase k1).exists_max_image g hne2
  have hk21 := Finset.ne_of_mem_erase hk2
  have hk2' := Finset.mem_of_mem_erase hk2
  refine ⟨k1, hk1, k2, hk2', hk21.symm, ?_⟩
  set rest := (Cs.erase k1).erase k2 with hrest
  have hsum' : g k1 + (g k2 + ∑ k ∈ rest, g k) = 2 * π := by
    rw [add_sum_erase _ g hk2, add_sum_erase _ g hk1]; exact hsum
  have hS' : ∑ k ∈ Cs, Real.sin (g k / 2) =
      Real.sin (g k1 / 2) + (Real.sin (g k2 / 2) + ∑ k ∈ rest, Real.sin (g k / 2)) := by
    rw [add_sum_erase _ (fun k => Real.sin (g k / 2)) hk2, add_sum_erase _ (fun k => Real.sin (g k / 2)) hk1]
  rw [hS'] at hS
  have hrest0 : ∀ k ∈ rest, 0 ≤ g k := fun k hk =>
    (hg k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))).1.le
  have hsr0 : ∀ k ∈ rest, 0 ≤ Real.sin (g k / 2) := fun k hk => by
    have := hg k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  obtain ⟨g10, g1π⟩ := hg k1 hk1
  obtain ⟨g20, g2π⟩ := hg k2 hk2'
  set σ := 2 * π - g k1 - g k2 with hσ
  have hσr : ∑ k ∈ rest, g k = σ := by linarith
  by_contra hσ2
  push Not at hσ2
  have s1 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ g k1 / 2 by linarith) (by linarith)
  have s2 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ g k2 / 2 by linarith) (by linarith)
  rcases le_or_gt σ (π - 1 / 2) with hσπ | hσπ
  · -- `S ≥ 1 + cos (σ/2) + sin (σ/2)`
    have hr : Real.sin (σ / 2) ≤ ∑ k ∈ rest, Real.sin (g k / 2) := by
      have := sin_sum_le rest (fun k => g k / 2) (fun k hk => by linarith [hrest0 k hk])
        (by rw [← sum_div, hσr]; linarith)
      rwa [← sum_div, hσr] at this
    have hcc := cos_add_cos_ge (a := (π - g k1) / 2) (b := (π - g k2) / 2) (by linarith) (by linarith)
      (by linarith)
    have e1 : Real.cos ((π - g k1) / 2) = Real.sin (g k1 / 2) := by
      rw [show (π - g k1) / 2 = π / 2 - g k1 / 2 by ring, Real.cos_pi_div_two_sub]
    have e2 : Real.cos ((π - g k2) / 2) = Real.sin (g k2 / 2) := by
      rw [show (π - g k2) / 2 = π / 2 - g k2 / 2 by ring, Real.cos_pi_div_two_sub]
    rw [e1, e2, show (π - g k1) / 2 + (π - g k2) / 2 = σ / 2 by rw [hσ]; ring] at hcc
    set w := Real.cos (σ / 2) + Real.sin (σ / 2) with hw
    have hw2 : w ^ 2 = 1 + Real.sin σ := by
      rw [hw, show σ = 2 * (σ / 2) by ring, Real.sin_two_mul]
      have := Real.sin_sq_add_cos_sq (σ / 2)
      ring_nf; ring_nf at this; linarith
    have hsσ : 15 / 32 < Real.sin σ := by
      have h12 : (1 : ℝ) / 2 - (1 / 2) ^ 3 / 4 < Real.sin (1 / 2) := Real.sin_gt_sub_cube (by norm_num) (by norm_num)
      have : Real.sin (1 / 2) ≤ Real.sin σ := by
        rcases le_total σ (π / 2) with h | h
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hσ2
        · rw [← Real.sin_pi_sub σ]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      norm_num at h12; linarith
    have hw0 : 0 ≤ w := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ σ / 2 by linarith) (by linarith)
      have := Real.cos_nonneg_of_mem_Icc (show σ / 2 ∈ Set.Icc (-(π / 2)) (π / 2) by constructor <;> linarith)
      linarith
    have hw1 : 1211 / 1000 < w := by nlinarith
    have hSge : 1 + w ≤ Real.sin (g k1 / 2) + (Real.sin (g k2 / 2) + ∑ k ∈ rest, Real.sin (g k / 2)) := by
      linarith
    have := pow_le_pow_left₀ (show 0 ≤ 1 + w by linarith) hSge 2
    nlinarith
  · -- all gaps but the largest are below `1.83`
    have hg2 : g k2 < 183 / 100 := by
      have := hmax1 k2 hk2'
      linarith
    have hv : (183 : ℝ) / 200 - (183 / 200) ^ 3 / 4 < Real.sin (183 / 200) :=
      Real.sin_gt_sub_cube (by norm_num) (by norm_num)
    have hchord : ∀ k ∈ Cs.erase k1, g k * (100 / 183) * Real.sin (183 / 200) ≤ Real.sin (g k / 2) := by
      intro k hk
      have hgk := hg k (Finset.mem_of_mem_erase hk)
      have hle := hmax2 k hk
      have hcv := (strictConcaveOn_sin_Icc.concaveOn).2 (show (183 / 200 : ℝ) ∈ Set.Icc 0 π from
        ⟨by norm_num, by linarith⟩) (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, hpi.le⟩)
        (show 0 ≤ g k * (100 / 183) by nlinarith [hgk.1]) (show 0 ≤ 1 - g k * (100 / 183) by linarith)
        (show g k * (100 / 183) + (1 - g k * (100 / 183)) = 1 by ring)
      simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero] at hcv
      rwa [show g k * (100 / 183) * (183 / 200) = g k / 2 by ring] at hcv
    have hsum1 : ∑ k ∈ Cs.erase k1, g k = 2 * π - g k1 := by
      rw [← add_sum_erase Cs g hk1] at hsum; linarith
    have hlow : (2 * π - g k1) * (100 / 183) * Real.sin (183 / 200) ≤
        Real.sin (g k2 / 2) + ∑ k ∈ rest, Real.sin (g k / 2) := by
      rw [add_sum_erase _ (fun k => Real.sin (g k / 2)) hk2, ← hsum1, sum_mul, sum_mul]
      exact sum_le_sum hchord
    have hj := Real.mul_le_sin (show 0 ≤ g k1 / 2 by linarith) (show g k1 / 2 ≤ π / 2 by linarith)
    -- `S ≥ g₁/π + c₀ (2π - g₁) ≥ 1 + c₀ π`
    set c0 := (100 / 183) * Real.sin (183 / 200) with hc0
    have hc0v : 3953 / 10000 < c0 := by rw [hc0]; norm_num at hv ⊢; linarith
    set u := g k1 / π with hu
    have hgu : g k1 = u * π := by rw [hu]; field_simp
    have hu1 : u ≤ 1 := by rw [hu, div_le_one hpi]; linarith
    have hj' : u ≤ Real.sin (g k1 / 2) := by
      rw [hu]; convert hj using 1; field_simp
    have hlow' : c0 * π * (2 - u) ≤ Real.sin (g k2 / 2) + ∑ k ∈ rest, Real.sin (g k / 2) := by
      convert hlow using 1; rw [hgu, hc0]; ring
    have hc0π' : (3953 / 10000 : ℝ) * (157 / 50) < c0 * π := mul_lt_mul'' hc0v hpi3 (by norm_num) (by norm_num)
    have hk : (3953 / 10000 : ℝ) * (157 / 50) = 1241242 / 1000000 := by norm_num
    have hprod := mul_le_mul_of_nonneg_right hu1 (show 0 ≤ c0 * π - 1 by linarith)
    have hSge : 1 + c0 * π ≤ Real.sin (g k1 / 2) + (Real.sin (g k2 / 2) + ∑ k ∈ rest, Real.sin (g k / 2)) := by
      linear_combination hj' + hlow' + hprod
    have h22 : 2241 / 1000 < 1 + c0 * π := by linarith
    have h23 : (5022081 / 1000000 : ℝ) < (1 + c0 * π) ^ 2 :=
      lt_of_eq_of_lt (by norm_num) (pow_lt_pow_left₀ h22 (by norm_num) two_ne_zero)
    have h24 := pow_le_pow_left₀ (le_of_lt (lt_trans (by norm_num) h22)) hSge 2
    exact absurd (lt_of_lt_of_le h23 (h24.trans hS)) (by norm_num)

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

/-- **A long side is close to `0`.** In a polygon of perimeter `6`, near the middle direction of a side sweeping
more than `π - 1/2`, the boundary is at radius `< √3/2`. The side's distance from `0` is at most `3 tan (u/4)`,
`u = π - sweep`. -/
theorem side_low (hP : perim b M = 6) {k : ℕ} (hk : IsCorner b M k) (hg : π - 1 / 2 < gap b M k) {ψ : ℝ}
    (hψ : |ψ - (ang b k + ang b (nextCorner b M k)) / 2| ≤ 1 / 8) : ‖bd b ψ‖ ^ 2 < 3 / 4 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set n := nextCorner b M k with hn
  obtain ⟨hkn, -⟩ := hb.nextCorner_spec k
  have hgm := hb.gap_mem hk
  rw [hb.gap_eq] at hg hgm
  set A := ang b k with hA
  set B := ang b n with hB
  obtain ⟨hψ1, hψ2⟩ := abs_le.1 hψ
  have hψA : A ≤ ψ := by linarith
  have hψB : ψ ≤ B := by linarith
  set r1 := ‖b k‖ with hr1d
  set r2 := ‖b n‖ with hr2d
  have hr1 : 0 < r1 := norm_pos_iff.2 (hb.ne_zero k)
  have hr2 : 0 < r2 := norm_pos_iff.2 (hb.ne_zero n)
  have hu : b k = (r1 : ℂ) * cis A := hb.polar_ang k
  have hw : b n = (r2 : ℂ) * cis B := hb.polar_ang n
  -- the rest of the boundary sweeps more than `π`
  have hlen : r1 + r2 + ‖b n - b k‖ ≤ 6 := by
    have h := hb.half_turn (hb.ang_zero_le n)
      (show ang b n + π ≤ ang b (k + M) by rw [hb.ang_add_period]; linarith)
    rw [hb.bd_ang, hb.bd_ang, hb.arc_ang, hb.arc_ang, hb.cum_add_period, hb.periodic, hP] at h
    have hsl := hb.side_arcLen k
    rw [arcLen_eq_cum b hkn.le] at hsl
    linarith
  -- the chord and the half angle
  set s := Real.sin ((B - A) / 2) with hs
  set c := Real.cos ((B - A) / 2) with hc
  have hs0 : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs1 : s ≤ 1 := Real.sin_le_one _
  have hc0 : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc4 : c < 1 / 4 := by
    have e : c = Real.sin (π / 2 - (B - A) / 2) := by rw [Real.sin_pi_div_two_sub]
    have := Real.sin_le (show 0 ≤ π / 2 - (B - A) / 2 by linarith)
    linarith
  have hch := chord_ge hr1.le hr2.le (α := A) (β := B) hs0
  rw [← hu, ← hw] at hch
  set p := Real.sqrt (r1 * r2) with hp
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hp2 : p ^ 2 = r1 * r2 := Real.sq_sqrt (by positivity)
  have hamgm : 2 * p ≤ r1 + r2 := by nlinarith [sq_nonneg (r1 - r2)]
  -- the point of the side at angle `ψ`
  obtain ⟨t, ρ, t0, t1, hρ, hz⟩ := chord_at hr1 hr2 (show A < B by linarith) (show B - A < π by linarith) hψA hψB
  rw [← hu, ← hw] at hz
  have hcr := chord_cross hz
  rw [hu, hw, cross_polar, cross_polar, cross_polar] at hcr
  -- `bd ψ` is no farther than that point
  have hψ0 : ang b 0 ≤ ψ := le_trans (hb.ang_zero_le k) hψA
  obtain ⟨-, -, hbd0, hbdp⟩ := hb.bd_spec hψ0
  have hle : ‖bd b ψ‖ ≤ ρ := by
    have hx : orient (b k) (b (k + 1)) (b k + (t : ℂ) * (b n - b k)) = 0 := by
      rw [orient_affine, hb.side_on_line le_rfl hkn.le, hb.side_on_line hkn.le le_rfl]; ring
    have hxn : ‖(ρ : ℂ) * cis ψ‖ = ρ := by
      rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have := ray_le_of_line (a := b k) (a' := b (k + 1)) (x := (ρ : ℂ) * cis ψ) (ψ := ψ) (t := ‖bd b ψ‖)
      (hb.inside k) (by rw [← hz]; exact hx) (by rw [hxn]) (by rw [hxn]; exact hρ)
      (by rw [← hbdp]; exact hb.contains_bd hψ0 k)
    rwa [hxn] at this
  -- the two sines at `ψ` are at least `119/128`
  have hsin : ∀ y : ℝ, |y - π / 2| ≤ 3 / 8 → 119 / 128 ≤ Real.sin y := by
    intro y hy
    have e : Real.sin y = Real.cos (y - π / 2) := (Real.cos_sub_pi_div_two y).symm
    rw [e]
    have := Real.one_sub_sq_div_two_le_cos (x := y - π / 2)
    have h2 : (y - π / 2) ^ 2 ≤ (3 / 8) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    linarith
  have hsx := hsin (ψ - A) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hsy := hsin (B - ψ) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hsB : Real.sin (B - A) = 2 * s * c := by
    rw [hs, hc, ← Real.sin_two_mul]; ring_nf
  have k1 := mul_le_mul_of_nonneg_left hsx (mul_nonneg hρ.le hr1.le)
  have k2 := mul_le_mul_of_nonneg_left hsy (mul_nonneg hρ.le hr2.le)
  have h1 : ρ * (119 / 128) * (r1 + r2) ≤ 2 * p ^ 2 * s * c := by
    rw [hp2]; linear_combination k1 + k2 + hcr + (r1 * r2) * hsB
  have h2 : p + p * s ≤ 3 := by linear_combination (hlen + hch + hamgm) / 2
  have h3 : ρ * (119 / 128) * (2 * p) ≤ 2 * p ^ 2 * s * c :=
    le_trans (mul_le_mul_of_nonneg_left hamgm (by positivity)) h1
  have hpp : 0 < p := Real.sqrt_pos.2 (mul_pos hr1 hr2)
  have h5 : ρ * (119 / 128) ≤ p * s * c := by
    have : (2 * p) * (ρ * (119 / 128)) ≤ (2 * p) * (p * s * c) := by linear_combination h3
    exact le_of_mul_le_mul_left this (by positivity)
  have h6 : p * s ≤ 3 / 2 := by
    have := mul_le_mul_of_nonneg_left hs1 hp0
    linear_combination (h2 + this) / 2
  have h7 : p * s * c ≤ 3 / 2 * c := mul_le_mul_of_nonneg_right h6 hc0
  have h8 : ρ < 48 / 119 := by linarith
  have h9 : ‖bd b ψ‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have h10 : ρ ^ 2 < (48 / 119) ^ 2 := pow_lt_pow_left₀ h8 hρ.le two_ne_zero
  linarith

/-- `bd` is periodic under whole turns in either direction. -/
theorem bd_add_int {ψ : ℝ} (hψ : ang b 0 ≤ ψ) (w : ℤ) (hψ' : ang b 0 ≤ ψ + w * (2 * π)) :
    bd b (ψ + w * (2 * π)) = bd b ψ := by
  rcases w with n | n
  · simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; exact hb.bd_add_nat hψ n
  · have e : ψ = (ψ + ((Int.negSucc n : ℤ) : ℝ) * (2 * π)) + ((n + 1 : ℕ) : ℝ) * (2 * π) := by
      push_cast [Int.cast_negSucc]; ring
    conv_rhs => rw [e]
    exact (hb.bd_add_nat hψ' (n + 1)).symm

/-- The far arc covers a half turn: from mark `1` on, for `π`, the boundary is at radius `≥ √3/2`. The closing
arc from mark `5` to mark `7` has length `2` and ends at radius `≥ 1`, so it sweeps at most `π`. -/
theorem half_far {idx : ℕ → ℕ} (hm : Marks b M idx) {ψ : ℝ} (h1 : ang b (idx 1) ≤ ψ)
    (h2 : ψ ≤ ang b (idx 1) + π) : 3 / 4 ≤ ‖bd b ψ‖ ^ 2 := by
  have hpi := Real.pi_pos
  have h15 : ang b (idx 1) + π ≤ ang b (idx 5) := by
    by_contra hc
    push Not at hc
    have e7 : ang b (idx 7) = ang b (idx 1) + 2 * π := by
      rw [show (7 : ℕ) = 1 + 6 from rfl, hm.periodic, hb.ang_add_period]
    have hlt := hb.ang_strictMono (hm.mono (show 1 < 5 by norm_num))
    have h := hb.half_turn_strict (hb.ang_zero_le (idx 5)) (ψ' := ang b (idx 7)) (by linarith) (by linarith)
    rw [hb.bd_ang, hb.bd_ang, hb.arc_ang, hb.arc_ang] at h
    have c6 : cum b (idx 6) = cum b (idx 5) + 1 := hb.cum_mark hm 5
    have c7 : cum b (idx 7) = cum b (idx 6) + 1 := hb.cum_mark hm 6
    have f5 := hm.far 5 (by decide)
    have f7 := hm.far 7 (by decide)
    linarith
  exact hb.far_arc hm h1 (by linarith)

/-- **Two long sides are impossible.** Two sides of `Q` (perimeter `6`, with the six marks) leaving less than
`1/2` between them: each is close to `0` around its middle direction (`side_low`), these two directions are
within `1/4` of opposite, and the half turn of `half_far` must meet one of them. -/
theorem two_sides_false (hP : perim b M = 6) {idx : ℕ → ℕ} (hm : Marks b M idx) {k1 k2 : ℕ}
    (hk1 : IsCorner b M k1) (hk2 : IsCorner b M k2) (h12 : k1 < k2) (h2M : k2 < k1 + M)
    (hσ : 2 * π - gap b M k1 - gap b M k2 < 1 / 2) : False := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hn1 : nextCorner b M k1 ≤ k2 := by
    rw [hb.nextCorner_eq]; exact hb.firstCorner_le h12 hk2
  have hn2 : nextCorner b M k2 ≤ k1 + M := by
    rw [hb.nextCorner_eq]; exact hb.firstCorner_le h2M ((hb.isCorner_add_period k1).2 hk1)
  have g1 := hb.gap_mem hk1
  have g2 := hb.gap_mem hk2
  rw [hb.gap_eq] at g1 g2 hσ
  rw [hb.gap_eq] at hσ
  set a1 := ang b k1
  set e1 := ang b (nextCorner b M k1)
  set a2 := ang b k2
  set e2 := ang b (nextCorner b M k2)
  have he1 : e1 ≤ a2 := hb.ang_mono hn1
  have he2 : e2 ≤ a1 + 2 * π := by have := hb.ang_mono hn2; rwa [hb.ang_add_period] at this
  have hG1 : π - 1 / 2 < gap b M k1 := by rw [hb.gap_eq]; linarith
  have hG2 : π - 1 / 2 < gap b M k2 := by rw [hb.gap_eq]; linarith
  have low1 := fun ψ (h : |ψ - (a1 + e1) / 2| ≤ 1 / 8) => hb.side_low hP hk1 hG1 h
  have low2 := fun ψ (h : |ψ - (a2 + e2) / 2| ≤ 1 / 8) => hb.side_low hP hk2 hG2 h
  set ψ0 := ang b (idx 1)
  set a0 := (a1 + e1) / 2 - 1 / 8 with ha0
  set D := (a2 + e2) / 2 - (a1 + e1) / 2 with hD
  have hD1 : π - 1 / 4 < D := by linarith
  have hD2 : D < π + 1 / 4 := by linarith
  have h2π : 0 < 2 * π := by linarith
  set z := ⌊(ψ0 - a0) / (2 * π)⌋
  have hz1 : (z : ℝ) * (2 * π) ≤ ψ0 - a0 := by
    have := Int.floor_le ((ψ0 - a0) / (2 * π)); rwa [le_div_iff₀ h2π] at this
  have hz2 : ψ0 - a0 < ((z : ℝ) + 1) * (2 * π) := by
    have := Int.lt_floor_add_one ((ψ0 - a0) / (2 * π)); rwa [div_lt_iff₀ h2π] at this
  set φ := ψ0 - a0 - z * (2 * π) with hφ
  have hφ0 : 0 ≤ φ := by linarith
  have hφ1 : φ < 2 * π := by linarith
  have hb0 : ang b 0 ≤ a1 := hb.ang_zero_le k1
  have hψ0 : ang b 0 ≤ ψ0 := hb.ang_zero_le _
  obtain ⟨τ, w, hlow, hτ0, hψ1, hψ2⟩ : ∃ τ : ℝ, ∃ w : ℤ, ‖bd b τ‖ ^ 2 < 3 / 4 ∧ ang b 0 ≤ τ ∧
      ψ0 ≤ τ + w * (2 * π) ∧ τ + w * (2 * π) ≤ ψ0 + π := by
    rcases le_or_gt φ (1 / 4) with c1 | c1
    · exact ⟨a0 + φ, z, low1 _ (abs_le.2 ⟨by linarith, by linarith⟩), by linarith, by linarith, by linarith⟩
    rcases lt_or_ge φ D with c2 | c2
    · exact ⟨a0 + D, z, low2 _ (abs_le.2 ⟨by linarith, by linarith⟩), by linarith, by linarith, by linarith⟩
    rcases le_or_gt φ (D + 1 / 4) with c3 | c3
    · exact ⟨a0 + φ, z, low2 _ (abs_le.2 ⟨by linarith, by linarith⟩), by linarith, by linarith, by linarith⟩
    · refine ⟨a0, z + 1, low1 _ (abs_le.2 ⟨by linarith, by linarith⟩), by linarith, ?_, ?_⟩ <;>
        push_cast <;> linarith
  have hhigh := hb.half_far hm hψ1 hψ2
  rw [hb.bd_add_int hτ0 w (by linarith)] at hhigh
  linarith

end ConvexAround

open Classical in
/-- **The polygon form of §7.** Every convex polygon around `0` containing the inverses of `Q`'s corners has
perimeter more than `6 · 543/1000`. -/
theorem per_inv_gt {b c : ℕ → ℂ} {M m : ℕ} {idx : ℕ → ℕ} (hb : ConvexAround b M) (hm : Marks b M idx)
    (hc : ConvexAround c m) (hW : ∀ k, IsCorner b M k → Contains c m (inv (b k))) :
    6 * (543 / 1000) < perim c m := by
  by_contra h
  push Not at h
  have hP := hb.perim_eq hm
  have h1 := step_one hb hc hW
  rw [hP] at h1
  have hS : sinSum b M ^ 2 ≤ 4887 / 1000 := by linarith
  have hsum : ∑ k ∈ (range M).filter (IsCorner b M), gap b M k = 2 * π := by
    rw [← hb.sum_corners_period (ang b) (2 * π) hb.ang_add_period]
    exact sum_congr rfl fun k _ => hb.gap_eq k
  obtain ⟨k1, hk1, k2, hk2, hne, hσ⟩ := gaps_two _ (gap b M)
    (fun k hk => hb.gap_mem (mem_filter.1 hk).2) hsum hS
  have c1 := (mem_filter.1 hk1).2
  have c2 := (mem_filter.1 hk2).2
  have r1 := mem_range.1 (mem_filter.1 hk1).1
  have r2 := mem_range.1 (mem_filter.1 hk2).1
  rcases lt_or_gt_of_ne hne with h12 | h21
  · exact hb.two_sides_false hP hm c1 c2 h12 (by omega) hσ
  · exact hb.two_sides_false hP hm c2 c1 h21 (by omega) (by linarith)

open FixedSep FixedSep.Nondeg FixedSep.Tests ComplexConjugate

variable {N : Net} {R : RivinWitness N} {e₁ e₂ : Fin 4 → ℝ}

/-- **The global minimum bound** (nw2920 §7). For a closest pair `x, y` (`q = -⟨x, y⟩` least among all pairs)
joined by a net edge, both of degree six, with `q < 1`: `q > 543/1000`. -/
theorem min_bound (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) {x y : Fin N.V} (hyx : y ≠ x)
    (hxy : (x, y) ∈ N.dedges) (hyx' : (y, x) ∈ N.dedges) (hLx : N.linkCycleB x = true)
    (hLy : N.linkCycleB y = true) (hdx : N.deg x = 6) (hdy : N.deg y = 6)
    (hq : -mink (R.vec x) (R.vec y) < 1)
    (hmin : ∀ u v, u ≠ v → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec v))
    (hF : CuspFrame (R.vec x) ((-mink (R.vec x) (R.vec y))⁻¹ • R.vec y) e₁ e₂) :
    543 / 1000 < -mink (R.vec x) (R.vec y) := by
  have hq0 : 0 < -mink (R.vec x) (R.vec y) := neg_mink_pos R hyx.symm
  have hqyx : -mink (R.vec y) (R.vec x) = -mink (R.vec x) (R.vec y) := by rw [mink_comm]
  obtain ⟨b, M, idx, hb, hm, hcor, -⟩ := cusp_polygon hN hP hyx hxy hLx hdx hq (fun u hu => hmin u y hu) hF
  have hF' : CuspFrame (R.vec y) ((-mink (R.vec y) (R.vec x))⁻¹ • R.vec x) e₁ (-e₂) := by
    rw [hqyx]
    have := hF.swap hq0
    rwa [smul_inv_smul₀ hq0.ne'] at this
  obtain ⟨c, m', idc, hc, hmc, -, hcont⟩ := cusp_polygon hN hP hyx.symm hyx' hLy hdy (by rw [hqyx]; exact hq)
    (fun u hu => by rw [hqyx]; exact hmin u x hu) hF'
  have hy0 : chart (R.vec x) e₁ e₂ (R.vec y) = 0 := by
    have := chart_smul_m hF (-mink (R.vec x) (R.vec y))
    rwa [smul_inv_smul₀ hq0.ne'] at this
  have hM := per_inv_gt hb hm (reflect_convex hc hq0) (fun k hk => by
    obtain ⟨v, hvx, hv⟩ := hcor k hk
    have hvy : v ≠ y := by
      rintro rfl; exact hb.ne_zero k (hv.trans hy0)
    have hsw := hF.chart_swap hq0 (R.null v) (ht_pos R hvx).ne' (hv ▸ hb.ne_zero k)
    rw [smul_inv_smul₀ hq0.ne'] at hsw
    have h := hcont v hvy
    rw [hsw, ← hv] at h
    have := contains_reflect (q := -mink (R.vec x) (R.vec y)) hc.pos hc.periodic h
    rwa [inv_conj_div hq0.ne'] at this)
  rw [perim_reflect hc hq0, hc.perim_eq hmc] at hM
  linarith

end IdealPrime
