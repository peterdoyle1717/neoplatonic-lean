import IdealPrime.Window

/-!
# The head cap in the corner polygon

Package R wiring (G1 `notes/g1-specs/2026-11-06-turning.md`, cap indices of its verdict). In the corner polygon `c` of
`cusp_from` (`SampleData c κ n M`), read from corner `0` in the frame `z ↦ conj u · z`, `u = side 0 / ‖side 0‖`:

* `chord_dir`: the chord from corner `i` to corner `j` points between the directions of sides `i` and `j − 1`
  (induction on `j`; the new side is ahead of the chord by an angle in `[0, π]` or `2π`, by convexity at side `j`);
* `head_cap`: a head with long first side `h ≥ 5/2`, cap length `3` ending at corner `m + 1`, a gap of length `≤ 2` to
  the front corner `w` and a front arc of length `≤ 1` back to corner `0` puts the front chord `W = b e^{ix}` and the
  cap end `V` in the cap form of `seven_tenths` and `chord_transfer` (two equal chords `≤ 1` from `W` to `V`), with
  `τ − β ≤ physAt c m`, the physical angle at `V`.
-/

namespace IdealPrime

open Complex Finset FixedSep.ConvexTurn
open scoped Real

noncomputable section

/-- Adding a vector ahead by an angle `φ ∈ [0, 2π]` with `sin φ ≥ 0` turns by an angle in `[0, φ]`. -/
theorem two_vec {A ℓ φ : ℝ} (hA : 0 < A) (hℓ : 0 ≤ ℓ) (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2 * π) (hs : 0 ≤ Real.sin φ) :
    ∃ ψ, 0 ≤ ψ ∧ ψ ≤ φ ∧ (A : ℂ) + ℓ * cis φ = ‖(A : ℂ) + ℓ * cis φ‖ * cis ψ := by
  set z : ℂ := (A : ℂ) + ℓ * cis φ with hz
  have hre : z.re = A + ℓ * Real.cos φ := by simp [hz, cis]
  have him : z.im = ℓ * Real.sin φ := by simp [hz, cis]
  by_cases hz0 : z = 0
  · exact ⟨0, le_rfl, hφ0, by rw [hz0]; simp⟩
  rcases le_or_gt φ π with hφπ | hφπ
  · have hzi : 0 ≤ z.im := by rw [him]; positivity
    refine ⟨arg z, arg_nonneg_iff.2 hzi, ?_, polar z⟩
    -- `cross z (cis φ) = A sin φ ≥ 0`
    have hc := Complex.norm_mul_cos_arg z
    have hsn := Complex.norm_mul_sin_arg z
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hcr : 0 ≤ ‖z‖ * Real.sin (φ - arg z) := by
      rw [Real.sin_sub, mul_sub, ← mul_assoc, ← mul_assoc, mul_comm ‖z‖ (Real.sin φ), mul_comm ‖z‖ (Real.cos φ),
        mul_assoc, mul_assoc, hc, hsn, hre, him]
      nlinarith [mul_nonneg hA.le hs]
    have hsp : 0 ≤ Real.sin (φ - arg z) := nonneg_of_mul_nonneg_right (by linarith) hn
    have ha1 := arg_le_pi z
    have ha0 := arg_nonneg_iff.2 hzi
    by_contra hlt
    push Not at hlt
    -- `φ − arg z ∈ [−π, 0)`, `sin ≥ 0` forces `φ − arg z = −π`, so `φ = 0`, `arg z = π`
    have hm : -π ≤ φ - arg z := by linarith
    rcases hm.lt_or_eq with hm | hm
    · have := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) hm; linarith
    · have hφ0' : φ = 0 := by linarith
      have : arg z = π := by linarith
      rw [arg_eq_pi_iff] at this
      rw [hre, hφ0', Real.cos_zero] at this
      linarith [this.1]
  · -- `φ ∈ (π, 2π]` with `sin φ ≥ 0`: `φ = 2π`
    have h2 : φ = 2 * π := by
      by_contra hne
      have := Real.sin_neg_of_neg_of_neg_pi_lt (x := φ - 2 * π) (by linarith [lt_of_le_of_ne hφ hne])
        (by linarith)
      rw [Real.sin_sub_two_pi] at this; linarith
    refine ⟨0, le_rfl, hφ0, ?_⟩
    have hc : cis φ = 1 := by rw [h2]; exact Complex.ext (by simp [cis]) (by simp [cis])
    have hc0 : cis 0 = 1 := Complex.ext (by simp [cis]) (by simp [cis])
    rw [hz, hc, hc0, mul_one, mul_one]
    have : (A : ℂ) + ℓ = ((A + ℓ : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]

/-- Rotation by a unit complex number keeps the cross product. -/
theorem cross_conj_mul (u p q : ℂ) (hu : ‖u‖ = 1) :
    cross ((starRingEnd ℂ) u * p) ((starRingEnd ℂ) u * q) = cross p q := by
  have h : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u; rw [hu, Complex.normSq_apply] at this; nlinarith
  simp only [cross, mul_re, mul_im, conj_re, conj_im]
  linear_combination (p.re * q.im - p.im * q.re) * h

theorem norm_conj_mul (u z : ℂ) (hu : ‖u‖ = 1) : ‖(starRingEnd ℂ) u * z‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_conj, hu, one_mul]

theorem cross_cis (a b : ℝ) : cross (cis a) (cis b) = Real.sin (b - a) := by
  simp only [cross, cis, Real.sin_sub]; ring

theorem dirFrom_zero (c : ℕ → ℂ) (a : ℕ) : dirFrom c a 0 = 0 := by simp [dirFrom]

namespace SampleData

variable {c : ℕ → ℂ} {κ : ℕ → ℤ} {n M : ℕ} (hd : SampleData c κ n M)
include hd

theorem unit_side : ‖pside c 0 / (‖pside c 0‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 (hd.pside_ne 0))]

/-- The chord from corner `i` to corner `j` in the frame of side `0`. -/
theorem fr_chord {i j : ℕ} (hij : i ≤ j) :
    (starRingEnd ℂ) (pside c 0 / (‖pside c 0‖ : ℂ)) * (c j - c i) =
      ∑ k ∈ Ico i j, (‖pside c k‖ : ℂ) * cis (dirFrom c 0 k) := by
  have hj := hd.frame 0 j
  have hi := hd.frame 0 i
  simp only [zero_add] at hj hi
  have hu : (starRingEnd ℂ) (pside c 0 / (‖pside c 0‖ : ℂ)) * (pside c 0 / (‖pside c 0‖ : ℂ)) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd.unit_side]; simp
  have e : c j - c i = (c j - c 0) - (c i - c 0) := by ring
  rw [e, hj, hi, ← mul_sub, ← mul_assoc, hu, one_mul, Finset.sum_Ico_eq_sub _ hij]

/-- **Chord directions.** The chord from corner `i` to corner `j` (`i < j ≤ n`, not the closing chord `0 → n`)
points between the directions of sides `i` and `j − 1`. -/
theorem chord_dir {i k : ℕ} (hkn : i + 1 + k ≤ n) (hin : 0 < i ∨ i + 1 + k < n) :
    ∃ δ, dirFrom c 0 i ≤ δ ∧ δ ≤ dirFrom c 0 (i + k) ∧
      (starRingEnd ℂ) (pside c 0 / (‖pside c 0‖ : ℂ)) * (c (i + 1 + k) - c i) =
        (‖c (i + 1 + k) - c i‖ : ℂ) * cis δ := by
  set U := pside c 0 / (‖pside c 0‖ : ℂ) with hU
  have hU1 : ‖U‖ = 1 := hd.unit_side
  have hpos : ∀ j, 0 < ‖pside c j‖ := fun j => norm_pos_iff.2 (hd.pside_ne j)
  have hside : ∀ j, (starRingEnd ℂ) U * pside c j = (‖pside c j‖ : ℂ) * cis (dirFrom c 0 j) := fun j => by
    have := hd.fr_chord (Nat.le_succ j)
    rw [Nat.Ico_succ_singleton, sum_singleton] at this
    simpa only [pside] using this
  induction k with
  | zero =>
    refine ⟨dirFrom c 0 i, le_rfl, by simp, ?_⟩
    rw [add_zero]
    have := hside i
    simp only [pside] at this
    rw [this]
  | succ k ih =>
    obtain ⟨δ, hδ0, hδ1, hδ⟩ := ih (by omega) (by omega)
    set A := ‖c (i + 1 + k) - c i‖ with hA
    have hA0 : 0 < A := by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
      have := hd.inj (i + 1 + k) i (by omega) (by omega) h
      omega
    set d' := dirFrom c 0 (i + 1 + k) with hd'
    set ℓ := ‖pside c (i + 1 + k)‖ with hℓ
    have hmono := hd.dirFrom_mono 0
    have hφ0 : 0 ≤ d' - δ := by
      have := hmono (show i + k ≤ i + 1 + k by omega); linarith
    have hφ : d' - δ ≤ 2 * π := by
      have := hd.dirFrom_le 0 (show i + 1 + k ≤ n by omega)
      have := hd.dirFrom_nonneg 0 i
      linarith
    have hs : 0 ≤ Real.sin (d' - δ) := by
      have hcv := hd.cv (i + 1 + k) i
      rw [orient_eq_cross, ← cross_conj_mul U _ _ hU1] at hcv
      have e1 : c (i + 1 + k + 1) - c (i + 1 + k) = pside c (i + 1 + k) := rfl
      have e2 : (starRingEnd ℂ) U * (c i - c (i + 1 + k)) = -((A : ℂ) * cis δ) := by
        rw [← hδ]; ring
      rw [e1, hside, e2] at hcv
      have : cross ((ℓ : ℂ) * cis d') (-((A : ℂ) * cis δ)) = ℓ * A * Real.sin (d' - δ) := by
        have := cross_cis δ d'
        simp only [cross, cis, mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im] at this ⊢
        rw [← this]; ring
      rw [this] at hcv
      exact nonneg_of_mul_nonneg_right (by linarith) (mul_pos (hpos _) hA0)
    obtain ⟨ψ, hψ0, hψ1, hψ⟩ := two_vec (ℓ := ℓ) hA0 (hpos (i + 1 + k)).le hφ0 hφ hs
    refine ⟨δ + ψ, by linarith, ?_, ?_⟩
    · show δ + ψ ≤ dirFrom c 0 (i + (k + 1))
      rw [show i + (k + 1) = i + 1 + k by omega]; linarith
    · have hsplit : (starRingEnd ℂ) U * (c (i + 1 + (k + 1)) - c i) =
          cis δ * ((A : ℂ) + ℓ * cis (d' - δ)) := by
        have e : c (i + 1 + (k + 1)) - c i = (c (i + 1 + k) - c i) + pside c (i + 1 + k) := by
          simp only [pside]; rw [show i + 1 + (k + 1) = i + 1 + k + 1 by omega]; ring
        rw [e, mul_add, hδ, hside, ← hd', ← hℓ]
        have : cis δ * cis (d' - δ) = cis d' := by rw [← cis_add]; congr 1; ring
        linear_combination -(ℓ : ℂ) * this
      have hn : ‖c (i + 1 + (k + 1)) - c i‖ = ‖(A : ℂ) + ℓ * cis (d' - δ)‖ := by
        rw [← norm_conj_mul U _ hU1, hsplit, norm_mul, norm_cis, one_mul]
      rw [hsplit, hψ, hn, cis_add]; ring

/-- The cap read from corner `0`: the end `V` of the first `m + 1` sides in the cap form of the plane lemmas. -/
theorem cap_form (m : ℕ) :
    ((starRingEnd ℂ) (pside c 0 / (‖pside c 0‖ : ℂ)) * (c (m + 1) - c 0)).re =
        ‖pside c 0‖ + ∑ k ∈ range m, ‖pside c (k + 1)‖ * Real.cos (dirFrom c 0 (k + 1)) ∧
      ((starRingEnd ℂ) (pside c 0 / (‖pside c 0‖ : ℂ)) * (c (m + 1) - c 0)).im =
        ∑ k ∈ range m, ‖pside c (k + 1)‖ * Real.sin (dirFrom c 0 (k + 1)) := by
  obtain ⟨hr, hi⟩ := hd.frame_re_im 0 (m + 1)
  simp only [zero_add] at hr hi
  rw [hr, hi, sum_range_succ', sum_range_succ', dirFrom_zero, Real.cos_zero, Real.sin_zero]
  constructor <;> ring

omit hd in
theorem arc_le {i j : ℕ} (hij : i ≤ j) : ‖c j - c i‖ ≤ ∑ k ∈ Ico i j, ‖pside c k‖ :=
  norm_sub_le_arcLen c hij

/-- **The head cap.** A long first side `h ≥ 5/2`, a cap of length `3` ending at corner `m + 1`, a gap of length
`≤ 2` to the front corner `w` and a front arc of length `≤ 1` back to corner `0`. With `W = b e^{ix}` the front corner
and `τ` the direction of the last cap side, both in the frame of side `0`: `x ∈ [0, π]`, `b ∈ (0, 1]`, the chord
transfer `c_b x + (1 − (1 + c_b)(3 − h)/3) τ ≤ physAt c m`, and the seven-tenths bound `x ≤ 7τ/10` when `b > 2/3`. -/
theorem head_cap {m w : ℕ} (hmw : m + 1 < w) (hwn : w < n) (hh : 5 / 2 ≤ ‖pside c 0‖)
    (hcap : ∑ k ∈ range (m + 1), ‖pside c k‖ = 3) (hgap : ∑ k ∈ Ico (m + 1) w, ‖pside c k‖ ≤ 2)
    (hfront : ∑ k ∈ Ico w n, ‖pside c k‖ ≤ 1) :
    let W := (starRingEnd ℂ) (pside c 0 / (‖pside c 0‖ : ℂ)) * (c w - c 0)
    let b := ‖c w - c 0‖
    let τ := dirFrom c 0 m
    (0 ≤ arg W ∧ arg W ≤ π) ∧ (0 < b ∧ b ≤ 1) ∧ W.re = b * Real.cos (arg W) ∧ W.im = b * Real.sin (arg W) ∧
      2 / π * Real.arcsin (b / 2) * arg W +
          (1 - (1 + 2 / π * Real.arcsin (b / 2)) * (3 - ‖pside c 0‖) / 3) * τ ≤ physAt c m ∧
      (2 / 3 < b → arg W ≤ 7 / 10 * τ) := by
  intro W b τ
  set U := pside c 0 / (‖pside c 0‖ : ℂ) with hU
  have hU1 : ‖U‖ = 1 := hd.unit_side
  set V := (starRingEnd ℂ) U * (c (m + 1) - c 0) with hV
  set x := arg W with hx
  have hpos : ∀ j, 0 < ‖pside c j‖ := fun j => norm_pos_iff.2 (hd.pside_ne j)
  have hmono := hd.dirFrom_mono 0
  -- the front corner
  have hWn : ‖W‖ = b := norm_conj_mul U _ hU1
  have hb0 : 0 < b := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have := hd.inj w 0 hwn hd.pos h
    omega
  have hcn : c n = c 0 := by simpa using hd.cper 0
  have hb1 : b ≤ 1 := by
    have := arc_le (c := c) hwn.le
    rw [hcn, ← norm_neg, neg_sub] at this
    linarith
  have hWim : 0 ≤ W.im := by
    have hcv := hd.cv 0 w
    rw [orient_eq_cross, ← cross_conj_mul U _ _ hU1] at hcv
    have e1 : (starRingEnd ℂ) U * (c (0 + 1) - c 0) = (‖pside c 0‖ : ℂ) := by
      have := hd.fr_chord (Nat.zero_le 1)
      simp only [Nat.Ico_succ_singleton, sum_singleton, dirFrom_zero] at this
      rw [this, show cis 0 = 1 from Complex.ext (by simp [cis]) (by simp [cis]), mul_one]
    rw [e1] at hcv
    simp only [cross, ofReal_re, ofReal_im, zero_mul, sub_zero] at hcv
    exact nonneg_of_mul_nonneg_right hcv (hpos 0)
  have hx0 : 0 ≤ x := arg_nonneg_iff.2 hWim
  have hxπ : x ≤ π := arg_le_pi W
  have hWre : W.re = b * Real.cos x := by rw [← hWn]; exact (Complex.norm_mul_cos_arg W).symm
  have hWim' : W.im = b * Real.sin x := by rw [← hWn]; exact (Complex.norm_mul_sin_arg W).symm
  -- the cap form
  obtain ⟨hre, him⟩ := hd.cap_form m
  have hsum : ∑ k ∈ range m, ‖pside c (k + 1)‖ = 3 - ‖pside c 0‖ := by
    rw [sum_range_succ'] at hcap; linarith
  have hℓ : ∀ k ∈ range m, 0 ≤ ‖pside c (k + 1)‖ := fun k _ => norm_nonneg _
  have ht : ∀ k ∈ range m, 0 ≤ dirFrom c 0 (k + 1) ∧ dirFrom c 0 (k + 1) ≤ τ := fun k hk =>
    ⟨hd.dirFrom_nonneg 0 _, hmono (by simp at hk; omega)⟩
  have hτ0 : 0 ≤ τ := hd.dirFrom_nonneg 0 m
  have hτ2 : τ ≤ 2 * π := hd.dirFrom_le 0 (by omega)
  -- the gap chord `V → W`
  obtain ⟨δ₁, hδ₁0, hδ₁1, hδ₁⟩ := hd.chord_dir (i := m + 1) (k := w - m - 2) (by omega) (Or.inl (by omega))
  rw [show m + 1 + 1 + (w - m - 2) = w by omega] at hδ₁
  rw [show m + 1 + (w - m - 2) = w - 1 by omega] at hδ₁1
  set D := ‖c w - c (m + 1)‖ with hD
  have hD2 : D ≤ 2 := (arc_le (c := c) hmw.le).trans hgap
  have hVW : V - W = (D : ℂ) * cis (δ₁ - π) := by
    have e : V - W = -((starRingEnd ℂ) U * (c w - c (m + 1))) := by rw [hV]; ring
    rw [e, hδ₁, show δ₁ - π = δ₁ + -π by ring, cis_add,
      show cis (-π) = -1 from Complex.ext (by simp [cis]) (by simp [cis])]
    ring
  -- the front chord `W → 0`
  have hβx : δ₁ - π ≤ x := by
    rcases hxπ.lt_or_eq with hxlt | hxeq
    · obtain ⟨δ₂, hδ₂0, hδ₂1, hδ₂⟩ := hd.chord_dir (i := w) (k := n - w - 1) (by omega) (Or.inl (by omega))
      rw [show w + 1 + (n - w - 1) = n by omega, hcn] at hδ₂
      have hδ₂le : δ₂ ≤ 2 * π := hδ₂1.trans (hd.dirFrom_le 0 (by omega))
      have hnorm : ‖c 0 - c w‖ = b := by rw [← norm_neg, neg_sub]
      have e1 : (b : ℂ) * cis δ₂ = (b : ℂ) * cis (x + π) := by
        rw [← hnorm, ← hδ₂, cis_add, show cis π = -1 from Complex.ext (by simp [cis]) (by simp [cis]), hnorm,
          mul_neg_one, show (starRingEnd ℂ) U * (c 0 - c w) = -W by ring]
        rw [← hWn]; conv_lhs => rw [polar W]
        rw [← hx]; ring
      have e2 : cis δ₂ = cis (x + π) := by
        have : (b : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
        exact mul_left_cancel₀ this e1
      have hc : Real.cos (δ₂ - (x + π)) = 1 := by
        have hr := congrArg Complex.re e2
        have hi := congrArg Complex.im e2
        simp only [cis] at hr hi
        rw [Real.cos_sub, hr, hi]; nlinarith [Real.sin_sq_add_cos_sq (x + π)]
      have hδ₂x : δ₂ ≤ x + π := by
        by_contra hgt
        push Not at hgt
        set y := δ₂ - (x + π) with hy
        have hy0 : 0 < y / 2 := by linarith
        have hy1 : y / 2 < π := by linarith
        have hs := Real.sin_pos_of_pos_of_lt_pi hy0 hy1
        have : Real.cos y = 1 - 2 * Real.sin (y / 2) ^ 2 := by
          rw [← cos_eq_one_sub_two_sin_sq]; ring_nf
        nlinarith
      have := hmono (show w - 1 ≤ w by omega)
      linarith
    · have := hd.dirFrom_le 0 (show w - 1 ≤ n by omega)
      linarith
  have hβτ : τ - π ≤ δ₁ - π := by
    have : τ ≤ dirFrom c 0 (m + 1) := hmono (by omega)
    linarith
  -- the physical angle at `V`
  have hθV : τ - (δ₁ - π) ≤ physAt c m := by
    have e : dirFrom c 0 (m + 1) = τ + turnAt c m := by
      rw [dirFrom_succ]; simp only [zero_add]; rfl
    simp only [physAt]
    linarith
  have hcre : V.re = b * Real.cos x + D / 2 * Real.cos (δ₁ - π) + D / 2 * Real.cos (δ₁ - π) := by
    have := congrArg Complex.re hVW
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, cis, zero_mul, sub_zero] at this
    linarith
  have hcim : V.im = b * Real.sin x + D / 2 * Real.sin (δ₁ - π) + D / 2 * Real.sin (δ₁ - π) := by
    have := congrArg Complex.im hVW
    simp only [sub_im, mul_im, ofReal_re, ofReal_im, cis, zero_mul, add_zero] at this
    linarith
  refine ⟨⟨hx0, hxπ⟩, ⟨hb0, hb1⟩, hWre, hWim', ?_, fun hb => ?_⟩
  · have := chord_transfer (n := m) (ℓ := fun k => ‖pside c (k + 1)‖) (t := fun k => dirFrom c 0 (k + 1))
      (V := V) (h := ‖pside c 0‖) (τ := τ) (b := b) (x := x) (ℓm := D / 2) (a := D / 2) (βm := δ₁ - π)
      (βb := δ₁ - π) hh hℓ hsum ht hτ0 hτ2 hre him hb0 hb1 (by positivity) (by linarith) (by positivity)
      (by linarith) hcre hcim le_rfl hβx hxπ hβτ
    linarith
  · refine seven_tenths (n := m) (ℓ := fun k => ‖pside c (k + 1)‖) (t := fun k => dirFrom c 0 (k + 1))
      (V := V) (h := ‖pside c 0‖) (τ := τ) (b := b) (x := x) hh hℓ hsum ht hτ0 hre him hb hb1 hxπ ?_
    have : (V.re - b * Real.cos x) ^ 2 + (V.im - b * Real.sin x) ^ 2 = D ^ 2 := by
      rw [hcre, hcim]
      have := Real.sin_sq_add_cos_sq (δ₁ - π)
      linear_combination D ^ 2 * this
    rw [this]
    have hD0 : 0 ≤ D := norm_nonneg _
    calc D ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hD0 hD2 2
      _ = 4 := by norm_num

/-- The side `p` into corner `n ≡ 0`, seen from corner `0`: `conj u · (c p − c 0) = ‖side p‖ e^{i θ}` with `θ` the
physical angle at corner `0`. -/
theorem front_polar {p : ℕ} (hn : n = p + 1) :
    (starRingEnd ℂ) (pside c 0 / (‖pside c 0‖ : ℂ)) * (c p - c 0) = (‖pside c p‖ : ℂ) * cis (physAt c p) := by
  have hcn : c (p + 1) = c 0 := by rw [← hn]; simpa using hd.cper 0
  have hs := hd.fr_chord (Nat.le_succ p)
  rw [Nat.Ico_succ_singleton, sum_singleton, hcn] at hs
  have hper := hd.dirFrom_period 0
  rw [hn, dirFrom_succ] at hper
  simp only [zero_add] at hper
  have hθ : physAt c p = dirFrom c 0 p + -π := by simp only [physAt]; linarith
  rw [hθ, cis_add, show cis (-π) = -1 from Complex.ext (by simp [cis]) (by simp [cis])]
  have e : (starRingEnd ℂ) (pside c 0 / (‖pside c 0‖ : ℂ)) * (c p - c 0) =
      -((starRingEnd ℂ) (pside c 0 / (‖pside c 0‖ : ℂ)) * (c 0 - c p)) := by ring
  rw [e, hs]; ring

/-- **The P_t front.** At a head whose front side into corner `0` is a straight half unit, with the cap end within
`5/2` of its far end, the physical angle at corner `0` is at most the cap turning. -/
theorem head_pt {m p : ℕ} (hn : n = p + 1) (hh : 5 / 2 ≤ ‖pside c 0‖)
    (hcap : ∑ k ∈ range (m + 1), ‖pside c k‖ = 3) (hhalf : ‖pside c p‖ = 1 / 2)
    (hrest : ‖c p - c (m + 1)‖ ≤ 5 / 2) : physAt c p ≤ dirFrom c 0 m := by
  set U := pside c 0 / (‖pside c 0‖ : ℂ) with hU
  have hU1 : ‖U‖ = 1 := hd.unit_side
  set V := (starRingEnd ℂ) U * (c (m + 1) - c 0) with hV
  set θ := physAt c p with hθ
  have hmono := hd.dirFrom_mono 0
  obtain ⟨hre, him⟩ := hd.cap_form m
  have hsum : ∑ k ∈ range m, ‖pside c (k + 1)‖ = 3 - ‖pside c 0‖ := by
    rw [sum_range_succ'] at hcap; linarith
  have hℓ : ∀ k ∈ range m, 0 ≤ ‖pside c (k + 1)‖ := fun k _ => norm_nonneg _
  have ht : ∀ k ∈ range m, 0 ≤ dirFrom c 0 (k + 1) ∧ dirFrom c 0 (k + 1) ≤ dirFrom c 0 m := fun k hk =>
    ⟨hd.dirFrom_nonneg 0 _, hmono (by simp at hk; omega)⟩
  have hZ := hd.front_polar hn
  rw [hhalf] at hZ
  have hVZ : V - (starRingEnd ℂ) U * (c p - c 0) = (starRingEnd ℂ) U * (c (m + 1) - c p) := by rw [hV]; ring
  rw [hZ] at hVZ
  have hfe : (V.re - 1 / 2 * Real.cos θ) ^ 2 + (V.im - 1 / 2 * Real.sin θ) ^ 2 = ‖c (m + 1) - c p‖ ^ 2 := by
    rw [← norm_conj_mul U _ hU1, ← hVZ, Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, cis, hθ]
    ring
  refine pt_front (n := m) (ℓ := fun k => ‖pside c (k + 1)‖) (t := fun k => dirFrom c 0 (k + 1)) (V := V)
    (h := ‖pside c 0‖) (τ := dirFrom c 0 m) (θ := θ) hh hℓ hsum ht (hd.dirFrom_nonneg 0 m) hre him
    (hd.physAt_mem p).2 ?_
  rw [hfe]
  have h0 : 0 ≤ ‖c (m + 1) - c p‖ := norm_nonneg _
  rw [← norm_neg, neg_sub] at h0
  calc ‖c (m + 1) - c p‖ ^ 2 = ‖c p - c (m + 1)‖ ^ 2 := by rw [← norm_neg, neg_sub]
    _ ≤ (5 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hrest 2
    _ = 25 / 4 := by norm_num

end SampleData

end

end IdealPrime
