import IdealPrime.CuspAny

/-!
# Plane tools for the range and anchor steps

`notes/g1-specs/2026-11-05-idealprime-range-anchor.md` §2. The sum of distances to two points is convex, so on a
triangle it is at most its largest vertex value (`focal_tri`). A point on the closed left of every edge of a polygon
and strictly right of a chord lies in a triangle of the cap cut off by the chord (`cap_focal`); a point inside a
convex polygon lies in a triangle of the fan from a vertex (`focal_le`). `cone_dot` compares directions in a cone;
`no_return` says a convex polygon passes each vertex once per period.
-/

namespace IdealPrime

open FixedSep.ConvexTurn Finset
open scoped Real

noncomputable section

/-! ## Triangles -/

/-- The three subtriangles add up. -/
theorem orient_split (A B C z : ℂ) : orient A B C = orient B C z + orient C A z + orient A B z := by
  simp only [orient, Complex.sub_re, Complex.sub_im]; ring

/-- Barycentric coordinates. -/
theorem bary (A B C z : ℂ) :
    (orient A B C : ℂ) * z = (orient B C z : ℂ) * A + (orient C A z : ℂ) * B + (orient A B z : ℂ) * C := by
  apply Complex.ext <;>
    simp only [orient, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im] <;> ring

/-- The focal sum `f p = ‖p − P‖ + ‖p − P'‖` is convex on triangles. -/
theorem focal_comb (A B C P P' : ℂ) {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hs : α + β + γ = 1) :
    ‖(α : ℂ) * A + (β : ℂ) * B + (γ : ℂ) * C - P‖ + ‖(α : ℂ) * A + (β : ℂ) * B + (γ : ℂ) * C - P'‖ ≤
      α * (‖A - P‖ + ‖A - P'‖) + β * (‖B - P‖ + ‖B - P'‖) + γ * (‖C - P‖ + ‖C - P'‖) := by
  have key : ∀ Q : ℂ, ‖(α : ℂ) * A + (β : ℂ) * B + (γ : ℂ) * C - Q‖ ≤
      α * ‖A - Q‖ + β * ‖B - Q‖ + γ * ‖C - Q‖ := by
    intro Q
    have hQ : (α : ℂ) * A + (β : ℂ) * B + (γ : ℂ) * C - Q =
        (α : ℂ) * (A - Q) + (β : ℂ) * (B - Q) + (γ : ℂ) * (C - Q) := by
      have : (α : ℂ) + β + γ = 1 := by exact_mod_cast hs
      linear_combination Q * this
    rw [hQ]
    refine (norm_add₃_le).trans (le_of_eq ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα, abs_of_nonneg hβ,
      abs_of_nonneg hγ]
  have := key P; have := key P'
  linarith

/-- A point of a positively oriented triangle has focal sum at most the largest vertex value. -/
theorem focal_tri {A B C z P P' : ℂ} {L : ℝ} (hD : 0 < orient A B C) (h1 : 0 ≤ orient B C z)
    (h2 : 0 ≤ orient C A z) (h3 : 0 ≤ orient A B z) (hA : ‖A - P‖ + ‖A - P'‖ ≤ L)
    (hB : ‖B - P‖ + ‖B - P'‖ ≤ L) (hC : ‖C - P‖ + ‖C - P'‖ ≤ L) : ‖z - P‖ + ‖z - P'‖ ≤ L := by
  set D := orient A B C
  have hz : z = ((orient B C z / D : ℝ) : ℂ) * A + ((orient C A z / D : ℝ) : ℂ) * B +
      ((orient A B z / D : ℝ) : ℂ) * C := by
    have hb := bary A B C z
    have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    apply mul_left_cancel₀ hD'
    rw [hb]; push_cast; field_simp
  have hs : orient B C z / D + orient C A z / D + orient A B z / D = 1 := by
    rw [← add_div, ← add_div, div_eq_one_iff_eq hD.ne']; exact (orient_split A B C z).symm
  rw [hz]
  refine (focal_comb A B C P P' (div_nonneg h1 hD.le) (div_nonneg h2 hD.le) (div_nonneg h3 hD.le) hs).trans ?_
  have := mul_le_mul_of_nonneg_left hA (div_nonneg h1 hD.le)
  have := mul_le_mul_of_nonneg_left hB (div_nonneg h2 hD.le)
  have := mul_le_mul_of_nonneg_left hC (div_nonneg h3 hD.le)
  have hL : orient B C z / D * L + orient C A z / D * L + orient A B z / D * L = L := by
    rw [← add_mul, ← add_mul, hs, one_mul]
  linarith

/-! ## Caps -/

theorem arcLen_split (b : ℕ → ℂ) {a m c : ℕ} (h1 : a ≤ m) (h2 : m ≤ c) :
    arcLen b a m + arcLen b m c = arcLen b a c := by
  simp only [arcLen]; exact sum_Ico_consecutive _ h1 h2

theorem arcLen_succ (b : ℕ → ℂ) {a m : ℕ} (h : a ≤ m) :
    arcLen b a (m + 1) = arcLen b a m + ‖b (m + 1) - b m‖ := by
  simp only [arcLen]; rw [sum_Ico_succ_top h]

/-- **Strict caps.** A point on the closed left of every edge and strictly right of the chord from `b k` to
`b k'` has focal sum at most the arc between them. -/
theorem cap_focal {b : ℕ → ℂ} {z : ℂ} (hz : ∀ j, 0 ≤ orient (b j) (b (j + 1)) z) {k k' : ℕ} (hkk : k < k')
    (hneg : orient (b k) (b k') z < 0) : ‖z - b k‖ + ‖z - b k'‖ ≤ arcLen b k k' := by
  set g : ℕ → ℝ := fun i => orient (b k) (b i) z
  have hex : ∃ n, g (k + n) < 0 := ⟨k' - k, by simp only [g]; rwa [Nat.add_sub_cancel' hkk.le]⟩
  have hn : g (k + Nat.find hex) < 0 := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := by
    intro h0; rw [h0] at hn; simp only [g, add_zero, orient, sub_self, Complex.zero_re, Complex.zero_im] at hn
    linarith
  obtain ⟨m, hmn⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hm : 0 ≤ g (k + m) := not_lt.1 (Nat.find_min hex (show m < Nat.find hex by omega))
  have hle : k + m + 1 ≤ k' := by
    have := Nat.find_min' hex (show g (k + (k' - k)) < 0 by simp only [g]; rwa [Nat.add_sub_cancel' hkk.le])
    omega
  rw [hmn] at hn
  -- the triangle `(b k, b j, b (j + 1))`, `j = k + m`
  set j := k + m
  have hD : 0 < orient (b k) (b j) (b (j + 1)) := by
    have := orient_split (b k) (b j) (b (j + 1)) z
    have h2 : orient (b (j + 1)) (b k) z = -g (j + 1) := by
      simp only [g, orient, Complex.sub_re, Complex.sub_im]; ring
    have := hz j
    simp only [g] at hm hn
    rw [show k + (m + 1) = j + 1 by omega] at hn
    linarith
  have hfoc : ‖z - b k‖ + ‖z - b (j + 1)‖ ≤ arcLen b k (j + 1) := by
    have hkj : k ≤ j := by omega
    have hA : ‖b k - b k‖ + ‖b k - b (j + 1)‖ ≤ arcLen b k (j + 1) := by
      rw [sub_self, norm_zero, zero_add, norm_sub_rev]; exact norm_sub_le_arcLen b (by omega)
    have hB : ‖b j - b k‖ + ‖b j - b (j + 1)‖ ≤ arcLen b k (j + 1) := by
      rw [arcLen_succ b hkj, norm_sub_rev (b j) (b (j + 1))]
      linarith [norm_sub_le_arcLen b hkj]
    have hC : ‖b (j + 1) - b k‖ + ‖b (j + 1) - b (j + 1)‖ ≤ arcLen b k (j + 1) := by
      rw [sub_self, norm_zero, add_zero]; exact norm_sub_le_arcLen b (by omega)
    refine focal_tri hD (hz j) ?_ ?_ hA hB hC
    · have : orient (b (j + 1)) (b k) z = -g (j + 1) := by
        simp only [g, orient, Complex.sub_re, Complex.sub_im]; ring
      rw [this]; simp only [g] at hn ⊢; rw [show k + (m + 1) = j + 1 by omega] at hn; linarith
    · exact hm
  have htail : ‖z - b k'‖ ≤ ‖z - b (j + 1)‖ + arcLen b (j + 1) k' := by
    calc ‖z - b k'‖ ≤ ‖z - b (j + 1)‖ + ‖b k' - b (j + 1)‖ := by
          rw [show z - b k' = (z - b (j + 1)) - (b k' - b (j + 1)) by ring]; exact norm_sub_le _ _
      _ ≤ _ := by linarith [norm_sub_le_arcLen b hle]
  have := arcLen_split b (show k ≤ j + 1 by omega) hle
  linarith

/-! ## The whole polygon -/

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

/-- Strictly inside: the fan from `b 0`. -/
theorem focal_le_strict {z P P' : ℂ} {L : ℝ} (hv : ∀ j, ‖b j - P‖ + ‖b j - P'‖ ≤ L)
    (hz : ∀ j, 0 < orient (b j) (b (j + 1)) z) : ‖z - P‖ + ‖z - P'‖ ≤ L := by
  set g : ℕ → ℝ := fun i => orient (b 0) (b i) z
  have hgM : g M = 0 := by
    simp only [g]; rw [show M = 0 + M by omega, hb.periodic]
    simp only [orient, sub_self, Complex.zero_re, Complex.zero_im]; ring
  have hex : ∃ n, g (1 + n) ≤ 0 := ⟨M - 1, by rw [show 1 + (M - 1) = M by have := hb.pos; omega, hgM]⟩
  set n := Nat.find hex
  have hn : g (1 + n) ≤ 0 := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h0; rw [h0] at hn; have := hz 0; simp only [g, add_zero] at hn; linarith
  obtain ⟨j, hj⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hg1 : 0 ≤ g (j + 1) := by
    have := Nat.find_min hex (show j < n by omega)
    rw [show 1 + j = j + 1 by omega] at this; exact not_lt.1 (fun h => this h.le)
  rw [hj, show 1 + (j + 1) = j + 2 by omega] at hn
  have h2 : orient (b (j + 2)) (b 0) z = -g (j + 2) := by
    simp only [g, orient, Complex.sub_re, Complex.sub_im]; ring
  have hD : 0 < orient (b 0) (b (j + 1)) (b (j + 2)) := by
    have := orient_split (b 0) (b (j + 1)) (b (j + 2)) z
    have := hz (j + 1)
    simp only [g] at hg1 hn h2
    linarith
  refine focal_tri hD (hz (j + 1)).le ?_ hg1 (hv 0) (hv (j + 1)) (hv (j + 2))
  rw [h2]; linarith

/-- **Focal sums on a convex polygon.** A focal bound at every vertex holds at every point of the polygon. -/
theorem focal_le {z P P' : ℂ} {L : ℝ} (hv : ∀ j, ‖b j - P‖ + ‖b j - P'‖ ≤ L) (hz : Contains b M z) :
    ‖z - P‖ + ‖z - P'‖ ≤ L := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set δ := min 1 (ε / (2 * ‖z‖ + 1))
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  set z' := z + (δ : ℂ) * (0 - z)
  have hin : ∀ j, 0 < orient (b j) (b (j + 1)) z' := by
    intro j; simp only [z']; rw [orient_affine]
    have := hz j; have := hb.inside j
    nlinarith
  have h' := hb.focal_le_strict hv hin
  have hd : ‖z - z'‖ = δ * ‖z‖ := by
    simp only [z']; rw [show z - (z + (δ : ℂ) * (0 - z)) = (δ : ℂ) * z by ring, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hδ0]
  have hδz : δ * ‖z‖ * 2 < ε := by
    have : δ ≤ ε / (2 * ‖z‖ + 1) := min_le_right _ _
    have h3 : δ * (2 * ‖z‖ + 1) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at this
    nlinarith [norm_nonneg z]
  have t1 : ‖z - P‖ ≤ ‖z - z'‖ + ‖z' - P‖ := by
    rw [show z - P = (z - z') + (z' - P) by ring]; exact norm_add_le _ _
  have t2 : ‖z - P'‖ ≤ ‖z - z'‖ + ‖z' - P'‖ := by
    rw [show z - P' = (z - z') + (z' - P') by ring]; exact norm_add_le _ _
  linarith

/-- **No return.** Within one period the boundary does not pass a vertex again. -/
theorem no_return {k m : ℕ} (hkm : k < m) (hm : m + 1 < k + M) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    edgePt b m t ≠ b k := by
  intro he
  have hcm := hb.cross_pos m
  -- `b k = (1 - t) b m + t b (m + 1)`
  have c1 : cross (b m) (b k) = t * cross (b m) (b (m + 1)) := by
    rw [← he]; simp only [edgePt, cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]; ring
  have c2 : cross (b k) (b (m + 1)) = (1 - t) * cross (b m) (b (m + 1)) := by
    rw [← he]; simp only [edgePt, cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]; ring
  have p1 : cross (b m) (b k) = ‖b m‖ * ‖b k‖ * Real.sin (ang b k - ang b m) := by
    rw [hb.polar_ang m, hb.polar_ang k, cross_polar, ← hb.polar_ang m, ← hb.polar_ang k]
  have p2 : cross (b k) (b (m + 1)) = ‖b k‖ * ‖b (m + 1)‖ * Real.sin (ang b (m + 1) - ang b k) := by
    rw [hb.polar_ang k, hb.polar_ang (m + 1), cross_polar, ← hb.polar_ang k, ← hb.polar_ang (m + 1)]
  have nk := norm_pos_iff.2 (hb.ne_zero k)
  have nm := norm_pos_iff.2 (hb.ne_zero m)
  have nm1 := norm_pos_iff.2 (hb.ne_zero (m + 1))
  have a1 := hb.ang_strictMono hkm
  have a2 := hb.ang_lt_succ m
  have a3 := hb.ang_succ_lt m
  have a4 : ang b (m + 1) < ang b k + 2 * π := by
    rw [← hb.ang_add_period k]; exact hb.ang_strictMono hm
  -- `sin (ang k − ang m) ≥ 0` with `ang k − ang m ∈ (−2π, 0)` forces `ang m − ang k ≥ π`
  have s1 : 0 ≤ Real.sin (ang b k - ang b m) := by
    have : 0 ≤ ‖b m‖ * ‖b k‖ * Real.sin (ang b k - ang b m) := by rw [← p1, c1]; positivity
    by_contra hc; push Not at hc
    have := mul_neg_of_pos_of_neg (mul_pos nm nk) hc; linarith
  have hπ : π ≤ ang b m - ang b k := by
    by_contra hc; push Not at hc
    have := Real.sin_pos_of_pos_of_lt_pi (x := ang b m - ang b k) (by linarith) hc
    rw [show ang b k - ang b m = -(ang b m - ang b k) by ring, Real.sin_neg] at s1; linarith
  -- then `ang (m + 1) − ang k ∈ (π, 2π)` has negative sine
  have s2 : Real.sin (ang b (m + 1) - ang b k) < 0 := by
    rw [← Real.sin_sub_two_pi]; exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have : 0 ≤ ‖b k‖ * ‖b (m + 1)‖ * Real.sin (ang b (m + 1) - ang b k) := by
    rw [← p2, c2]; exact mul_nonneg (by linarith) hcm.le
  have := mul_neg_of_pos_of_neg (mul_pos nk nm1) s2
  linarith

end ConvexAround

/-! ## Cones -/

/-- Coordinates along a unit vector `e`. -/
theorem dot_split {e : ℂ} (he : ‖e‖ = 1) (u z : ℂ) : dot u z = dot u e * dot z e + cross e u * cross e z := by
  have h : e.re ^ 2 + e.im ^ 2 = 1 := by rw [← sq_norm_eq, he]; norm_num
  simp only [dot, cross]; linear_combination (-(u.re * z.re + u.im * z.im)) * h

theorem cross_split {e : ℂ} (he : ‖e‖ = 1) (z u : ℂ) : cross z u = dot z e * cross e u - cross e z * dot u e := by
  have h : e.re ^ 2 + e.im ^ 2 = 1 := by rw [← sq_norm_eq, he]; norm_num
  simp only [dot, cross]; linear_combination (-(z.re * u.im - z.im * u.re)) * h

theorem norm_split {e : ℂ} (he : ‖e‖ = 1) (z : ℂ) : ‖z‖ ^ 2 = dot z e ^ 2 + cross e z ^ 2 := by
  have := lagrange z e
  rw [he] at this
  have hc : cross e z = -cross z e := by simp only [cross]; ring
  rw [hc]; linarith

/-- The cone inequality in coordinates along `e`: `z = (zp, zq)`, `u = (up, uq)`, `n = ‖z‖`. -/
theorem cone_real {n zp zq up uq : ℝ} (hn : n ^ 2 = zp ^ 2 + zq ^ 2) (hn0 : 0 ≤ n) (hez : 0 ≤ zq)
    (hzu : 0 ≤ zp * uq - zq * up) (heu : 0 ≤ uq) (hray : uq = 0 → up ≤ 0) : n * up ≤ up * zp + uq * zq := by
  have hzp : zp ≤ n := by nlinarith [sq_nonneg zq, abs_le_of_sq_le_sq' (show zp ^ 2 ≤ n ^ 2 by nlinarith) hn0]
  rcases le_or_gt up 0 with hu | hu
  · nlinarith [mul_nonneg heu hez]
  · have huq : 0 < uq := by
      rcases heu.lt_or_eq with h | h
      · exact h
      · exact absurd (hray h.symm) (not_le.2 hu)
    -- `zp ≥ 0`, and `uq zq (n + zp) ≥ up zq² = up (n − zp)(n + zp)`
    have hzp0 : 0 ≤ zp := by
      by_contra hc; push Not at hc; nlinarith [mul_nonneg hu.le hez]
    rcases (show 0 ≤ n + zp by linarith).lt_or_eq with hpos | hzero
    · have h1 : up * (n - zp) * (n + zp) ≤ uq * zq * (n + zp) := by
        have : up * (n - zp) * (n + zp) = up * zq ^ 2 := by nlinarith
        rw [this]; nlinarith [mul_nonneg hez (show 0 ≤ uq * n by positivity)]
      have := le_of_mul_le_mul_right h1 hpos
      nlinarith
    · have hz0 : n = 0 := by linarith
      have : zq = 0 := by nlinarith
      rw [hz0, this]; nlinarith

/-- **Cones.** For `z` in the cone from the unit vector `e` to `u` (`u` not on the open ray of `e`):
`‖z‖ ⟨u, e⟩ ≤ ⟨u, z⟩`. -/
theorem cone_dot {e z u : ℂ} (he : ‖e‖ = 1) (hez : 0 ≤ cross e z) (hzu : 0 ≤ cross z u) (heu : 0 ≤ cross e u)
    (hray : cross e u = 0 → dot u e ≤ 0) : ‖z‖ * dot u e ≤ dot u z := by
  rw [dot_split he u z]
  rw [cross_split he z u] at hzu
  exact cone_real (norm_split he z) (norm_nonneg z) hez hzu heu hray

/-- The mirror image: the cone from `−e` to `u`, traversed clockwise. -/
theorem cone_dot_neg {e z u : ℂ} (he : ‖e‖ = 1) (hez : 0 ≤ cross e z) (hzu : cross z u ≤ 0)
    (heu : 0 ≤ cross e u) (hray : cross e u = 0 → 0 ≤ dot u e) : -(‖z‖ * dot u e) ≤ dot u z := by
  rw [dot_split he u z]
  rw [cross_split he z u] at hzu
  have := cone_real (zp := -dot z e) (up := -dot u e) (by rw [norm_split he z]; ring) (norm_nonneg z) hez
    (by linarith) heu (fun h => by linarith [hray h])
  linarith

end

end IdealPrime
