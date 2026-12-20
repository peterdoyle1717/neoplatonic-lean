import IdealPrime.Informal.IntegerTriangles
import IdealPrime.Informal.ArmSixty

/-!
# §6. Where the partner can sit

Every triangle of `T` is `(1,1,1)`, `(1,1,2)` or `(1,2,5)` (§5). At the closest pair `x, y` the boundary of `Q_x` is
made of five kinds of piece; the sweeps they subtend at `z` (the foot of `y`) are bounded; the own mark of `y` is at
the midpoint of a 2-side at both ends (not at position 2 or 1 of a long side); the kite (6.2); and the remaining
perimeter is four unit chunks between retained marks. G1 spec `notes/g1-specs/2026-11-06-informal-partner.md`
(section 6 governs).

Sweeps are read off the polygon's angle lift: `dot (b k) (b k') = ‖b k‖‖b k'‖ cos Δ`, `cross = ‖b k‖‖b k'‖ sin Δ`,
`Δ = ang b k' − ang b k ∈ [0, 2π)` (`sweep_cos`, `sweep_sin`), and `Δ < π` comes from the cap fact (`cap_fact`) or
from a single side.
-/

namespace IdealPrime.ConvexAround

open Finset
open scoped Real

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

theorem sweep_cos (k k' : ℕ) : dot (b k) (b k') = ‖b k‖ * ‖b k'‖ * Real.cos (ang b k' - ang b k) := by
  have e := dot_polar ‖b k‖ ‖b k'‖ (ang b k) (ang b k')
  rwa [← hb.polar_ang k, ← hb.polar_ang k'] at e

theorem sweep_sin (k k' : ℕ) : cross (b k) (b k') = ‖b k‖ * ‖b k'‖ * Real.sin (ang b k' - ang b k) := by
  have e := cross_polar ‖b k‖ ‖b k'‖ (ang b k) (ang b k')
  rwa [← hb.polar_ang k, ← hb.polar_ang k'] at e

theorem sweep_nonneg {k k' : ℕ} (h : k ≤ k') : 0 ≤ ang b k' - ang b k := sub_nonneg.2 (hb.ang_mono h)

theorem sweep_lt_two_pi {k k' : ℕ} (h : k' < k + M) : ang b k' - ang b k < 2 * π := by
  have := hb.ang_strictMono h
  rw [hb.ang_add_period] at this; linarith

theorem norm_pos' (k : ℕ) : 0 < ‖b k‖ := norm_pos_iff.2 (hb.ne_zero k)

/-- An arc no longer than the radius at one of its ends subtends less than `π` (the cap fact). -/
theorem sweep_lt_pi_of_arc {k k' : ℕ} (h : k ≤ k') (hM : k' < k + M)
    (harc : arcLen b k k' ≤ ‖b k‖ ∨ arcLen b k k' ≤ ‖b k'‖) : ang b k' - ang b k < π := by
  by_contra hc; push Not at hc
  have := hb.cap_fact h hM (by linarith)
  rcases harc with h1 | h1 <;> linarith [norm_nonneg (b k), norm_nonneg (b k')]

/-- A sweep in `[0, 2π)` with positive cross product is less than `π`. -/
theorem sweep_lt_pi_of_cross {k k' : ℕ} (hM : k' < k + M) (hc : 0 < cross (b k) (b k')) :
    ang b k' - ang b k < π := by
  have hs := hb.sweep_sin k k'
  have hr := mul_pos (hb.norm_pos' k) (hb.norm_pos' k')
  have hsin : 0 < Real.sin (ang b k' - ang b k) := by
    by_contra h'; push Not at h'; nlinarith
  by_contra h'; push Not at h'
  have h2 := hb.sweep_lt_two_pi (k := k) hM
  have : 0 ≤ Real.sin (ang b k' - ang b k - π) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at this; linarith

/-- **§6, a sweep from far away.** An arc of length `≤ c` with an end at radius `≥ D > c` subtends less than `π`,
with `cos ≥ 0` and `sin ≤ c/D`. -/
theorem far_sweep {k k' : ℕ} (h : k ≤ k') (hM : k' < k + M) {c D : ℝ} (hcD : c < D)
    (hD : D ≤ ‖b k‖ ∨ D ≤ ‖b k'‖) (harc : arcLen b k k' ≤ c) :
    ang b k' - ang b k < π ∧ 0 ≤ Real.cos (ang b k' - ang b k) ∧ Real.sin (ang b k' - ang b k) ≤ c / D := by
  have hc0 : 0 ≤ c := (hb.arcLen_nonneg h).trans harc
  have hD0 : 0 < D := by linarith
  have hlt : ang b k' - ang b k < π :=
    hb.sweep_lt_pi_of_arc h hM (by rcases hD with h1 | h1 <;> [left; right] <;> linarith)
  have h0 := hb.sweep_nonneg h
  set Δ := ang b k' - ang b k
  have hsin0 : 0 ≤ Real.sin Δ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hlt.le
  have hch : ‖b k' - b k‖ ≤ c := (norm_sub_le_arcLen b h).trans harc
  have hlaw := hb.norm_sub_sq_ang (k := k) (k' := k')
  have hsc := Real.sin_sq_add_cos_sq Δ
  set r := ‖b k‖
  set s := ‖b k'‖
  have hr := hb.norm_pos' k
  have hs := hb.norm_pos' k'
  have hch2 : ‖b k' - b k‖ ^ 2 ≤ c ^ 2 := by nlinarith [norm_nonneg (b k' - b k)]
  have hcos : 0 ≤ Real.cos Δ := by
    by_contra hn; push Not at hn
    rcases hD with h1 | h1 <;> nlinarith [mul_pos hr hs]
  refine ⟨hlt, hcos, ?_⟩
  rw [le_div_iff₀ hD0]
  rcases hD with h1 | h1
  · -- `‖b k' − b k‖² = (s − r cos)² + r² sin² ≥ r² sin²`
    have : (r * Real.sin Δ) ^ 2 ≤ c ^ 2 := by nlinarith [sq_nonneg (s - r * Real.cos Δ)]
    have : r * Real.sin Δ ≤ c := by nlinarith [mul_nonneg hr.le hsin0]
    nlinarith [mul_le_mul_of_nonneg_right h1 hsin0]
  · have : (s * Real.sin Δ) ^ 2 ≤ c ^ 2 := by nlinarith [sq_nonneg (r - s * Real.cos Δ)]
    have : s * Real.sin Δ ≤ c := by nlinarith [mul_nonneg hs.le hsin0]
    nlinarith [mul_le_mul_of_nonneg_right h1 hsin0]

/-- **§6, a half-chunk sweeps at most `30°`**: chord at most `½`, and `z` at least 1 from the integer end. -/
theorem half_sweep {k k' : ℕ} (h : k ≤ k') (hM : k' < k + M) (hD : 1 ≤ ‖b k‖ ∨ 1 ≤ ‖b k'‖)
    (harc : arcLen b k k' ≤ 1 / 2) : ang b k' - ang b k ≤ π / 6 := by
  obtain ⟨hlt, hcos, hsin⟩ := hb.far_sweep h hM (by norm_num : (1 / 2 : ℝ) < 1) hD harc
  have h0 := hb.sweep_nonneg h
  set Δ := ang b k' - ang b k
  have hpi := Real.pi_pos
  have hle : Δ ≤ π / 2 := by
    by_contra hc; push Not at hc
    have := Real.cos_neg_of_pi_div_two_lt_of_lt hc (by linarith)
    linarith
  by_contra hc; push Not at hc
  have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hle hc
  rw [Real.sin_pi_div_six] at this
  linarith

/-- **§6, a 2-side sweeps at most `90°`**: `z` is outside the unit disk about the midpoint mark, the Thales circle of
the side. -/
theorem two_sweep {k k' : ℕ} (h : k ≤ k') (hM : k' < k + M) {m e : ℂ} (hk : b k = m - e) (hk' : b k' = m + e)
    (he : ‖e‖ = 1) (hm : 1 ≤ ‖m‖) (hc : 0 < cross (b k) (b k')) : ang b k' - ang b k ≤ π / 2 := by
  have hlt := hb.sweep_lt_pi_of_cross hM hc
  have hcos := hb.sweep_cos k k'
  have hdot : dot (b k) (b k') = ‖m‖ ^ 2 - ‖e‖ ^ 2 := by
    rw [hk, hk', sq_norm_eq, sq_norm_eq]; simp only [dot, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im]; ring
  have hr := mul_pos (hb.norm_pos' k) (hb.norm_pos' k')
  have h0 : 0 ≤ Real.cos (ang b k' - ang b k) := by
    by_contra hn; push Not at hn; rw [he] at hdot; nlinarith
  by_contra hn; push Not at hn
  have := Real.cos_neg_of_pi_div_two_lt_of_lt hn (by linarith [Real.pi_pos])
  linarith

omit hb in
/-- **§6, a long side sweeps less than `120°`** (plane core): the side `[0, 5/2]` seen from `(ξ, η)`, `η > 0`, at
`120°` or more (`dot ≤ 0`, `3 dot² ≥ cross²` with `dot = ξ(ξ − 5/2) + η²`, `cross = (5/2)η`) has `ξ ∈ (0, 5/2)` and
`η² ≤ 25/48`, so it is within `√(37/48) < 1` of mark 0, 1 or 2. -/
theorem long_core {ξ η : ℝ} (hη : 0 < η) (hd : ξ * (ξ - 5 / 2) + η ^ 2 ≤ 0)
    (h3 : (5 / 2 * η) ^ 2 ≤ 3 * (ξ * (ξ - 5 / 2) + η ^ 2) ^ 2) (h0 : 1 ≤ ξ ^ 2 + η ^ 2)
    (h1 : 1 ≤ (ξ - 1) ^ 2 + η ^ 2) (h2 : 1 ≤ (ξ - 2) ^ 2 + η ^ 2) : False := by
  have hP : ξ * (5 / 2 - ξ) ≤ 25 / 16 := by nlinarith [sq_nonneg (ξ - 5 / 4)]
  have hpos : η ^ 2 < ξ * (5 / 2 - ξ) := by
    rcases hd.lt_or_eq with h | h
    · linarith
    · rw [h] at h3; nlinarith
  have hη2 : η ^ 2 ≤ 25 / 48 := by
    by_contra hc; push Not at hc
    have hD : ξ * (5 / 2 - ξ) - η ^ 2 < 25 / 24 := by linarith
    have hD0 : 0 < ξ * (5 / 2 - ξ) - η ^ 2 := by linarith
    have : 3 * (ξ * (ξ - 5 / 2) + η ^ 2) ^ 2 < 3 * (25 / 24) ^ 2 := by nlinarith
    nlinarith
  have hξ0 : 0 < ξ := by nlinarith
  have hξ1 : ξ < 5 / 2 := by nlinarith
  rcases le_or_gt ξ (1 / 2) with h | h
  · nlinarith
  rcases le_or_gt ξ (3 / 2) with h' | h'
  · nlinarith
  · nlinarith

/-- **§6, a long side sweeps less than `120°`**: a single straight side `a → a + (5/2) e` (`cross > 0`) whose three
marks are at radius `≥ 1` — `a, a + e, a + 2e` (integer end first) or `a + e/2, a + 3e/2, a + 5e/2` (integer end
last) — has `cos Δ > −½` (with `Δ < π`, so `Δ < 2π/3`). -/
theorem long_sweep {k k' : ℕ} (h : k ≤ k') (hM : k' < k + M) {e : ℂ} (he : ‖e‖ = 1)
    (hk' : b k' = b k + (5 / 2 : ℝ) * e) (hc : 0 < cross (b k) (b k'))
    (hm : (1 ≤ ‖b k‖ ∧ 1 ≤ ‖b k + (1 : ℝ) * e‖ ∧ 1 ≤ ‖b k + (2 : ℝ) * e‖) ∨
      (1 ≤ ‖b k + (1 / 2 : ℝ) * e‖ ∧ 1 ≤ ‖b k + (3 / 2 : ℝ) * e‖ ∧ 1 ≤ ‖b k'‖)) :
    ang b k' - ang b k < 2 * π / 3 := by
  have hlt := hb.sweep_lt_pi_of_cross hM hc
  have h0' := hb.sweep_nonneg h
  set Δ := ang b k' - ang b k
  -- coordinates of `z = 0` in the frame of the side: `ξ = −⟨b k, e⟩`, `η = cross (b k) e`
  have he2 : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := Complex.sq_norm e; rw [he, Complex.normSq_apply] at this; nlinarith
  have hn : ∀ (t : ℝ), ‖b k + (t : ℂ) * e‖ ^ 2 = (t - -dot (b k) e) ^ 2 + cross (b k) e ^ 2 := fun t => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [dot, cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    linear_combination (t ^ 2 - (b k).re ^ 2 - (b k).im ^ 2) * he2
  have hd : dot (b k) (b k') = -dot (b k) e * (-dot (b k) e - 5 / 2) + cross (b k) e ^ 2 := by
    rw [hk']; simp only [dot, cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (-((b k).re ^ 2 + (b k).im ^ 2)) * he2
  have hx : cross (b k) (b k') = 5 / 2 * cross (b k) e := by
    rw [hk']; simp only [cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hcos := hb.sweep_cos k k'
  have hsin := hb.sweep_sin k k'
  have hr := mul_pos (hb.norm_pos' k) (hb.norm_pos' k')
  have hsc := Real.sin_sq_add_cos_sq Δ
  have hη : 0 < cross (b k) e := by rw [hx] at hc; linarith
  by_contra hcon; push Not at hcon
  have hcd : Real.cos Δ ≤ -1 / 2 := by
    have e : Real.cos (2 * π / 3) = -1 / 2 := by
      rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
    rw [← e]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hlt.le hcon
  have hd0 : dot (b k) (b k') ≤ 0 := by rw [hcos]; nlinarith
  have h3 : cross (b k) (b k') ^ 2 ≤ 3 * dot (b k) (b k') ^ 2 := by
    rw [hcos, hsin]
    have : Real.sin Δ ^ 2 ≤ 3 * Real.cos Δ ^ 2 := by nlinarith
    calc (‖b k‖ * ‖b k'‖ * Real.sin Δ) ^ 2 = (‖b k‖ * ‖b k'‖) ^ 2 * Real.sin Δ ^ 2 := by ring
      _ ≤ (‖b k‖ * ‖b k'‖) ^ 2 * (3 * Real.cos Δ ^ 2) := by gcongr
      _ = 3 * (‖b k‖ * ‖b k'‖ * Real.cos Δ) ^ 2 := by ring
  have sq1 : ∀ r : ℝ, 1 ≤ r → 1 ≤ r ^ 2 := fun r hr => by nlinarith
  rw [hd, hx] at h3
  rw [hd] at hd0
  have hk0 : b k = b k + ((0 : ℝ) : ℂ) * e := by simp
  have hk5 : b k' = b k + ((5 / 2 : ℝ) : ℂ) * e := hk'
  rcases hm with ⟨m0, m1, m2⟩ | ⟨m0, m1, m2⟩
  · rw [hk0] at m0
    have q0 := sq1 _ m0; have q1 := sq1 _ m1; have q2 := sq1 _ m2
    rw [hn] at q0 q1 q2
    exact long_core (ξ := -dot (b k) e) hη (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [hk5] at m2
    have q0 := sq1 _ m0; have q1 := sq1 _ m1; have q2 := sq1 _ m2
    rw [hn] at q0 q1 q2
    exact long_core (ξ := 5 / 2 - -dot (b k) e) hη (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)

end IdealPrime.ConvexAround
