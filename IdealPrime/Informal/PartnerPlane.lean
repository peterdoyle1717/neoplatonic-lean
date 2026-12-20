import IdealPrime.Informal.PartnerSweep

/-!
# §6, the plane cores

Each argument of §6 that happens in one normalized frame, stated with all its sign hypotheses (G1 spec
`notes/g1-specs/2026-11-06-informal-partner.md`, revision R4). The frame maps (`orient_aff_i`, `norm_aff_i`) and the
wedge lemma (`wedge_cos_i`) are copies of library lemmas of excluded modules (Spokes, UnitCorner).
-/

namespace IdealPrime.Informal

open FixedSep FixedSep.ConvexTurn
open scoped Real

/-- Copy of `Spokes.orient_aff`. -/
theorem orient_aff_i {u : ℂ} (hu : ‖u‖ = 1) (v a b c : ℂ) :
    orient (u * a + v) (u * b + v) (u * c + v) = orient a b c := by
  have h2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hu] at h2
  simp only [orient, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
  linear_combination (-((b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re))) * h2

/-- Copy of `Spokes.norm_aff`. -/
theorem norm_aff_i {u : ℂ} (hu : ‖u‖ = 1) (v a b : ℂ) : ‖(u * a + v) - (u * b + v)‖ = ‖a - b‖ := by
  rw [show u * a + v - (u * b + v) = u * (a - b) by ring, norm_mul, hu, one_mul]


/-- Copy of `UnitCorner.inner_sq_add_cross_sq`. -/
theorem inner_sq_add_cross_sq_i (A B : ℂ) :
    (A.re * B.re + A.im * B.im) ^ 2 + cross B A ^ 2 = ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  simp only [norm_sq_eq_re_im, cross]; ring

/-- Cauchy–Schwarz in the plane (copy of `UnitCorner.abs_inner_le`). -/
theorem abs_inner_le_i (A B : ℂ) : |A.re * B.re + A.im * B.im| ≤ ‖A‖ * ‖B‖ := by
  have h := inner_sq_add_cross_sq_i A B
  have h0 : 0 ≤ ‖A‖ * ‖B‖ := by positivity
  apply abs_le_of_sq_le_sq _ h0
  nlinarith [sq_nonneg (cross B A)]

/-- Copy of `UnitCorner.wedge_cos`. **Two points of a convex cone make at most its angle** (nw2920 §6): for `a, b` in the cone spanned by `A, B`
(`cross B A > 0`), `⟨A, B⟩ |a| |b| ≤ ⟨a, b⟩ |A| |B|`. -/
theorem wedge_cos_i {A B a b : ℂ} (hD : 0 < cross B A) (ha1 : 0 ≤ cross a A) (ha2 : 0 ≤ cross B a)
    (hb1 : 0 ≤ cross b A) (hb2 : 0 ≤ cross B b) :
    (A.re * B.re + A.im * B.im) * (‖a‖ * ‖b‖) ≤ (a.re * b.re + a.im * b.im) * (‖A‖ * ‖B‖) := by
  obtain ⟨D, hDd⟩ : ∃ D, D = cross B A := ⟨_, rfl⟩
  rw [← hDd] at hD
  obtain ⟨α, hαd⟩ : ∃ α, α = cross a A / D := ⟨_, rfl⟩
  obtain ⟨β, hβd⟩ : ∃ β, β = cross B a / D := ⟨_, rfl⟩
  obtain ⟨γ, hγd⟩ : ∃ γ, γ = cross b A / D := ⟨_, rfl⟩
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = cross B b / D := ⟨_, rfl⟩
  have hα : 0 ≤ α := hαd ▸ div_nonneg ha1 hD.le
  have hβ : 0 ≤ β := hβd ▸ div_nonneg ha2 hD.le
  have hγ : 0 ≤ γ := hγd ▸ div_nonneg hb1 hD.le
  have hδ : 0 ≤ δ := hδd ▸ div_nonneg hb2 hD.le
  have hDe : D = B.re * A.im - B.im * A.re := hDd
  have hD0 : D ≠ 0 := hD.ne'
  have ea : a.re = α * B.re + β * A.re ∧ a.im = α * B.im + β * A.im := by
    rw [hαd, hβd]; simp only [cross]
    constructor <;> field_simp <;> rw [hDe] <;> ring
  have eb : b.re = γ * B.re + δ * A.re ∧ b.im = γ * B.im + δ * A.im := by
    rw [hγd, hδd]; simp only [cross]
    constructor <;> field_simp <;> rw [hDe] <;> ring
  obtain ⟨P, hPd⟩ : ∃ P, P = A.re * B.re + A.im * B.im := ⟨_, rfl⟩
  rw [← hPd]
  set nA := ‖A‖
  set nB := ‖B‖
  set na := ‖a‖
  set nb := ‖b‖
  have hA2 : A.re ^ 2 + A.im ^ 2 = nA ^ 2 := (norm_sq_eq_re_im A).symm
  have hB2 : B.re ^ 2 + B.im ^ 2 = nB ^ 2 := (norm_sq_eq_re_im B).symm
  have hna : na ^ 2 = α ^ 2 * nB ^ 2 + β ^ 2 * nA ^ 2 + 2 * α * β * P := by
    rw [norm_sq_eq_re_im a, ea.1, ea.2]
    linear_combination α ^ 2 * hB2 + β ^ 2 * hA2 - 2 * α * β * hPd
  have hnb : nb ^ 2 = γ ^ 2 * nB ^ 2 + δ ^ 2 * nA ^ 2 + 2 * γ * δ * P := by
    rw [norm_sq_eq_re_im b, eb.1, eb.2]
    linear_combination γ ^ 2 * hB2 + δ ^ 2 * hA2 - 2 * γ * δ * hPd
  have hI : a.re * b.re + a.im * b.im = α * γ * nB ^ 2 + β * δ * nA ^ 2 + (α * δ + β * γ) * P := by
    rw [ea.1, ea.2, eb.1, eb.2]
    linear_combination α * γ * hB2 + β * δ * hA2 - (α * δ + β * γ) * hPd
  rw [hI]
  have hP := abs_inner_le_i A B
  rw [← hPd] at hP
  have hPn := neg_abs_le P
  have hPp := le_abs_self P
  have hnA : 0 ≤ nA := norm_nonneg _
  have hnB : 0 ≤ nB := norm_nonneg _
  have hna0 : 0 ≤ na := norm_nonneg _
  have hnb0 : 0 ≤ nb := norm_nonneg _
  set n := nA * nB with hn
  -- the coordinates along the two unit sides
  obtain ⟨u, hu⟩ : ∃ u, u = α * nB := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = β * nA := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = γ * nB := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = δ * nA := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := hu ▸ mul_nonneg hα hnB
  have hv0 : 0 ≤ v := hv ▸ mul_nonneg hβ hnA
  have hu0' : 0 ≤ u' := hu' ▸ mul_nonneg hγ hnB
  have hv0' : 0 ≤ v' := hv' ▸ mul_nonneg hδ hnA
  have huv : 0 ≤ α * β := mul_nonneg hα hβ
  have huv' : 0 ≤ γ * δ := mul_nonneg hγ hδ
  have hs1 : na ^ 2 ≤ (u + v) ^ 2 := by
    have : (u + v) ^ 2 = α ^ 2 * nB ^ 2 + β ^ 2 * nA ^ 2 + 2 * (α * β) * n := by rw [hu, hv, hn]; ring
    rw [this, hna]
    have := mul_le_mul_of_nonneg_left (hPp.trans hP) huv
    linarith
  have hs1' : nb ^ 2 ≤ (u' + v') ^ 2 := by
    have : (u' + v') ^ 2 = γ ^ 2 * nB ^ 2 + δ ^ 2 * nA ^ 2 + 2 * (γ * δ) * n := by rw [hu', hv', hn]; ring
    rw [this, hnb]
    have := mul_le_mul_of_nonneg_left (hPp.trans hP) huv'
    linarith
  have hs2 : (u - v) ^ 2 ≤ na ^ 2 := by
    have : (u - v) ^ 2 = α ^ 2 * nB ^ 2 + β ^ 2 * nA ^ 2 - 2 * (α * β) * n := by rw [hu, hv, hn]; ring
    rw [this, hna]
    have := mul_le_mul_of_nonneg_left (show -n ≤ P by linarith) huv
    linarith
  have hs2' : (u' - v') ^ 2 ≤ nb ^ 2 := by
    have : (u' - v') ^ 2 = γ ^ 2 * nB ^ 2 + δ ^ 2 * nA ^ 2 - 2 * (γ * δ) * n := by rw [hu', hv', hn]; ring
    rw [this, hnb]
    have := mul_le_mul_of_nonneg_left (show -n ≤ P by linarith) huv'
    linarith
  have h1 : na ≤ u + v := abs_le_of_sq_le_sq' hs1 (by linarith) |>.2
  have h1' : nb ≤ u' + v' := abs_le_of_sq_le_sq' hs1' (by linarith) |>.2
  have h2 := abs_le_of_sq_le_sq' hs2 hna0
  have h2' := abs_le_of_sq_le_sq' hs2' hnb0
  have X1 : 0 ≤ (u + v) * (u' + v') - na * nb := by
    have := mul_le_mul h1 h1' hnb0 (by linarith); linarith
  have X2 : 0 ≤ (u - v) * (u' - v') + na * nb := by
    have : |(u - v) * (u' - v')| ≤ na * nb := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 h2) (abs_le.2 h2') (abs_nonneg _) hna0
    linarith [neg_abs_le ((u - v) * (u' - v'))]
  have e : (α * γ * nB ^ 2 + β * δ * nA ^ 2 + (α * δ + β * γ) * P) * n - P * (na * nb) =
      ((u + v) * (u' + v') - na * nb) * ((n + P) / 2) + ((u - v) * (u' - v') + na * nb) * ((n - P) / 2) := by
    rw [hu, hv, hu', hv', hn]; ring
  have : 0 ≤ (α * γ * nB ^ 2 + β * δ * nA ^ 2 + (α * δ + β * γ) * P) * n - P * (na * nb) := by
    rw [e]
    exact add_nonneg (mul_nonneg X1 (by linarith)) (mul_nonneg X2 (by linarith))
  linarith


/-! ## Own mark at position 2 -/

/-- **§6, own mark at position 2, a half-chunk next** (plane core, Figure 11a): the own long side `[0, 5/2]`, `z`
above it at `|z − l| = s/2`, `|z| = 2s` (6.1), `1 < s`, `s² ≤ 8/5`; the half-chunk `l → p₁ = l + w`, `|w| ≤ ½`, `w`
above the line, `z` on the inner side of the chord. Then `|z − p₁|² ≤ s²/4 + c² + c(5 − 3s²)/2 < 1`. -/
theorem pos_two_half_core {z w : ℂ} {s : ℝ} (hzl : ‖z - 5 / 2‖ = s / 2) (hzk : ‖z‖ = 2 * s) (hs1 : 1 < s)
    (hs8 : s ^ 2 ≤ 8 / 5) (hz : 0 < z.im) (hw : ‖w‖ ≤ 1 / 2) (hwi : 0 ≤ w.im) (hcr : 0 ≤ cross w (z - 5 / 2)) :
    ‖z - (5 / 2 + w)‖ ^ 2 < 1 := by
  set c := ‖w‖
  have hc0 : 0 ≤ c := norm_nonneg w
  have hc2 : c ^ 2 = w.re ^ 2 + w.im ^ 2 := norm_sq_eq_re_im w
  have hv2 : ‖z - 5 / 2‖ ^ 2 = (z.re - 5 / 2) ^ 2 + z.im ^ 2 := by
    rw [norm_sq_eq_re_im]; simp
  have hz2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := norm_sq_eq_re_im z
  rw [hzl] at hv2
  rw [hzk] at hz2
  -- `Re (z − l) = (3s² − 5)/4`
  have hv1 : z.re - 5 / 2 = (3 * s ^ 2 - 5) / 4 := by nlinarith
  have hcr' : 0 ≤ w.re * z.im - w.im * (z.re - 5 / 2) := by
    simp only [cross, Complex.sub_re, Complex.sub_im] at hcr; norm_num at hcr; linarith
  -- `⟨v, w⟩ ≥ c · Re v` (the text's `cos(φ + ψ) ≤ cos φ`)
  have hdot : c * (z.re - 5 / 2) ≤ (z.re - 5 / 2) * w.re + z.im * w.im := by
    rcases (show 0 ≤ c + w.re by nlinarith [abs_le.1 (show |w.re| ≤ c from by
        rw [← Real.sqrt_sq hc0, hc2]; exact Real.abs_le_sqrt (by nlinarith))]).lt_or_eq with h | h
    · have key : 0 ≤ (c + w.re) * ((z.re - 5 / 2) * w.re + z.im * w.im - c * (z.re - 5 / 2)) := by
        have : (c + w.re) * ((z.re - 5 / 2) * w.re + z.im * w.im - c * (z.re - 5 / 2)) =
            w.im * (z.im * c + (w.re * z.im - w.im * (z.re - 5 / 2))) := by linear_combination (-(z.re - 5 / 2)) * hc2
        rw [this]; exact mul_nonneg hwi (by nlinarith)
      linarith [(mul_nonneg_iff_of_pos_left h).1 key]
    · have hwr : w.re = -c := by linarith
      have hwi0 : w.im = 0 := by nlinarith
      rw [hwi0, hwr] at hcr'
      have : c = 0 := by nlinarith
      rw [hwi0, hwr, this]; simp
  have h52 : (5 / 2 : ℂ).re = 5 / 2 ∧ (5 / 2 : ℂ).im = 0 := by constructor <;> norm_num
  have hexp : ‖z - (5 / 2 + w)‖ ^ 2 = s ^ 2 / 4 + c ^ 2 - 2 * ((z.re - 5 / 2) * w.re + z.im * w.im) := by
    rw [norm_sq_eq_re_im]; simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, h52.1, h52.2]
    linear_combination (-1 : ℝ) * hv2 - hc2
  rw [hexp]
  have hcc : c ^ 2 ≤ c / 2 := by nlinarith
  have hf : s ^ 2 / 4 + c ^ 2 - 2 * (c * (z.re - 5 / 2)) < 1 := by rw [hv1]; nlinarith
  linarith

/-- **§6, own mark at position 2, a second long side next** (plane core, Figure 11b): the wedge at `l` between the
long sides `l k` and `l r` (`|k − l| = |r − l| = 5/2`, `|r − k| ≤ 1`, so `cos ω ≥ 23/25`), `z, z'` in it at distances
`s/2`, `s'/2`, `1 ≤ s' ≤ s`. Then `|z − z'|² ≤ (s² + s'² − (46/25) s s')/4 < s²/4`. -/
theorem pos_two_long_core {k l r z z' : ℂ} {s s' : ℝ} (hkl : ‖k - l‖ = 5 / 2) (hrl : ‖r - l‖ = 5 / 2)
    (hrk : ‖r - k‖ ≤ 1) (hrk0 : r ≠ k) (hD0 : 0 ≤ orient k l r) (hz1 : 0 ≤ orient k l z) (hz2 : 0 ≤ orient l r z)
    (hz1' : 0 ≤ orient k l z') (hz2' : 0 ≤ orient l r z') (hz : ‖z - l‖ = s / 2) (hz' : ‖z' - l‖ = s' / 2)
    (hs' : 1 ≤ s') (hss : s' ≤ s) : ‖z - z'‖ ^ 2 < s ^ 2 / 4 := by
  have ec : ∀ a b c : ℂ, orient a b c = cross (c - b) (a - b) := fun a b c => by
    simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring
  have ec2 : ∀ a b c : ℂ, orient a b c = cross (b - a) (c - a) := fun a b c => rfl
  -- the corner at `l` is strict: collinear would put `r` at `k` or `5` away from it
  have hD : 0 < orient k l r := by
    rcases hD0.lt_or_eq with h | h
    · exact h
    exfalso
    have hcyc : orient l r k = orient k l r := by
      unfold orient; simp only [Complex.sub_re, Complex.sub_im]; ring
    have hc : cross (r - l) (k - l) = 0 := by
      rw [← ec2 l r k, hcyc, ← h]
    have hlg := lagrange (r - l) (k - l)
    rw [hc, hrl, hkl] at hlg
    have hd2 : dot (r - l) (k - l) = 25 / 4 ∨ dot (r - l) (k - l) = -25 / 4 := by
      have : (dot (r - l) (k - l) - 25 / 4) * (dot (r - l) (k - l) + 25 / 4) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    have hrk2 : ‖r - k‖ ^ 2 = 25 / 2 - 2 * dot (r - l) (k - l) := by
      have h1 := norm_sq_eq_re_im (r - l); have h2 := norm_sq_eq_re_im (k - l)
      rw [hrl] at h1; rw [hkl] at h2
      rw [norm_sq_eq_re_im]; simp only [dot, Complex.sub_re, Complex.sub_im] at h1 h2 ⊢; nlinarith
    rcases hd2 with h | h
    · rw [h] at hrk2
      have : ‖r - k‖ = 0 := by nlinarith [norm_nonneg (r - k)]
      exact hrk0 (sub_eq_zero.1 (norm_eq_zero.1 this))
    · rw [h] at hrk2
      have : ‖r - k‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (r - k)]
      linarith
  clear hD0 hrk0
  have hw := wedge_cos_i (A := k - l) (B := r - l) (a := z - l) (b := z' - l)
    (by rw [← ec2 l r k, show orient l r k = orient k l r by unfold orient; simp only [Complex.sub_re, Complex.sub_im]; ring]; exact hD)
    (by rw [← ec]; exact hz1) (by rw [← ec2]; exact hz2) (by rw [← ec]; exact hz1') (by rw [← ec2]; exact hz2')
  rw [hkl, hrl, hz, hz'] at hw
  have hP : (k - l).re * (r - l).re + (k - l).im * (r - l).im ≥ 23 / 4 := by
    have h1 := norm_sq_eq_re_im (k - l)
    have h2 := norm_sq_eq_re_im (r - l)
    have h3 := norm_sq_eq_re_im (r - k)
    rw [hkl] at h1; rw [hrl] at h2
    have : ‖r - k‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (r - k)]
    simp only [Complex.sub_re, Complex.sub_im] at h1 h2 h3 ⊢
    nlinarith
  have hs0 : 0 < s := by linarith
  have hab : (23 / 25) * (s / 2 * (s' / 2)) ≤ (z - l).re * (z' - l).re + (z - l).im * (z' - l).im := by
    have hss0 : 0 ≤ s / 2 * (s' / 2) := by positivity
    nlinarith
  have hexp : ‖z - z'‖ ^ 2 = s ^ 2 / 4 + s' ^ 2 / 4 - 2 * ((z - l).re * (z' - l).re + (z - l).im * (z' - l).im) := by
    have h1 := norm_sq_eq_re_im (z - l)
    have h2 := norm_sq_eq_re_im (z' - l)
    have h3 := norm_sq_eq_re_im (z - z')
    rw [hz] at h1; rw [hz'] at h2
    clear hw hab hP hz1 hz2 hz1' hz2' hD ec ec2 hkl hrl hrk
    simp only [Complex.sub_re, Complex.sub_im] at h1 h2 h3 ⊢
    linear_combination h3 - h1 - h2
  rw [hexp]
  nlinarith

/-! ## Own mark at position 1 -/

/-- **§6, own mark at position 1: the own side seen at `150°` or more** (plane core): the side `[0, 5/2]` seen from
`(ξ, η)`, `η > 0`, with `dot ≤ 0` and `3 cross² ≤ dot²` (`dot = ξ(ξ − 5/2) + η²`, `cross = (5/2)η`): `0 < ξ < 5/2`
and `η < .335` (`η ≤ (5/4) tan 15°`). -/
theorem own_view_core {ξ η : ℝ} (hη : 0 < η) (hd : ξ * (ξ - 5 / 2) + η ^ 2 ≤ 0)
    (h3 : 3 * (5 / 2 * η) ^ 2 ≤ (ξ * (ξ - 5 / 2) + η ^ 2) ^ 2) : 0 < ξ ∧ ξ < 5 / 2 ∧ η < 67 / 200 := by
  have hP : ξ * (5 / 2 - ξ) ≤ 25 / 16 := by nlinarith [sq_nonneg (ξ - 5 / 4)]
  have hpos : η ^ 2 < ξ * (5 / 2 - ξ) := by
    rcases hd.lt_or_eq with h | h
    · linarith
    · rw [h] at h3; nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  by_contra hc; push Not at hc
  have hη2 : (67 / 200) ^ 2 ≤ η ^ 2 := by nlinarith
  have hD : ξ * (5 / 2 - ξ) - η ^ 2 ≤ 25 / 16 - (67 / 200) ^ 2 := by linarith
  have hD0 : 0 < ξ * (5 / 2 - ξ) - η ^ 2 := by linarith
  have : (ξ * (ξ - 5 / 2) + η ^ 2) ^ 2 ≤ (25 / 16 - (67 / 200) ^ 2) ^ 2 := by nlinarith
  nlinarith

/-- **§6, own mark at position 1**: with `|z − 2| ≥ 1` (mark 2 of the own side is not own), `Re z < 17/16`. -/
theorem own_left_core {ξ η : ℝ} (hξ : ξ < 5 / 2) (hη : η < 67 / 200) (hη0 : 0 < η)
    (h2 : 1 ≤ (ξ - 2) ^ 2 + η ^ 2) : ξ < 17 / 16 := by
  by_contra hc; push Not at hc
  nlinarith

/-- **§6, own mark at position 1, the first mark after `l`** (plane core): `v = z_J − l` with `|v| = s/2`, `s ≥ 1`,
`J` on the closed inner side; `w = p₁ − l` above the line, `|w| ≤ ½`, `z_J` on the closed inner side of the chord
`l p₁`, and `z`, strictly above the side; `L(J, p₁)² ≥ q`, i.e. `q s² ≤ |v − w|²`. Then `c cos ψ ≥ c cos(φ + ψ) ≥ (q − ¼)s − 1/(4s) ≥
q − ½ ≥ 1/8`, i.e. `Re w ≥ 1/8`. -/
theorem first_mark_core {v w u : ℂ} {s q : ℝ} (hv : ‖v‖ = s / 2) (hvi : 0 ≤ v.im) (hwi : 0 ≤ w.im)
    (hw : ‖w‖ ≤ 1 / 2) (hcr : 0 ≤ cross w v) (hzw : 0 ≤ cross w u) (hui : 0 < u.im) (hs : 1 ≤ s) (hq : 5 / 8 < q)
    (hL : q * s ^ 2 ≤ ‖v - w‖ ^ 2) : 1 / 8 ≤ w.re := by
  set r := ‖v‖
  have hr0 : 0 < r := by rw [hv]; linarith
  have hr2 : r ^ 2 = v.re ^ 2 + v.im ^ 2 := norm_sq_eq_re_im v
  have hc2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := norm_sq_eq_re_im w
  have hvw : ‖v - w‖ ^ 2 = r ^ 2 + ‖w‖ ^ 2 - 2 * (v.re * w.re + v.im * w.im) := by
    rw [norm_sq_eq_re_im]; simp only [Complex.sub_re, Complex.sub_im]; nlinarith
  simp only [cross] at hcr hzw
  -- `(|v| + Re v) Re w + Im v Im w ≥ 0`
  have hX : 0 ≤ (r + v.re) * w.re + v.im * w.im := by
    have hrv : v.re ≤ r := by nlinarith
    rcases hrv.lt_or_eq with h | h
    · have key : (r - v.re) * ((r + v.re) * w.re + v.im * w.im) =
          v.im * (w.re * v.im - w.im * v.re) + r * v.im * w.im := by linear_combination w.re * hr2
      have : 0 ≤ (r - v.re) * ((r + v.re) * w.re + v.im * w.im) := by rw [key]; positivity
      exact (mul_nonneg_iff_of_pos_left (by linarith)).1 this
    · have hvi0 : v.im = 0 := by nlinarith
      rw [hvi0, h] at hcr
      have hwi0 : w.im = 0 := by nlinarith
      rw [hwi0] at hzw
      have : 0 ≤ w.re := by nlinarith
      rw [hvi0]; nlinarith
  rw [hvw, hv] at hL
  rw [hv] at hX
  have hcc : ‖w‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg w]
  -- `s Re w ≥ (q − ¼) s² − ¼ ≥ s/8`
  have h1 : (q - 1 / 4) * s ^ 2 - 1 / 4 ≤ s * w.re := by nlinarith
  have h2 : s / 8 ≤ (q - 1 / 4) * s ^ 2 - 1 / 4 := by nlinarith
  nlinarith

theorem sqrt_bounds : (1732 / 1000 : ℝ) ≤ √3 ∧ √3 ≤ 17321 / 10000 ∧ √15 ≤ 3873 / 1000 := by
  have r3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have r15 := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 15]

/-- `25 cos (θ₁ + π/6) > 2√15 sin (θ₁ + π/6)` when `sin θ₁ ≤ 16/25`, `cos θ₁ ≥ .7683` (the text's `α₁ + s₁ < π/3`). -/
theorem chunk_ineq {S C : ℝ} (hs1 : S ≤ 16 / 25) (_hS0 : 0 ≤ S) (hC0 : 0 ≤ C) (hC : 7683 / 10000 ≤ C) :
    (√15 / 8) * (S * (√3 / 2) + C * (1 / 2)) < (25 / 16) * (C * (√3 / 2) - S * (1 / 2)) := by
  obtain ⟨r3a, r3b, r15b⟩ := sqrt_bounds
  have k1 : 1111 / 1000 ≤ 25 * √3 / 32 - √15 / 16 := by linarith
  have k2 : √3 * √15 ≤ 67085 / 10000 := by
    have := mul_le_mul r3b r15b (Real.sqrt_nonneg 15) (by norm_num); linarith
  have k3 : 0 ≤ √3 * √15 := by positivity
  have m1 : 7683 / 10000 * (1111 / 1000) ≤ C * (25 * √3 / 32 - √15 / 16) :=
    mul_le_mul hC k1 (by norm_num) hC0
  have m2 : S * (25 / 32 + √3 * √15 / 16) ≤ 16 / 25 * (25 / 32 + 67085 / 10000 / 16) :=
    mul_le_mul hs1 (by linarith) (by positivity) (by norm_num)
  have e : (25 / 16) * (C * (√3 / 2) - S * (1 / 2)) - (√15 / 8) * (S * (√3 / 2) + C * (1 / 2)) =
      C * (25 * √3 / 32 - √15 / 16) - S * (25 / 32 + √3 * √15 / 16) := by ring
  linarith

/-- **§6, own mark at position 1, the three chunks** (plane core, Figure 12): `A = p₁ − z` with `Re A ≥ 25/16` and
`Im A ≤ √15/8` (here `Im A ≤ w₂`, `64 w₂² ≤ 15`), `B = k − z` a positive multiple of `A · cis (θ₁ + θ₂)` where the
first chunk sweeps `θ₁ ≤ π/2` with `sin θ₁ ≤ 16/25` (seen from more than `25/16`) and the other two `θ₂ ≤ 2π/3`.
Then `B` is not in the open third quadrant: the three chunks cannot carry the direction from `p₁` round to `k`.
(The text's `α₁ + s₁ < π/3`, with `α₁ = arctan (2√15/25)`, `s₁ = arcsin (16/25)`, is the inequality
`25 cos (θ₁ + π/6) > 2√15 sin (θ₁ + π/6)` used below.) -/
theorem three_chunks_core {A B : ℂ} {lam θ₁ θ₂ w₂ : ℝ} (hB : B = (lam : ℂ) * (A * cis (θ₁ + θ₂))) (hlam : 0 < lam)
    (h1 : 0 ≤ θ₁) (h1' : θ₁ ≤ π / 2) (hs1 : Real.sin θ₁ ≤ 16 / 25) (h2 : 0 ≤ θ₂) (h2' : θ₂ ≤ 2 * π / 3)
    (ha : 25 / 16 ≤ A.re) (hb : A.im ≤ w₂) (hw2 : 0 ≤ w₂) (hw2' : 64 * w₂ ^ 2 ≤ 15) : ¬(B.re < 0 ∧ B.im < 0) := by
  rintro ⟨hre, him⟩
  have hpi := Real.pi_pos
  obtain ⟨θ, hθd⟩ : ∃ θ, θ = θ₁ + θ₂ := ⟨_, rfl⟩
  rw [← hθd] at hB
  have hBre : B.re = lam * (A.re * Real.cos θ - A.im * Real.sin θ) := by
    rw [hB]; simp [cis, Complex.mul_re, Complex.mul_im]
  have hBim : B.im = lam * (A.re * Real.sin θ + A.im * Real.cos θ) := by
    rw [hB]; simp [cis, Complex.mul_re, Complex.mul_im]
  rw [hBre] at hre
  rw [hBim] at him
  clear hBre hBim hB
  have hre' : A.re * Real.cos θ - A.im * Real.sin θ < 0 := by
    by_contra h; push Not at h; nlinarith
  have him' : A.re * Real.sin θ + A.im * Real.cos θ < 0 := by
    by_contra h; push Not at h; nlinarith
  have hS0 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith)
  have hC0 : 0 ≤ Real.cos θ₁ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1'⟩
  have hSC := Real.sin_sq_add_cos_sq θ₁
  have hC : 7683 / 10000 ≤ Real.cos θ₁ := by nlinarith
  rcases le_or_gt θ (π / 2) with hθ | hθ
  · have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ⟩
    rcases le_or_gt 0 A.im with hb0 | hb0
    · nlinarith
    · nlinarith
  · -- `θ = π/2 + θ'`, `0 < θ' ≤ θ₁ + π/6 < π/2`
    obtain ⟨θ', hθ'd⟩ : ∃ θ', θ' = θ - π / 2 := ⟨_, rfl⟩
    have hθ1 : θ₁ < π / 3 := by
      by_contra hc; push Not at hc
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1' hc
      rw [Real.sin_pi_div_three] at this
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    have hθ' : θ' ≤ θ₁ + π / 6 := by linarith
    have hθ'0 : 0 < θ' := by linarith
    have es : Real.sin θ = Real.cos θ' := by
      rw [show θ = θ' + π / 2 by linarith, Real.sin_add_pi_div_two]
    have ec : Real.cos θ = -Real.sin θ' := by
      rw [show θ = θ' + π / 2 by linarith, Real.cos_add_pi_div_two]
    rw [es, ec] at him'
    have hcos' : Real.cos (θ₁ + π / 6) ≤ Real.cos θ' :=
      Real.cos_le_cos_of_nonneg_of_le_pi hθ'0.le (by linarith) hθ'
    have hsin' : Real.sin θ' ≤ Real.sin (θ₁ + π / 6) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hθ'
    have hsin0 : 0 ≤ Real.sin θ' := Real.sin_nonneg_of_nonneg_of_le_pi hθ'0.le (by linarith)
    have hcos0 : 0 ≤ Real.cos (θ₁ + π / 6) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six] at hcos' hcos0
    rw [Real.sin_add, Real.cos_pi_div_six, Real.sin_pi_div_six] at hsin'
    have r3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have r15 := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
    obtain ⟨r3a, r3b, r15b⟩ := sqrt_bounds
    have hw2b : w₂ ≤ √15 / 8 := by
      have : 8 * w₂ ≤ √15 := by
        rw [← Real.sqrt_sq (show 0 ≤ 8 * w₂ by positivity)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith
    -- `25 cos (θ₁ + π/6) − 2√15 sin (θ₁ + π/6) > 0`
    have hE := chunk_ineq hs1 hS0 hC0 hC
    rcases le_or_gt A.im 0 with hb0 | hb0
    · have hcθ : 0 ≤ Real.cos θ' := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have t1 : 0 ≤ A.re * Real.cos θ' := mul_nonneg (by linarith) hcθ
      have t2 : 0 ≤ A.im * -Real.sin θ' := mul_nonneg_of_nonpos_of_nonpos hb0 (neg_nonpos.2 hsin0)
      linarith
    · have hcθ : 0 ≤ Real.cos θ' := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have t1 : (25 / 16) * Real.cos θ' ≤ A.re * Real.cos θ' := mul_le_mul_of_nonneg_right ha hcθ
      have t2 : A.im * Real.sin θ' ≤ (√15 / 8) * Real.sin θ' :=
        mul_le_mul_of_nonneg_right (hb.trans hw2b) hsin0
      have t3 : (√15 / 8) * Real.sin θ' ≤ (√15 / 8) * (Real.sin θ₁ * (√3 / 2) + Real.cos θ₁ * (1 / 2)) :=
        mul_le_mul_of_nonneg_left hsin' (by positivity)
      have t4 : (25 / 16) * (Real.cos θ₁ * (√3 / 2) - Real.sin θ₁ * (1 / 2)) ≤ (25 / 16) * Real.cos θ' := by
        linarith
      linarith

/-! ## The extra pieces at the kite (chart at `x`, `k = 1`, `l = −1`, `z = it`) -/

theorem it_re (t : ℝ) : ((t : ℂ) * Complex.I).re = 0 := by simp
theorem it_im (t : ℝ) : ((t : ℂ) * Complex.I).im = t := by simp

/-- **§6, a second 2-side next to the own side** (plane core, Figure 13c): from `k = 1` to `n = 1 + 2e`, `|n − l| ≤ 2`
(so `cos φ ≤ −½`), `z = it` strictly inside (below the side line): `P(t) = |z − c|² − 1 < 0` for the midpoint
`c = 1 + e` (`P(t) < (1 + 2 cos φ)(1 + t²) ≤ 0`; the text's convexity of `P`). -/
theorem two_next_core {e : ℂ} {t : ℝ} (ht : 0 < t) (he : ‖e‖ = 1) (hn : ‖1 + 2 * e - -1‖ ≤ 2)
    (ho : 0 < orient 1 (1 + 2 * e) ((t : ℂ) * Complex.I)) : ‖(t : ℂ) * Complex.I - (1 + e)‖ < 1 := by
  have he2 : e.re ^ 2 + e.im ^ 2 = 1 := by rw [← norm_sq_eq_re_im, he]; norm_num
  have hn2 : ‖1 + 2 * e - -1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 + 2 * e - -1)]
  rw [norm_sq_eq_re_im] at hn2
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.one_re, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.one_im] at hn2
  norm_num at hn2
  have ha : e.re ≤ -1 / 2 := by nlinarith
  simp only [orient, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at ho
  norm_num at ho
  have hbat : 0 < e.re * t + e.im := by linarith
  have hP : ‖(t : ℂ) * Complex.I - (1 + e)‖ ^ 2 < 1 := by
    rw [norm_sq_eq_re_im]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.one_im,
      it_re, it_im]
    nlinarith [mul_pos ht hbat, mul_nonneg (sq_nonneg t) (show 0 ≤ -(1 + 2 * e.re) by linarith)]
  nlinarith [norm_nonneg ((t : ℂ) * Complex.I - (1 + e))]

/-- **§6, a second 2-side not next to the own side** (plane core): ends `p = 1 + u`, `p' = −1 + u'`, `|u|, |u'| ≤ 1`,
above the own line, `Re p > 0 > Re p'`, `z = it` strictly below the side: `t < Im p + Im p' = 2 Im c` and
`|z − c|² = |c|² − t(2 Im c − t) < 1` for the midpoint `c`. -/
theorem two_far_core {p p' : ℂ} {t : ℝ} (ht : 0 < t) (hu : ‖p - 1‖ ≤ 1) (hu' : ‖p' - -1‖ ≤ 1) (hpi : 0 ≤ p.im)
    (hpi' : 0 ≤ p'.im) (hpr : 0 < p.re) (hpr' : p'.re < 0) (ho : 0 < orient p p' ((t : ℂ) * Complex.I)) :
    ‖(t : ℂ) * Complex.I - (p + p') / 2‖ < 1 := by
  simp only [orient, Complex.sub_re, Complex.sub_im, it_re, it_im] at ho
  have ht2 : t < p.im + p'.im := by nlinarith
  have hc : ‖(p - 1) + (p' - -1)‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have hc2 : ‖(p - 1) + (p' - -1)‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg ((p - 1) + (p' - -1))]
  rw [norm_sq_eq_re_im] at hc2
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.neg_re, Complex.sub_im, Complex.add_im,
    Complex.one_im, Complex.neg_im] at hc2
  have hP : ‖(t : ℂ) * Complex.I - (p + p') / 2‖ ^ 2 < 1 := by
    rw [norm_sq_eq_re_im]
    simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re,
      Complex.add_im, it_re, it_im]
    nlinarith
  nlinarith [norm_nonneg ((t : ℂ) * Complex.I - (p + p') / 2)]

/-- **§6, a long side next to the own side** (plane core): from `k = 1` in direction `d`, to `r = 1 + (5/2)d` with
`|r − l| ≤ 3/2` (so `cos τ ≤ −4/5`); with `3t² ≤ 1`, `|z − V₁|² = 2 + 2 cos τ − 2t sin τ + t² ≤ 2/5 + 1/3 < 1`. -/
theorem long_next_core {d : ℂ} {t : ℝ} (ht : 0 < t) (ht3 : 3 * t ^ 2 ≤ 1) (hd : ‖d‖ = 1) (hdi : 0 ≤ d.im)
    (hr : ‖1 + (5 / 2 : ℂ) * d - -1‖ ≤ 3 / 2) : ‖(t : ℂ) * Complex.I - (1 + d)‖ < 1 := by
  have hd2 : d.re ^ 2 + d.im ^ 2 = 1 := by rw [← norm_sq_eq_re_im, hd]; norm_num
  have hr2 : ‖1 + (5 / 2 : ℂ) * d - -1‖ ^ 2 ≤ 9 / 4 := by nlinarith [norm_nonneg (1 + (5 / 2 : ℂ) * d - -1)]
  rw [norm_sq_eq_re_im] at hr2
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.one_re, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.one_im] at hr2
  norm_num at hr2
  have ha : d.re ≤ -4 / 5 := by nlinarith
  have hP : ‖(t : ℂ) * Complex.I - (1 + d)‖ ^ 2 < 1 := by
    rw [norm_sq_eq_re_im]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.one_im,
      it_re, it_im]
    nlinarith
  nlinarith [norm_nonneg ((t : ℂ) * Complex.I - (1 + d))]

/-- **§6, a long side not next to the own side** (plane core): `k → p` a unit chunk, `p → r` long, `r → l` a
half-chunk, so `p ∈ D(1, 1)`, `r ∈ D(−1, ½)`; the marks `V₁ = .6p + .4r`, `V₂ = .2p + .8r` have `Im V₁ ≤ .8`,
`Im V₂ ≤ .6`, and `t < .6`, so `|Re V₁| > .6`, `|Re V₂| > .8`; `Re V₂ ≤ 0` gives `Re V₂ < −.8`, then `Re V₁ < −.6`,
against `Re p > 0`, `Re r ≥ −3/2`. -/
theorem long_far_core {p r : ℂ} {t : ℝ} (ht : 0 < t) (ht6 : t < 3 / 5) (hp : ‖p - 1‖ ≤ 1) (hr : ‖r - -1‖ ≤ 1 / 2)
    (hpi : 0 ≤ p.im) (hri : 0 ≤ r.im) (hrp : ‖r - p‖ = 5 / 2) (hpr : 0 < p.re)
    (h1 : 1 ≤ ‖(t : ℂ) * Complex.I - (p + (2 / 5 : ℝ) * (r - p))‖)
    (h2 : 1 ≤ ‖(t : ℂ) * Complex.I - (p + (4 / 5 : ℝ) * (r - p))‖) : False := by
  have hp2 : ‖p - 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (p - 1)]
  have hr2 : ‖r - -1‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg (r - -1)]
  have hrp2 : ‖r - p‖ ^ 2 = 25 / 4 := by rw [hrp]; norm_num
  have q1 : 1 ≤ ‖(t : ℂ) * Complex.I - (p + (2 / 5 : ℝ) * (r - p))‖ ^ 2 := by nlinarith
  have q2 : 1 ≤ ‖(t : ℂ) * Complex.I - (p + (4 / 5 : ℝ) * (r - p))‖ ^ 2 := by nlinarith
  rw [norm_sq_eq_re_im] at hp2 hr2 hrp2 q1 q2
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.neg_re, Complex.sub_im, Complex.add_im,
    Complex.one_im, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hp2 hr2 hrp2 q1 q2
  norm_num at hp2 hr2 q1 q2
  clear h1 h2 hp hr hrp
  set a := p.re with ha_
  set b := p.im with hb_
  set c := r.re with hc_
  set d := r.im with hd_
  clear_value a b c d
  clear ha_ hb_ hc_ hd_
  have hb1 : b ≤ 1 := (abs_le_of_sq_le_sq' (show b ^ 2 ≤ 1 ^ 2 by nlinarith) (by norm_num)).2
  have hd1 : d ≤ 1 / 2 := (abs_le_of_sq_le_sq' (show d ^ 2 ≤ (1 / 2) ^ 2 by nlinarith) (by norm_num)).2
  have hc12 := abs_le_of_sq_le_sq' (show (c + 1) ^ 2 ≤ (1 / 2) ^ 2 by nlinarith) (by norm_num)
  have ha2 := (abs_le_of_sq_le_sq' (show (a - 1) ^ 2 ≤ 1 ^ 2 by nlinarith) (by norm_num)).2
  -- `V₂`
  have hY2 : (t - (b + 4 / 5 * (d - b))) ^ 2 < (3 / 5) ^ 2 := by
    exact sq_lt_sq' (by linarith) (by linarith)
  have e2 : (-(4 / 5 * (c - a)) + -a) ^ 2 = (a + 4 / 5 * (c - a)) ^ 2 := by ring
  have e1 : (-(2 / 5 * (c - a)) + -a) ^ 2 = (a + 2 / 5 * (c - a)) ^ 2 := by ring
  have hX2 : (4 / 5) ^ 2 < (a + 4 / 5 * (c - a)) ^ 2 := by linarith
  have hV2 : a + 4 / 5 * (c - a) < -4 / 5 := by
    by_contra h; push Not at h
    have h0 : a + 4 / 5 * (c - a) ≤ 0 := by linarith
    have hm := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a + 4 / 5 * (c - a) + 4 / 5 by linarith) h0
    have ex : (a + 4 / 5 * (c - a) + 4 / 5) * (a + 4 / 5 * (c - a)) =
        (a + 4 / 5 * (c - a)) ^ 2 + 4 / 5 * (a + 4 / 5 * (c - a)) := by ring
    linarith
  have hY1 : (t - (b + 2 / 5 * (d - b))) ^ 2 < (4 / 5) ^ 2 := by
    exact sq_lt_sq' (by linarith) (by linarith)
  have hX1 : (3 / 5) ^ 2 < (a + 2 / 5 * (c - a)) ^ 2 := by linarith
  -- `|V₁ − V₂| = 1`: `Re V₁ ≤ Re V₂ + 1 < 1/5`, so `Re V₁ < −3/5`
  have hdx := (abs_le_of_sq_le_sq' (show (2 / 5 * (c - a)) ^ 2 ≤ 1 ^ 2 by nlinarith) (by norm_num)).1
  have hV1 : a + 2 / 5 * (c - a) < -3 / 5 := by
    have h15 : a + 2 / 5 * (c - a) < 1 / 5 := by linarith
    by_contra h; push Not at h
    have hm := mul_nonneg (show 0 ≤ a + 2 / 5 * (c - a) + 3 / 5 by linarith)
      (show 0 ≤ 1 / 5 - (a + 2 / 5 * (c - a)) by linarith)
    have ex : (a + 2 / 5 * (c - a) + 3 / 5) * (1 / 5 - (a + 2 / 5 * (c - a))) =
        -(a + 2 / 5 * (c - a)) ^ 2 - 2 / 5 * (a + 2 / 5 * (c - a)) + 3 / 25 := by ring
    linarith
  linarith

/-! ## Charts: the cores in the chart at `x`, in either orientation -/

theorem orient_conj (a b c : ℂ) : orient (starRingEnd ℂ a) (starRingEnd ℂ b) (starRingEnd ℂ c) = orient b a c := by
  simp only [orient, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]; ring

/-- A rotation taking `B − A` to the positive real axis. -/
theorem exists_rot {A B : ℂ} (h : A ≠ B) : ∃ u : ℂ, ‖u‖ = 1 ∧ u * (B - A) = (‖B - A‖ : ℂ) := by
  have hn : ‖B - A‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm)
  refine ⟨starRingEnd ℂ (B - A) / (‖B - A‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hn]
  · rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : (‖B - A‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp; push_cast; ring

/-- The frame `w ↦ u (w − A)`. -/
theorem frame_orient {u : ℂ} (hu : ‖u‖ = 1) (A a b c : ℂ) :
    orient (u * (a - A)) (u * (b - A)) (u * (c - A)) = orient a b c := by
  have := orient_aff_i hu (-(u * A)) a b c
  rwa [show u * a + -(u * A) = u * (a - A) by ring, show u * b + -(u * A) = u * (b - A) by ring,
    show u * c + -(u * A) = u * (c - A) by ring] at this

theorem frame_norm {u : ℂ} (hu : ‖u‖ = 1) (A a b : ℂ) : ‖u * (a - A) - u * (b - A)‖ = ‖a - b‖ := by
  rw [show u * (a - A) - u * (b - A) = u * (a - b) by ring, norm_mul, hu, one_mul]

theorem orient_real_axis (L : ℝ) (w : ℂ) : orient 0 (L : ℂ) w = L * w.im := by
  simp only [orient, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im, Complex.ofReal_re,
    Complex.ofReal_im]; ring

/-- **§6, own mark at position 2, a half-chunk next**, in the chart: the own long side `K → L` (`z` on its left), the
half-chunk `L → P`. -/
theorem pos_two_half_chart {K L P z : ℂ} {s : ℝ} (hKL : ‖L - K‖ = 5 / 2) (hzl : ‖z - L‖ = s / 2)
    (hzk : ‖z - K‖ = 2 * s) (hs1 : 1 < s) (hs8 : s ^ 2 ≤ 8 / 5) (hz : 0 < orient K L z) (hP : 0 ≤ orient K L P)
    (hPz : 0 ≤ orient L P z) (hPL : ‖P - L‖ ≤ 1 / 2) : ‖z - P‖ ^ 2 < 1 := by
  have hKL0 : K ≠ L := by intro h; rw [h, sub_self, norm_zero] at hKL; norm_num at hKL
  obtain ⟨u, hu, huL⟩ := exists_rot hKL0
  rw [hKL] at huL
  set φ : ℂ → ℂ := fun w => u * (w - K)
  have hφL : φ L = 5 / 2 := by simp only [φ, huL]; push_cast; ring
  have hφK : φ K = 0 := by simp [φ]
  have hn : ∀ a b, ‖φ a - φ b‖ = ‖a - b‖ := fun a b => frame_norm hu K a b
  have ho : ∀ a b c, orient (φ a) (φ b) (φ c) = orient a b c := fun a b c => frame_orient hu K a b c
  have key := pos_two_half_core (z := φ z) (w := φ P - 5 / 2) (s := s)
    (by rw [← hφL, hn, hzl]) (by rw [← sub_zero (φ z), ← hφK, hn, hzk]) hs1 hs8
    (by have := ho K L z; rw [hφK, hφL, show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by push_cast; ring,
      orient_real_axis] at this; nlinarith)
    (by rw [← hφL, hn]; exact hPL)
    (by have := ho K L P; rw [hφK, hφL, show (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) by push_cast; ring,
      orient_real_axis] at this; simp only [Complex.sub_im]; norm_num; nlinarith)
    (by have := ho L P z; rw [hφL] at this; show 0 ≤ orient (5 / 2) (φ P) (φ z); rw [this]; exact hPz)
  rw [show φ z - (5 / 2 + (φ P - 5 / 2)) = φ z - φ P by ring, hn] at key
  exact key

theorem frame_dot {u : ℂ} (hu : ‖u‖ = 1) (A a b c : ℂ) :
    dot (u * (a - A) - u * (c - A)) (u * (b - A) - u * (c - A)) = dot (a - c) (b - c) := by
  have h2 := norm_sq_eq_re_im u
  rw [hu] at h2
  simp only [dot, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  linear_combination (-((a.re - c.re) * (b.re - c.re) + (a.im - c.im) * (b.im - c.im))) * h2

theorem frame_cross {u : ℂ} (hu : ‖u‖ = 1) (A a b c : ℂ) :
    cross (u * (a - A) - u * (c - A)) (u * (b - A) - u * (c - A)) = cross (a - c) (b - c) := by
  have h2 := norm_sq_eq_re_im u
  rw [hu] at h2
  simp only [cross, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  linear_combination (-((a.re - c.re) * (b.im - c.im) - (a.im - c.im) * (b.re - c.re))) * h2

/-- **§6, the own mark is not at position 1** (the text's argument for the remaining pattern, in the chart): the own
long side `K → L` with mark 2 at `Q₂`, seen from `z` at `150°` or more (`dot ≤ 0`, `3 cross² ≤ dot²`); the apex
`z_J` at `s/2` from `L` with `L(J, p₁)² ≥ q`; the half-chunk `L → P` (`P = p₁`) with `z_J` and `z` on its inner side;
the three unit chunks from `P` to `K`, the first sweeping `θ₁` (`sin θ₁ ≤ 16/25` once `P` is `25/16` from `z`), the
other two `θ₂ ≤ 2π/3`. -/
theorem pos_one_chart {K L P Q z wJ : ℂ} {s q lam θ₁ θ₂ : ℝ} (hKL : ‖L - K‖ = 5 / 2)
    (hQ : Q = K + (4 / 5 : ℂ) * (L - K)) (hz : 0 < orient K L z) (hQz : 1 ≤ ‖Q - z‖)
    (hd : dot (K - z) (L - z) ≤ 0) (h3 : 3 * cross (K - z) (L - z) ^ 2 ≤ dot (K - z) (L - z) ^ 2)
    (hJl : ‖wJ - L‖ = s / 2) (hJ : 0 ≤ orient K L wJ) (hs : 1 ≤ s) (hq : 5 / 8 < q)
    (hJP : q * s ^ 2 ≤ ‖wJ - P‖ ^ 2) (hP : 0 ≤ orient K L P) (hPL : ‖P - L‖ ≤ 1 / 2)
    (hPJ : 0 ≤ orient L P wJ) (hPz : 0 ≤ orient L P z)
    (hB : K - z = (lam : ℂ) * ((P - z) * cis (θ₁ + θ₂))) (hlam : 0 < lam) (h1 : 0 ≤ θ₁)
    (h1' : 25 / 16 ≤ ‖P - z‖ → θ₁ ≤ π / 2 ∧ Real.sin θ₁ ≤ 16 / 25) (h2 : 0 ≤ θ₂) (h2' : θ₂ ≤ 2 * π / 3) :
    False := by
  have hKL0 : K ≠ L := by intro h; rw [h, sub_self, norm_zero] at hKL; norm_num at hKL
  obtain ⟨u, hu, huL⟩ := exists_rot hKL0
  rw [hKL] at huL
  set φ : ℂ → ℂ := fun w => u * (w - K) with hφ
  have hφL : φ L = 5 / 2 := by simp only [φ, huL]; push_cast; ring
  have hφK : φ K = 0 := by simp [φ]
  have hn : ∀ a b, ‖φ a - φ b‖ = ‖a - b‖ := fun a b => frame_norm hu K a b
  have ho : ∀ a b c, orient (φ a) (φ b) (φ c) = orient a b c := fun a b c => frame_orient hu K a b c
  have hdt : ∀ a b c, dot (φ a - φ c) (φ b - φ c) = dot (a - c) (b - c) := fun a b c => frame_dot hu K a b c
  have hcr : ∀ a b c, cross (φ a - φ c) (φ b - φ c) = cross (a - c) (b - c) := fun a b c => frame_cross hu K a b c
  have h52 : (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) := by push_cast; ring
  have him : ∀ a, orient K L a = 5 / 2 * (φ a).im := fun a => by
    rw [← ho, hφK, hφL, h52, orient_real_axis]
  set ζ := φ z with hζ
  set ξ := ζ.re
  set η := ζ.im
  have hη : 0 < η := by have := him z; rw [← hζ] at this; linarith
  -- the own side seen at `150°` or more
  have hdot : dot (K - z) (L - z) = ξ * (ξ - 5 / 2) + η ^ 2 := by
    rw [← hdt, hφK, hφL, ← hζ]; simp only [dot, Complex.sub_re, Complex.sub_im, Complex.zero_re,
      Complex.zero_im]; norm_num; ring
  have hcrs : cross (K - z) (L - z) = 5 / 2 * η := by
    rw [← hcr, hφK, hφL, ← hζ]; simp only [cross, Complex.sub_re, Complex.sub_im, Complex.zero_re,
      Complex.zero_im]; norm_num; ring
  rw [hdot, hcrs] at h3
  rw [hdot] at hd
  obtain ⟨hξ0, hξ5, hη3⟩ := own_view_core hη hd h3
  -- `|z − 2| ≥ 1`
  have hφQ : φ Q = 2 := by
    simp only [φ, hQ, add_sub_cancel_left]
    rw [show u * ((4 / 5 : ℂ) * (L - K)) = (4 / 5 : ℂ) * (u * (L - K)) by ring, huL]; push_cast; ring
  have hQ2 : 1 ≤ (ξ - 2) ^ 2 + η ^ 2 := by
    have := hn Q z
    rw [hφQ, ← hζ] at this
    have h := norm_sq_eq_re_im (2 - ζ)
    rw [this] at h
    simp only [Complex.sub_re, Complex.sub_im] at h
    norm_num at h
    nlinarith [norm_nonneg (Q - z)]
  have hξ1 := own_left_core hξ5 hη3 hη hQ2
  -- the first mark after `l`: `Re p₁ ≥ 21/8`
  have hw8 := first_mark_core (v := φ wJ - 5 / 2) (w := φ P - 5 / 2) (u := ζ - 5 / 2) (s := s) (q := q)
    (by rw [← hφL, hn]; exact hJl) (by have := him wJ; simp only [Complex.sub_im]; norm_num; linarith)
    (by have := him P; simp only [Complex.sub_im]; norm_num; linarith) (by rw [← hφL, hn]; exact hPL)
    (by have := ho L P wJ; rw [hφL] at this; show 0 ≤ orient (5 / 2) (φ P) (φ wJ); rw [this]; exact hPJ)
    (by have := ho L P z; rw [hφL] at this; show 0 ≤ orient (5 / 2) (φ P) ζ; rw [this]; exact hPz)
    (by simp only [Complex.sub_im]; norm_num; exact hη) hs hq
    (by rw [show φ wJ - 5 / 2 - (φ P - 5 / 2) = φ wJ - φ P by ring, hn]; exact hJP)
  simp only [Complex.sub_re] at hw8
  norm_num at hw8
  -- `A = p₁ − z`, `B = k − z`
  set A := φ P - ζ
  have hAre : 25 / 16 ≤ A.re := by simp only [A, Complex.sub_re]; linarith
  have hwP : ‖φ P - 5 / 2‖ ≤ 1 / 2 := by rw [← hφL, hn]; exact hPL
  have hw2 : (φ P).im ^ 2 ≤ 15 / 64 := by
    have h := norm_sq_eq_re_im (φ P - 5 / 2)
    simp only [Complex.sub_re, Complex.sub_im] at h
    norm_num at h
    have h4 : ‖φ P - 5 / 2‖ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwP 2
    have hre : (1 / 8 : ℝ) ≤ (φ P).re - 5 / 2 := by linarith
    have h5 : (1 / 8 : ℝ) ^ 2 ≤ ((φ P).re - 5 / 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hre 2
    linarith
  have hPi : 0 ≤ (φ P).im := by have := him P; linarith
  have hAim : A.im ≤ (φ P).im := by simp only [A, Complex.sub_im]; linarith
  have hAn : 25 / 16 ≤ ‖P - z‖ := by
    rw [← hn]; exact hAre.trans (Complex.re_le_norm _)
  obtain ⟨h1a, h1b⟩ := h1' hAn
  have hBA : φ K - ζ = (lam : ℂ) * (A * cis (θ₁ + θ₂)) := by
    simp only [A, ζ, φ]
    rw [show u * (K - K) - u * (z - K) = u * (K - z) by ring, hB,
      show u * (P - K) - u * (z - K) = u * (P - z) by ring]; ring
  have key := three_chunks_core hBA hlam h1 h1a h1b h2 h2' hAre hAim hPi (by linarith)
  apply key
  rw [hφK]
  simp only [Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im]
  constructor <;> linarith

theorem dot_conj (u v : ℂ) : dot (starRingEnd ℂ u) (starRingEnd ℂ v) = dot u v := by
  simp only [dot, Complex.conj_re, Complex.conj_im]; ring

theorem conj_cis (a : ℝ) : starRingEnd ℂ (cis a) = cis (-a) := by
  apply Complex.ext <;> simp [cis, Real.cos_neg, Real.sin_neg]

/-! ## The kite (6.2), in the chart at `x` -/

/-- **(6.2), the frame**: the own 2-side `L → K` (`|K − L| = 2`, `z = 0` on its left) with `L(y,k) = L(y,l) = 1`,
i.e. `q|K|² = q|L|² = 1`. The frame `w ↦ u (w − (K + L)/2)` puts `k = 1`, `l = −1` and `z = (0, t)` with `t > 0`,
`q (1 + t²) = 1`. -/
theorem kite_frame {K L : ℂ} {q : ℝ} (hKL : ‖K - L‖ = 2) (hK : q * ‖K‖ ^ 2 = 1) (hL : q * ‖L‖ ^ 2 = 1)
    (ho : 0 < orient L K 0) : ∃ (u : ℂ) (t : ℝ), ‖u‖ = 1 ∧ 0 < t ∧ q * (1 + t ^ 2) = 1 ∧
      u * (K - (K + L) / 2) = 1 ∧ u * (L - (K + L) / 2) = -1 ∧ u * (0 - (K + L) / 2) = (t : ℂ) * Complex.I := by
  have hne : K - L ≠ 0 := by intro h; rw [h, norm_zero] at hKL; norm_num at hKL
  set u : ℂ := 2 / (K - L)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_div, hKL]; norm_num
  have hK1 : u * (K - (K + L) / 2) = 1 := by simp only [u]; field_simp; ring
  have hL1 : u * (L - (K + L) / 2) = -1 := by simp only [u]; field_simp; ring
  set w := u * (0 - (K + L) / 2) with hw
  have h1 : ‖w - 1‖ = ‖K‖ := by
    rw [← hK1, hw, frame_norm hu, zero_sub, norm_neg]
  have h2 : ‖w - -1‖ = ‖L‖ := by
    rw [← hL1, hw, frame_norm hu, zero_sub, norm_neg]
  have hKL' : ‖K‖ ^ 2 = ‖L‖ ^ 2 := by
    have hq : q ≠ 0 := by rintro rfl; simp at hK
    exact mul_left_cancel₀ hq (hK.trans hL.symm)
  have e1 := norm_sq_eq_re_im (w - 1)
  have e2 := norm_sq_eq_re_im (w - -1)
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.neg_re,
    Complex.neg_im] at e1 e2
  rw [h1] at e1
  rw [h2] at e2
  have hre : w.re = 0 := by nlinarith
  have hwI : w = (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre]
  have hor := frame_orient hu ((K + L) / 2) L K 0
  rw [hL1, hK1, ← hw] at hor
  have ht : 0 < w.im := by
    have : orient (-1) 1 w = 2 * w.im := by
      simp only [orient, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
        Complex.one_im]; rw [hre]; ring
    linarith
  refine ⟨u, w.im, hu, ht, ?_, hK1, hL1, hwI⟩
  have : 1 + w.im ^ 2 = ‖K‖ ^ 2 := by rw [e1, hre]; ring
  rw [this]; exact hK

/-- The chart image of a point on the left of the own side is in the closed upper half-plane. -/
theorem kite_im {K L u : ℂ} (hu : ‖u‖ = 1) (hK1 : u * (K - (K + L) / 2) = 1) (hL1 : u * (L - (K + L) / 2) = -1)
    {P : ℂ} (hP : 0 ≤ orient L K P) : 0 ≤ (u * (P - (K + L) / 2)).im := by
  have hor := frame_orient hu ((K + L) / 2) L K P
  rw [hL1, hK1] at hor
  have : orient (-1) 1 (u * (P - (K + L) / 2)) = 2 * (u * (P - (K + L) / 2)).im := by
    simp only [orient, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im]; ring
  linarith

/-- A point within 1 of `k = 1` other than the own mark `0` has positive abscissa. -/
theorem re_pos_disk {p : ℂ} (h : ‖p - 1‖ ≤ 1) (h0 : p ≠ 0) : 0 < p.re := by
  have h2 : ‖p - 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (p - 1)]
  rw [norm_sq_eq_re_im] at h2
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h2
  rcases (show 0 ≤ p.re by nlinarith).lt_or_eq with h1 | h1
  · exact h1
  · exfalso; apply h0
    have : p.im = 0 := by rw [← h1] at h2; nlinarith
    exact Complex.ext (by simp [← h1]) (by simp [this])

/-- **§6, a second 2-side next to the own side**, in the chart: the 2-side `K → N` with midpoint `C`. -/
theorem two_next_chart {K L N C : ℂ} {q : ℝ} (hKL : ‖K - L‖ = 2) (hK : q * ‖K‖ ^ 2 = 1) (hL : q * ‖L‖ ^ 2 = 1)
    (ho : 0 < orient L K 0) (hC : C = K + (1 / 2 : ℂ) * (N - K)) (hNK : ‖N - K‖ = 2) (hNL : ‖N - L‖ ≤ 2)
    (hN0 : 0 < orient K N 0) : ‖C‖ < 1 := by
  obtain ⟨u, t, hu, ht, -, hK1, hL1, hz⟩ := kite_frame hKL hK hL ho
  set c := (K + L) / 2
  have hn : ∀ a b, ‖u * (a - c) - u * (b - c)‖ = ‖a - b‖ := fun a b => frame_norm hu c a b
  set e := u * (C - c) - 1 with he_
  have hN : u * (N - c) = 1 + 2 * e := by
    rw [he_, hC]; linear_combination (-1 : ℂ) * hK1
  have he : ‖e‖ = 1 := by
    have := hn C K
    rw [hK1, ← he_, hC, add_sub_cancel_left, norm_mul, hNK] at this
    rw [this]; norm_num
  have hnl : ‖1 + 2 * e - -1‖ ≤ 2 := by
    have := hn N L
    rw [hN, hL1] at this
    rw [this]; exact hNL
  have hor : 0 < orient 1 (1 + 2 * e) ((t : ℂ) * Complex.I) := by
    have := frame_orient hu c K N 0
    rw [hK1, hN, hz] at this
    rw [this]; exact hN0
  have key := two_next_core ht he hnl hor
  have hd := hn 0 C
  rw [hz, show u * (C - c) = 1 + e by rw [he_]; ring, zero_sub, norm_neg] at hd
  rw [hd] at key
  exact key

/-- **§6, a second 2-side not next to the own side**, in the chart: the 2-side `P → P'` with midpoint `C`, `P`
within 1 of `K`, `P'` within 1 of `L`, neither the own mark. -/
theorem two_far_chart {K L P P' C : ℂ} {q : ℝ} (hKL : ‖K - L‖ = 2) (hK : q * ‖K‖ ^ 2 = 1) (hL : q * ‖L‖ ^ 2 = 1)
    (ho : 0 < orient L K 0) (hPK : ‖P - K‖ ≤ 1) (hPL : ‖P' - L‖ ≤ 1) (hP : 0 ≤ orient L K P)
    (hP' : 0 ≤ orient L K P') (hP0 : P ≠ (K + L) / 2) (hP0' : P' ≠ (K + L) / 2) (hPP : 0 < orient P P' 0)
    (hC : C = (P + P') / 2) : ‖C‖ < 1 := by
  obtain ⟨u, t, hu, ht, -, hK1, hL1, hz⟩ := kite_frame hKL hK hL ho
  set c := (K + L) / 2
  have hn : ∀ a b, ‖u * (a - c) - u * (b - c)‖ = ‖a - b‖ := fun a b => frame_norm hu c a b
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hp1 : ‖u * (P - c) - 1‖ ≤ 1 := by
    have := hn P K; rw [hK1] at this; rw [this]; exact hPK
  have hp1' : ‖u * (P' - c) - -1‖ ≤ 1 := by
    have := hn P' L; rw [hL1] at this; rw [this]; exact hPL
  have hpr := re_pos_disk hp1 (mul_ne_zero hu0 (sub_ne_zero.2 hP0))
  have hm : ‖-(u * (P' - c)) - 1‖ ≤ 1 := by
    rw [← norm_neg, show -(-(u * (P' - c)) - 1) = u * (P' - c) - -1 by ring]; exact hp1'
  have hpr' : (u * (P' - c)).re < 0 := by
    have := re_pos_disk hm (neg_ne_zero.2 (mul_ne_zero hu0 (sub_ne_zero.2 hP0')))
    simp only [Complex.neg_re] at this; linarith
  have hor : 0 < orient (u * (P - c)) (u * (P' - c)) ((t : ℂ) * Complex.I) := by
    rw [← hz, frame_orient hu]; exact hPP
  have key := two_far_core ht hp1 hp1' (kite_im hu hK1 hL1 hP) (kite_im hu hK1 hL1 hP') hpr hpr' hor
  have hd := hn 0 C
  rw [hz, zero_sub, norm_neg, show u * (C - c) = (u * (P - c) + u * (P' - c)) / 2 by rw [hC]; ring] at hd
  rw [hd] at key
  exact key

/-- **§6, a long side next to the own side**, in the chart: the long side `K → R` with its first mark `V`. -/
theorem long_next_chart {K L R V : ℂ} {q : ℝ} (hKL : ‖K - L‖ = 2) (hK : q * ‖K‖ ^ 2 = 1) (hL : q * ‖L‖ ^ 2 = 1)
    (ho : 0 < orient L K 0) (hq : 3 / 4 ≤ q) (hRK : ‖R - K‖ = 5 / 2) (hV : V = K + (2 / 5 : ℂ) * (R - K))
    (hR : 0 ≤ orient L K R) (hRL : ‖R - L‖ ≤ 3 / 2) : ‖V‖ < 1 := by
  obtain ⟨u, t, hu, ht, hqt, hK1, hL1, hz⟩ := kite_frame hKL hK hL ho
  set c := (K + L) / 2
  have hn : ∀ a b, ‖u * (a - c) - u * (b - c)‖ = ‖a - b‖ := fun a b => frame_norm hu c a b
  set d := u * (V - c) - 1 with hd_
  have hR' : u * (R - c) = 1 + (5 / 2 : ℂ) * d := by
    rw [hd_, hV]; linear_combination (-3 / 2 : ℂ) * hK1
  have hdi : 0 ≤ d.im := by
    have := kite_im hu hK1 hL1 hR
    rw [hR'] at this
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im] at this
    norm_num at this
    linarith
  have hd1 : ‖d‖ = 1 := by
    have := hn V K
    rw [hK1, ← hd_, hV, add_sub_cancel_left, norm_mul, hRK] at this
    rw [this]; norm_num
  have hrl : ‖1 + (5 / 2 : ℂ) * d - -1‖ ≤ 3 / 2 := by
    have := hn R L
    rw [hR', hL1] at this
    rw [this]; exact hRL
  have key := long_next_core (d := d) ht (by nlinarith) hd1 hdi hrl
  have hd := hn 0 V
  rw [hz, show u * (V - c) = 1 + d by rw [hd_]; ring, zero_sub, norm_neg] at hd
  rw [hd] at key
  exact key

/-- **§6, a long side not next to the own side**, in the chart: `K → P` a unit chunk, `P → R` the long side with
marks `V₁ = P + (2/5)(R − P)`, `V₂ = P + (4/5)(R − P)`, `R → L` a half-chunk. -/
theorem long_far_chart {K L P R : ℂ} {q : ℝ} (hKL : ‖K - L‖ = 2) (hK : q * ‖K‖ ^ 2 = 1) (hL : q * ‖L‖ ^ 2 = 1)
    (ho : 0 < orient L K 0) (hq : 3 / 4 ≤ q) (hPK : ‖P - K‖ ≤ 1) (hRL : ‖R - L‖ ≤ 1 / 2)
    (hP : 0 ≤ orient L K P) (hR : 0 ≤ orient L K R) (hRP : ‖R - P‖ = 5 / 2) (hP0 : P ≠ (K + L) / 2)
    (h1 : 1 ≤ ‖P + (2 / 5 : ℂ) * (R - P)‖) (h2 : 1 ≤ ‖P + (4 / 5 : ℂ) * (R - P)‖) : False := by
  obtain ⟨u, t, hu, ht, hqt, hK1, hL1, hz⟩ := kite_frame hKL hK hL ho
  set c := (K + L) / 2
  have hn : ∀ a b, ‖u * (a - c) - u * (b - c)‖ = ‖a - b‖ := fun a b => frame_norm hu c a b
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hp1 : ‖u * (P - c) - 1‖ ≤ 1 := by
    have := hn P K; rw [hK1] at this; rw [this]; exact hPK
  have hr1 : ‖u * (R - c) - -1‖ ≤ 1 / 2 := by
    have := hn R L; rw [hL1] at this; rw [this]; exact hRL
  have ht6 : t < 3 / 5 := by nlinarith
  have hV : ∀ s : ℝ, ‖(t : ℂ) * Complex.I - (u * (P - c) + (s : ℂ) * (u * (R - c) - u * (P - c)))‖ =
      ‖P + (s : ℂ) * (R - P)‖ := fun s => by
    have := hn 0 (P + (s : ℂ) * (R - P))
    rw [hz, zero_sub, norm_neg] at this
    rw [← this]; congr 2; ring
  have hv1 := hV (2 / 5)
  have hv2 := hV (4 / 5)
  push_cast at hv1 hv2
  exact long_far_core ht ht6 hp1 hr1 (kite_im hu hK1 hL1 hP) (kite_im hu hK1 hL1 hR)
    (by rw [hn]; exact hRP) (re_pos_disk hp1 (mul_ne_zero hu0 (sub_ne_zero.2 hP0)))
    (by push_cast; rw [hv1]; exact h1) (by push_cast; rw [hv2]; exact h2)

end IdealPrime.Informal
