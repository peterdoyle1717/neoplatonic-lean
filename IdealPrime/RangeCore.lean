import IdealPrime.Cap

/-!
# The range and anchor cores

`notes/g1-specs/2026-11-05-idealprime-range-anchor.md` §4. Three statements about points of the plane, each a
contradiction: `core2` (nw2720 §2: a side of length `≥ 107/36` of a perimeter-six polygon leaves no room for six
points at mutual distance `> 1/√2`), `core4` (§4: a nonunit anchor) and `core67` (§§6–7: a unit anchor). The side
runs from `Y` along the unit vector `e`; the polygon is on its left (`0 ≤ cross e (p − Y)`).
-/

namespace IdealPrime

open FixedSep.ConvexTurn Finset
open scoped Real

noncomputable section

/-! ## Coordinates along a unit vector -/

theorem dot_sub_left (a b e : ℂ) : dot (a - b) e = dot a e - dot b e := by
  simp only [dot, Complex.sub_re, Complex.sub_im]; ring

theorem dot_add_left (a b e : ℂ) : dot (a + b) e = dot a e + dot b e := by
  simp only [dot, Complex.add_re, Complex.add_im]; ring

theorem dot_real_mul_left (t : ℝ) (a e : ℂ) : dot ((t : ℂ) * a) e = t * dot a e := by
  simp only [dot, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

theorem cross_sub_right (e a b : ℂ) : cross e (a - b) = cross e a - cross e b := by
  simp only [cross, Complex.sub_re, Complex.sub_im]; ring

theorem dot_self_unit {e : ℂ} (he : ‖e‖ = 1) : dot e e = 1 := by
  have := sq_norm_eq e; rw [he] at this; simp only [dot]; nlinarith

theorem abs_dot_le {e : ℂ} (he : ‖e‖ = 1) (w : ℂ) : -‖w‖ ≤ dot w e ∧ dot w e ≤ ‖w‖ := by
  have h := lagrange w e
  rw [he] at h
  exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (cross w e)]) (norm_nonneg w)

theorem norm_sub_sq_dot (u z : ℂ) : ‖u - z‖ ^ 2 = ‖u‖ ^ 2 + ‖z‖ ^ 2 - 2 * dot u z := by
  rw [sq_norm_eq, sq_norm_eq, sq_norm_eq]
  simp only [dot, Complex.sub_re, Complex.sub_im]; ring

/-- `orient` at a chord ending at `Y`, as a cross product at `Y`. -/
theorem orient_end (U Y z : ℂ) : orient U Y z = cross (z - Y) (U - Y) := by
  simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring

/-- Squared distance in coordinates along `e`. -/
theorem norm_sub_coord {e : ℂ} (he : ‖e‖ = 1) (p p' : ℂ) :
    ‖p - p'‖ ^ 2 = (dot p e - dot p' e) ^ 2 + (cross e p - cross e p') ^ 2 := by
  rw [norm_split he, dot_sub_left, cross_sub_right]

/-! ## §2: corners below `107/36` -/

/-- A point of the ellipse with foci `(0, 0)`, `(h, 0)` and major axis `6 − h`, above the axis. -/
theorem ellipse {h x y a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (ha2 : a ^ 2 = x ^ 2 + y ^ 2)
    (hc2 : c ^ 2 = (x - h) ^ 2 + y ^ 2) (hL : a + c ≤ 6 - h) :
    4 * y ^ 2 ≤ 36 - 12 * h ∧ h - 3 ≤ x ∧ x ≤ 3 := by
  -- `a c ≥ x (h − x) + y²` (Cauchy–Schwarz), so `(a + c)² ≥ h² + 4 y²`
  have hac : x * (h - x) + y ^ 2 ≤ a * c := by
    by_contra hlt; push Not at hlt
    have hpos : 0 ≤ a * c := mul_nonneg ha hc
    have h1 := mul_pos (sub_pos.2 hlt) (show 0 < x * (h - x) + y ^ 2 + a * c by linarith)
    have h2 : (a * c) ^ 2 = (x ^ 2 + y ^ 2) * ((x - h) ^ 2 + y ^ 2) := by rw [mul_pow, ha2, hc2]
    nlinarith [sq_nonneg (y * (x - (h - x)))]
  have hsum : h ^ 2 + 4 * y ^ 2 ≤ (a + c) ^ 2 := by nlinarith
  have hax : |x| ≤ a := abs_le_of_sq_le_sq' (by nlinarith) ha |> fun h => abs_le.2 h
  have hcx : |x - h| ≤ c := abs_le_of_sq_le_sq' (by nlinarith) hc |> fun h => abs_le.2 h
  have hac0 : 0 ≤ a + c := by linarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul hL hL hac0 (by linarith)]
  · have := neg_le_abs x; have := neg_le_abs (x - h); linarith
  · have := le_abs_self x; have := le_abs_self (x - h); linarith

/-- Five bins: a real in `[0, 5]` lies within `1` of `min 4 ⌊t⌋₊`'s interval. -/
theorem bin_spec {t : ℝ} (h0 : 0 ≤ t) (h5 : t ≤ 5) :
    ((min 4 ⌊t⌋₊ : ℕ) : ℝ) ≤ t ∧ t ≤ ((min 4 ⌊t⌋₊ : ℕ) : ℝ) + 1 := by
  constructor
  · exact (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le h0)
  · rcases le_total ⌊t⌋₊ 4 with hk | hk
    · rw [min_eq_right hk]; exact (Nat.lt_floor_add_one t).le
    · rw [min_eq_left hk]; push_cast; linarith

/-- **§2 core, real form.** -/
theorem core2_real {h : ℝ} (x y a c : Fin 6 → ℝ) (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i) (hy : ∀ i, 0 ≤ y i)
    (ha2 : ∀ i, a i ^ 2 = x i ^ 2 + y i ^ 2) (hc2 : ∀ i, c i ^ 2 = (x i - h) ^ 2 + y i ^ 2)
    (hL : ∀ i, a i + c i ≤ 6 - h) (hd : ∀ i j, i ≠ j → 1 / 2 < (x i - x j) ^ 2 + (y i - y j) ^ 2) :
    h < 107 / 36 := by
  by_contra hh; push Not at hh
  have hE := fun i => ellipse (ha i) (hc i) (ha2 i) (hc2 i) (hL i)
  have hw : 0 < 6 - h := by
    have := (hE 0).2.1; have := (hE 0).2.2; have := hL 0; have := ha 0; have := hc 0
    by_contra hc'; push Not at hc'
    -- `6 − h ≤ 0` forces `a = c = 0`, so `x = 0 = x − h`, `h = 0`
    have : a 0 = 0 := by linarith
    have : c 0 = 0 := by linarith
    nlinarith [ha2 0, hc2 0, sq_nonneg (x 0), sq_nonneg (y 0), sq_nonneg (x 0 - h)]
  set t : Fin 6 → ℝ := fun i => 5 * (x i - (h - 3)) / (6 - h)
  have ht0 : ∀ i, 0 ≤ t i := fun i => div_nonneg (by linarith [(hE i).2.1]) hw.le
  have ht5 : ∀ i, t i ≤ 5 := fun i => by
    simp only [t]; rw [div_le_iff₀ hw]; linarith [(hE i).2.2]
  let f : Fin 6 → Fin 5 := fun i => ⟨min 4 ⌊t i⌋₊, by omega⟩
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hk : min 4 ⌊t i⌋₊ = min 4 ⌊t j⌋₊ := congrArg Fin.val hf
  have bi := bin_spec (ht0 i) (ht5 i)
  have bj := bin_spec (ht0 j) (ht5 j)
  rw [hk] at bi
  have htt : |t i - t j| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hx : |x i - x j| ≤ (6 - h) / 5 := by
    have : t i - t j = 5 * (x i - x j) / (6 - h) := by simp only [t]; field_simp; ring
    rw [this, abs_div, abs_mul, abs_of_pos hw, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at htt
    rw [div_le_one hw] at htt
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]; linarith
  have hx2 : (x i - x j) ^ 2 ≤ (109 / 180) ^ 2 := by
    have h1 : |x i - x j| ≤ 109 / 180 := by linarith
    nlinarith [abs_nonneg (x i - x j), sq_abs (x i - x j)]
  have hyi : y i ^ 2 ≤ 1 / 12 := by nlinarith [(hE i).1]
  have hyj : y j ^ 2 ≤ 1 / 12 := by nlinarith [(hE j).1]
  have hy2 : (y i - y j) ^ 2 ≤ 1 / 12 := by
    rcases le_total (y j) (y i) with hle | hle
    · nlinarith [mul_nonneg (hy j) (show 0 ≤ 2 * y i - y j by linarith [hy j])]
    · nlinarith [mul_nonneg (hy i) (show 0 ≤ 2 * y j - y i by linarith [hy i])]
  have := hd i j hij
  nlinarith

/-- **§2 core.** Six points on the left of a side of length `h`, with focal sums at most `6 − h` and mutual
distances `> 1/√2`, force `h < 107/36`. -/
theorem core2 {Y Z e : ℂ} {h : ℝ} (he : ‖e‖ = 1) (hZ : Z = Y + (h : ℂ) * e) (z : Fin 6 → ℂ)
    (hleft : ∀ i, 0 ≤ cross e (z i - Y)) (hfoc : ∀ i, ‖z i - Y‖ + ‖z i - Z‖ ≤ 6 - h)
    (hd : ∀ i j, i ≠ j → 1 / 2 < ‖z i - z j‖ ^ 2) : h < 107 / 36 := by
  have hee := dot_self_unit he
  have hce : cross e e = 0 := cross_self e
  refine core2_real (fun i => dot (z i - Y) e) (fun i => cross e (z i - Y)) (fun i => ‖z i - Y‖)
    (fun i => ‖z i - Z‖) (fun i => norm_nonneg _) (fun i => norm_nonneg _) hleft
    (fun i => norm_split he _) (fun i => ?_) hfoc (fun i j hij => ?_)
  · show ‖z i - Z‖ ^ 2 = (dot (z i - Y) e - h) ^ 2 + cross e (z i - Y) ^ 2
    have : z i - Z = (z i - Y) - (h : ℂ) * e := by rw [hZ]; ring
    rw [this, norm_sub_coord he, dot_real_mul_left, hee]
    simp only [cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hce ⊢
    ring_nf
  · have := hd i j hij
    rw [show z i - z j = (z i - Y) - (z j - Y) by ring, norm_sub_coord he] at this
    exact this

/-! ## §4: no nonunit anchor -/

/-- The convex quadratic `R² + ρ² − 2ρd − q w²` on `0 ≤ ρ ≤ s w`, `w ≥ 1`: its corners. -/
theorem mark_corner {R ρ d s q w : ℝ} (hs1 : 1 / 3 ≤ s) (hs2 : s ≤ 2 / 3) (hq : 5 / 8 < q) (hw : 1 ≤ w)
    (hR0 : 0 ≤ R) (hρ0 : 0 ≤ ρ) (hR : R ≤ 1 - s) (hz : ρ ≤ s * w) (h : q * w ^ 2 ≤ R ^ 2 + ρ ^ 2 - 2 * ρ * d) :
    q ≤ R ^ 2 - 2 * s * d + s ^ 2 := by
  by_contra hlt; push Not at hlt
  have hw2 : 1 ≤ w ^ 2 := by nlinarith
  have hqw : q ≤ q * w ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hw2 (show 0 ≤ q by linarith)]
  have hR2 : R * R ≤ (1 - s) * (1 - s) := mul_le_mul hR hR hR0 (by linarith)
  have hss : s * s ≤ 2 / 3 * (2 / 3) := mul_le_mul hs2 hs2 (by linarith) (by norm_num)
  have hG0 : R ^ 2 - q * w ^ 2 < 0 := by nlinarith
  have hGs : R ^ 2 + s ^ 2 * w ^ 2 - 2 * s * w * d - q * w ^ 2 < 0 := by
    have hid : R ^ 2 + s ^ 2 * w ^ 2 - 2 * s * w * d - q * w ^ 2 =
        (w ^ 2 - w) * (s ^ 2 - q) + w * (R ^ 2 - 2 * s * d + s ^ 2 - q) + R ^ 2 * (1 - w) := by ring
    rw [hid]
    have h0 : 0 ≤ w ^ 2 - w := by nlinarith
    have h1 := mul_nonneg h0 (show 0 ≤ q - s ^ 2 by nlinarith)
    have h2 := mul_pos (show (0 : ℝ) < w by linarith) (show 0 < q - (R ^ 2 - 2 * s * d + s ^ 2) by linarith)
    have h3 := mul_nonneg (sq_nonneg R) (sub_nonneg.2 hw)
    linarith
  have hρ2 : ρ * ρ ≤ ρ * (s * w) := mul_le_mul_of_nonneg_left hz hρ0
  rcases le_total 0 (s * w - 2 * d) with hsl | hsl
  · have := mul_le_mul_of_nonneg_right hz hsl
    nlinarith
  · have := mul_nonneg hρ0 (neg_nonneg.2 hsl)
    nlinarith

/-- §4's final count: `4 s p > 1 − q`. -/
theorem core4_real {s h q d R : ℝ} (hs1 : 1 / 3 ≤ s) (hs2 : s ≤ 2 / 3) (hh : 29 / 10 ≤ h) (hq : 5 / 8 < q)
    (hR0 : 0 ≤ R) (hR : R ≤ 1 - s) (hmark : q ≤ R ^ 2 - 2 * s * d + s ^ 2) (hd1 : 2 * h - 5 - s ≤ d) : False := by
  have hs0 : 0 < s := by linarith
  have h2 : 2 * s * (2 * h - 5 - s) ≤ 2 * s * d := mul_le_mul_of_nonneg_left hd1 (by linarith)
  have hR2 : R * R ≤ (1 - s) * (1 - s) := mul_le_mul hR hR hR0 (by linarith)
  have hsh : s * (29 / 10) ≤ s * h := mul_le_mul_of_nonneg_left hh hs0.le
  have hss := mul_nonneg (show 0 ≤ s - 1 / 3 by linarith) (show 0 ≤ 2 / 3 - s by linarith)
  nlinarith

/-- **§4 core.** The anchor side runs from `Y` to `Z = Y + h e`; the mark `P₀ = Y + s e` is on it; `U`, `V` are the
marks before `Y` and after `Z`; `z0` is the vertex at mark `0`, of root `w`. -/
theorem core4 {Y Z e U V z0 : ℂ} {s h q w : ℝ} (he : ‖e‖ = 1) (hZ : Z = Y + (h : ℂ) * e) (hs1 : 1 / 3 ≤ s)
    (hs2 : s ≤ 2 / 3) (hh : 29 / 10 ≤ h) (hq : 5 / 8 < q) (hw : 1 ≤ w)
    (hU : ‖U - Y‖ ≤ 1 - s) (hV : ‖V - Z‖ ≤ 3 - h + s) (hUV : ‖V - U‖ ≤ 2)
    (hz : ‖z0 - Y‖ ≤ s * w) (harm : q * w ^ 2 ≤ ‖U - z0‖ ^ 2)
    (hcz : 0 ≤ cross e (z0 - Y)) (hcu : 0 ≤ cross e (U - Y)) (hray : cross e (U - Y) = 0 → dot (U - Y) e ≤ 0)
    (hcap : cross (z0 - Y) (U - Y) < 0 → ‖z0 - U‖ + ‖z0 - Y‖ ≤ 1 - s) : False := by
  have hqw : q ≤ q * w ^ 2 := by
    have : 1 ≤ w ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ q by linarith)]
  by_cases hc : cross (z0 - Y) (U - Y) < 0
  · -- the cap beyond the chord `U Y` is too small
    have h1 := hcap hc
    have h2 : ‖U - z0‖ ≤ 2 / 3 := by rw [norm_sub_rev]; linarith [norm_nonneg (z0 - Y)]
    nlinarith [norm_nonneg (U - z0)]
  · push Not at hc
    set u := U - Y
    set z := z0 - Y
    have hcone := cone_dot he hcz hc hcu hray
    have hUz : ‖U - z0‖ ^ 2 = ‖u‖ ^ 2 + ‖z‖ ^ 2 - 2 * dot u z := by
      rw [show U - z0 = u - z by simp only [u, z]; ring, norm_sub_sq_dot]
    set R := ‖u‖
    set ρ := ‖z‖
    set d := dot u e
    have hR0 : 0 ≤ R := norm_nonneg _
    have hρ0 : 0 ≤ ρ := norm_nonneg _
    have hmark := mark_corner hs1 hs2 hq hw hR0 hρ0 hU hz (by linarith)
    -- the far mark `V`
    have hVe : 2 * h - 3 - s ≤ dot (V - Y) e := by
      have := (abs_dot_le he (V - Z)).1
      rw [show V - Y = (V - Z) + (h : ℂ) * e by rw [hZ]; ring, dot_add_left, dot_real_mul_left,
        dot_self_unit he]
      linarith
    have hUV' : dot (V - Y) e - d ≤ 2 := by
      have := (abs_dot_le he (V - U)).2
      have e1 : dot (V - U) e = dot (V - Y) e - d := by
        rw [show V - U = (V - Y) - u by simp only [u]; ring, dot_sub_left]
      linarith
    exact core4_real hs1 hs2 hh hq hR0 hU hmark (by linarith)

/-! ## §§6–7: no unit anchor -/

/-- `μ = √q` for `5/8 < q < 1`. -/
theorem sqrt_facts {q : ℝ} (hq : 5 / 8 < q) (hq1 : q < 1) :
    ∃ μ : ℝ, 0 ≤ μ ∧ μ ^ 2 = q ∧ μ < 1 ∧ 3 / 4 < μ ∧ 0 ≤ μ ^ 2 + μ - 1 := by
  refine ⟨Real.sqrt q, Real.sqrt_nonneg q, Real.sq_sqrt (by linarith), ?_, ?_, ?_⟩
  · rw [Real.sqrt_lt' one_pos]; linarith
  · rw [Real.lt_sqrt (by norm_num)]; linarith
  · rw [Real.sq_sqrt (by linarith)]
    have : 3 / 4 < Real.sqrt q := by rw [Real.lt_sqrt (by norm_num)]; linarith
    linarith

theorem mu_w_le {μ q w : ℝ} (hμ2 : μ ^ 2 = q) (hw' : q * w ^ 2 ≤ 1) :
    μ * w ≤ 1 := by
  have : (μ * w) ^ 2 ≤ 1 ^ 2 := by rw [mul_pow, hμ2, one_pow]; exact hw'
  exact (abs_le_of_sq_le_sq' this zero_le_one).2


/-- **§6, the left bound.** `D` the mark before `Y`, `z1` the vertex at the mark after `Y`, of root `w`. -/
theorem left_bound {Y e D z1 : ℂ} {q w : ℝ} (he : ‖e‖ = 1) (hq : 5 / 8 < q) (hq1 : q < 1) (hD : ‖D - Y‖ ≤ 1)
    (hw : 1 ≤ w) (hw' : q * w ^ 2 ≤ 1) (hr : q * w ^ 2 ≤ ‖z1 - Y‖ ^ 2) (hr' : ‖z1 - Y‖ ≤ w)
    (harm : q * w ^ 2 ≤ ‖D - z1‖ ^ 2) (hc1 : 0 ≤ cross e (z1 - Y)) (hcD : 0 ≤ cross e (D - Y))
    (hray : cross e (D - Y) = 0 → dot (D - Y) e ≤ 0)
    (hcap : cross (z1 - Y) (D - Y) < 0 → ‖z1 - D‖ + ‖z1 - Y‖ ≤ 1) : dot (D - Y) e ≤ 1 - q / 2 := by
  have hqw : q ≤ q * w ^ 2 := by
    have : 1 ≤ w ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ q by linarith)]
  set r := ‖z1 - Y‖
  have hr0 : 0 ≤ r := norm_nonneg _
  by_cases hc : cross (z1 - Y) (D - Y) < 0
  · exfalso
    have h1 := hcap hc
    have ha0 := norm_nonneg (z1 - D)
    rw [norm_sub_rev] at harm
    nlinarith [mul_nonneg ha0 hr0]
  · push Not at hc
    have hcone := cone_dot he hc1 hc hcD hray
    have hDz : ‖D - z1‖ ^ 2 = ‖D - Y‖ ^ 2 + r ^ 2 - 2 * dot (D - Y) (z1 - Y) := by
      rw [show D - z1 = (D - Y) - (z1 - Y) by ring, norm_sub_sq_dot]
    set d := dot (D - Y) e
    have hR := norm_nonneg (D - Y)
    have hmain : q * w ^ 2 ≤ 1 + r ^ 2 - 2 * r * d := by nlinarith
    -- `φ(r) = 1 + r² − q w² − (2 − q) r ≤ 0` on `[μ w, w]`
    obtain ⟨μ, hμ0, hμ2, hμ1, hμ34, hpoly⟩ := sqrt_facts hq hq1
    have hrμ : μ * w ≤ r := by
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt hr0 two_ne_zero
      rw [mul_pow, hμ2] at this; linarith
    have hμw : μ * w ≤ 1 := mu_w_le hμ2 hw'
    have h21 : 1 ≤ (2 - q) * μ := by
      have := mul_nonneg (sub_nonneg.2 hμ1.le) hpoly
      rw [← hμ2]
      linarith [show (1 - μ) * (μ ^ 2 + μ - 1) = 2 * μ - μ ^ 3 - 1 by ring,
        show (2 - μ ^ 2) * μ = 2 * μ - μ ^ 3 by ring]
    have hφlo : 1 - (2 - q) * (μ * w) ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hw (show 0 ≤ (2 - q) * μ by linarith)
      linarith [show (2 - q) * (μ * w) = (2 - q) * μ * w by ring]
    have hqw1 : (1 - q) * w ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hμw (show 0 ≤ 1 - q by linarith)
      have h2 : 1 - q ≤ μ := by rw [← hμ2]; linarith
      have h3 : μ * ((1 - q) * w) ≤ μ * 1 := by linarith [show (1 - q) * (μ * w) = μ * ((1 - q) * w) by ring]
      exact le_of_mul_le_mul_left h3 (by linarith)
    have hφhi : ((1 - q) * w - 1) * (w - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hφ : 1 + r ^ 2 - q * w ^ 2 - (2 - q) * r ≤ 0 := by
      have hwμ : 0 < w - μ * w := by
        have := mul_lt_mul_of_pos_right hμ1 (show 0 < w by linarith); linarith
      have hid : (w - μ * w) * (1 + r ^ 2 - q * w ^ 2 - (2 - q) * r) =
          (w - r) * (1 - (2 - q) * (μ * w)) + (r - μ * w) * (((1 - q) * w - 1) * (w - 1)) +
            (w - μ * w) * ((r - μ * w) * (r - w)) := by
        rw [← hμ2]; ring
      have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hr') hφlo
      have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hrμ) hφhi
      have h3 := mul_nonpos_of_nonneg_of_nonpos hwμ.le
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hrμ) (sub_nonpos.2 hr'))
      by_contra hpos; push Not at hpos
      have := mul_pos hwμ hpos
      linarith
    have hr0' : 0 < r := lt_of_lt_of_le (by have := mul_pos (by linarith : (0:ℝ) < μ) (by linarith : (0:ℝ) < w); exact this) hrμ
    have h4 : r * (2 * d) ≤ r * (2 - q) := by linarith
    have := le_of_mul_le_mul_left h4 hr0'
    linarith

/-- **§7, the right bound.** `Z = Y + (2 + α) e`, `E` the mark after `Z`, `z2` the vertex at the mark before `Z`,
of root `w`: `−⟨E − Z, e⟩ < α − 1 + q/2`. -/
theorem right_bound {Z e E z2 : ℂ} {α q w : ℝ} (he : ‖e‖ = 1) (hα1 : 3 / 5 ≤ α) (hα2 : α < 1) (hq : 5 / 8 < q)
    (hq1 : q < 1) (hE : ‖E - Z‖ ≤ 1 - α) (hw : 1 ≤ w) (hw' : q * w ^ 2 ≤ 1) (hz : ‖z2 - Z‖ ≤ α * w)
    (harm : q * w ^ 2 ≤ ‖E - z2‖ ^ 2) (hc2 : 0 ≤ cross e (z2 - Z)) (hcE : 0 ≤ cross e (E - Z))
    (hray : cross e (E - Z) = 0 → 0 ≤ dot (E - Z) e)
    (hcap : cross (E - Z) (z2 - Z) < 0 → ‖z2 - Z‖ + ‖z2 - E‖ ≤ 1 - α) : -dot (E - Z) e < α - 1 + q / 2 := by
  have hqw : q ≤ q * w ^ 2 := by
    have : 1 ≤ w ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ q by linarith)]
  set r := ‖z2 - Z‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hEn := norm_nonneg (E - Z)
  -- a point within `1 − α < μ w` of `E` is excluded
  have hfar : ∀ p : ℂ, ‖E - p‖ ≤ 1 - α → q * w ^ 2 ≤ ‖E - p‖ ^ 2 → False := fun p h1 h2 => by
    nlinarith [norm_nonneg (E - p)]
  by_cases hc : cross (E - Z) (z2 - Z) < 0
  · exfalso
    refine hfar z2 ?_ harm
    have := hcap hc; rw [norm_sub_rev]; linarith
  · push Not at hc
    rcases hr0.lt_or_eq with hrpos | hrzero
    swap
    · exfalso
      have : z2 = Z := by rw [← sub_eq_zero, ← norm_eq_zero]; exact hrzero.symm
      rw [this] at harm; exact hfar Z hE harm
    have hzu : cross (z2 - Z) (E - Z) ≤ 0 := by
      have : cross (z2 - Z) (E - Z) = -cross (E - Z) (z2 - Z) := by simp only [cross]; ring
      linarith
    have hcone := cone_dot_neg he hc2 hzu hcE hray
    have hEz : ‖E - z2‖ ^ 2 = ‖E - Z‖ ^ 2 + r ^ 2 - 2 * dot (E - Z) (z2 - Z) := by
      rw [show E - z2 = (E - Z) - (z2 - Z) by ring, norm_sub_sq_dot]
    set m := -dot (E - Z) e
    set β := 1 - α
    have hβ0 : 0 < β := by simp only [β]; linarith
    have hEβ : ‖E - Z‖ * ‖E - Z‖ ≤ β * β := mul_le_mul hE hE hEn hβ0.le
    have hmain : 2 * r * m ≤ r ^ 2 - (q * w ^ 2 - β ^ 2) := by
      have : r * m ≤ dot (E - Z) (z2 - Z) := by simp only [m]; linarith
      linarith
    -- move the radius out to `α w`
    have hβ2 : β * β ≤ 2 / 5 * (2 / 5) := mul_le_mul (by simp only [β]; linarith) (by simp only [β]; linarith)
      hβ0.le (by norm_num)
    have hc0 : 0 < q * w ^ 2 - β ^ 2 := by linarith
    have hαw : 0 < α * w := mul_pos (by linarith) (by linarith)
    have hmw : 2 * (α * w) * m ≤ (α * w) ^ 2 - (q * w ^ 2 - β ^ 2) := by
      have h1 : r * (2 * (α * w) * m) ≤ r * ((α * w) ^ 2 - (q * w ^ 2 - β ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hmain hαw.le
        have key := mul_nonneg (sub_nonneg.2 hz) (show 0 ≤ (q * w ^ 2 - β ^ 2) + r * (α * w) by positivity)
        linarith
      exact le_of_mul_le_mul_left h1 hrpos
    -- `P(w) = 2 α T w − β² + (q − α²) w² > 0` on `[1, 1/μ]`
    set T := α - 1 + q / 2
    obtain ⟨μ, hμ0, hμ2, hμ1, hμ34, hpoly⟩ := sqrt_facts hq hq1
    have hμw : μ * w ≤ 1 := mu_w_le hμ2 hw'
    have hμp : μ ≠ 0 := by positivity
    -- the reciprocal chord `1 ≤ w (1 + μ − μ w)` and the affine minorant `ℓ`
    have hchord : 1 ≤ w * (1 + μ - μ * w) := by
      have := mul_nonneg (sub_nonneg.2 hμw) (sub_nonneg.2 hw)
      linarith
    set ℓ : ℝ → ℝ := fun v => 2 * α * T - β ^ 2 * (1 + μ) + (q - α ^ 2 + β ^ 2 * μ) * v
    have hℓ1 : 0 < ℓ 1 := by
      have : ℓ 1 = q * (1 + α) - 1 := by simp only [ℓ, T, β]; ring
      rw [this]
      have := mul_pos (show 0 < q - 5 / 8 by linarith) (show 0 < 1 + α by linarith)
      linarith
    have hℓμ : 0 < μ * ℓ (1 / μ) := by
      have : μ * ℓ (1 / μ) = α * (μ ^ 3 + μ ^ 2 - 1) + α * (1 - α) * (1 - μ) ^ 2 := by
        simp only [ℓ, T, β]; rw [← hμ2]; field_simp; ring
      rw [this]
      have h3 : 0 < μ ^ 3 + μ ^ 2 - 1 := by
        have := mul_lt_mul_of_pos_right hμ34 (show 0 < q by linarith)
        have e3 : μ ^ 3 = μ * q := by rw [← hμ2]; ring
        linarith
      have := mul_pos (show 0 < α by linarith) h3
      have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ α by linarith) (show 0 ≤ 1 - α by linarith))
        (sq_nonneg (1 - μ))
      linarith
    have hℓw : 0 < ℓ w := by
      have hid : (1 - μ) * ℓ w = (1 - μ * w) * ℓ 1 + (w - 1) * (μ * ℓ (1 / μ)) := by
        simp only [ℓ]; field_simp; ring
      have h1 : 0 < (1 - μ) * ℓ w := by
        rw [hid]
        have hB := mul_nonneg (sub_nonneg.2 hw) hℓμ.le
        rcases (sub_nonneg.2 hμw).lt_or_eq with hA | hA
        · have := mul_pos hA hℓ1; linarith
        · have hw1 : 0 < w - 1 := by
            have := mul_lt_mul_of_pos_right hμ1 (show 0 < w by linarith)
            have : μ * (w - 1) = 1 - μ := by linarith
            by_contra hc; push Not at hc
            have := mul_nonpos_of_nonneg_of_nonpos hμ0 hc; linarith
          have := mul_pos hw1 hℓμ
          rw [← hA]; linarith
      exact pos_of_mul_pos_right h1 (by linarith)
    have hP : 0 < 2 * α * T * w - β ^ 2 + (q - α ^ 2) * w ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hchord (sq_nonneg β)
      have h2 := mul_pos (show (0 : ℝ) < w by linarith) hℓw
      simp only [ℓ] at h2
      linarith
    -- `2 α w m ≤ α² w² − q w² + β² < 2 α w T`
    by_contra hge; push Not at hge
    have := mul_le_mul_of_nonneg_left hge (show 0 ≤ 2 * (α * w) by linarith)
    linarith

/-- **§§6–7 core.** A unit anchor side from `Y` to `Z = Y + (2 + α) e`: the marks `D` before `Y` and `E` after `Z`
would be more than `2` apart along `e`. -/
theorem core67 {Y Z e D E z1 z2 : ℂ} {α q w1 w2 : ℝ} (he : ‖e‖ = 1) (hZ : Z = Y + ((2 + α : ℝ) : ℂ) * e)
    (hα1 : 3 / 5 ≤ α) (hα2 : α < 1) (hq : 5 / 8 < q) (hq1 : q < 1)
    (hD : ‖D - Y‖ ≤ 1) (hE : ‖E - Z‖ ≤ 1 - α) (hDE : ‖E - D‖ ≤ 2)
    (hw1 : 1 ≤ w1) (hw1' : q * w1 ^ 2 ≤ 1) (hr1 : q * w1 ^ 2 ≤ ‖z1 - Y‖ ^ 2) (hr1' : ‖z1 - Y‖ ≤ w1)
    (harm1 : q * w1 ^ 2 ≤ ‖D - z1‖ ^ 2) (hc1 : 0 ≤ cross e (z1 - Y)) (hcD : 0 ≤ cross e (D - Y))
    (hrayD : cross e (D - Y) = 0 → dot (D - Y) e ≤ 0)
    (hcap1 : cross (z1 - Y) (D - Y) < 0 → ‖z1 - D‖ + ‖z1 - Y‖ ≤ 1)
    (hw2 : 1 ≤ w2) (hw2' : q * w2 ^ 2 ≤ 1) (hz2 : ‖z2 - Z‖ ≤ α * w2) (harm2 : q * w2 ^ 2 ≤ ‖E - z2‖ ^ 2)
    (hc2 : 0 ≤ cross e (z2 - Z)) (hcE : 0 ≤ cross e (E - Z)) (hrayE : cross e (E - Z) = 0 → 0 ≤ dot (E - Z) e)
    (hcap2 : cross (E - Z) (z2 - Z) < 0 → ‖z2 - Z‖ + ‖z2 - E‖ ≤ 1 - α) : False := by
  have hl := left_bound he hq hq1 hD hw1 hw1' hr1 hr1' harm1 hc1 hcD hrayD hcap1
  have hr := right_bound he hα1 hα2 hq hq1 hE hw2 hw2' hz2 harm2 hc2 hcE hrayE hcap2
  have hED : dot (E - D) e = (2 + α) + dot (E - Z) e - dot (D - Y) e := by
    rw [show E - D = (E - Z) + ((2 + α : ℝ) : ℂ) * e - (D - Y) by rw [hZ]; ring, dot_sub_left, dot_add_left,
      dot_real_mul_left, dot_self_unit he]
    ring
  have := (abs_dot_le he (E - D)).2
  linarith

end

end IdealPrime
