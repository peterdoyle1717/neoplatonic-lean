import IdealPrime.UnitCorner

/-!
# No two length-three sectors

Second proof, package S, nw2920 §8. At a degree-six vertex `x` with two length-three unit sectors, each sector is a
long side `≥ 5/2` at one unit end and a remainder `≤ 1/2`. If the long sides meet at a unit end, `no_long_two`
excludes them. Otherwise, at a unit neighbour `Y` with its long side `Y → Y + L e` (or its mirror), every corner of
the cusp polygon is within `1/2` of `Y` or of `Y + L e`, so the polygon lies in the slab `|n| ≤ 1/2`, `t ≥ −1/2`
of the frame `(e, ie)` at `Y` (`SampleData.slab`). The supplied vertex `W` beside `Y` on the far side then has
`t > 0`, and the arm of the supplied mark at `Y + e` against `W` gives `−⟨A, W⟩ < q`, where `A` is the spoke at
that mark (`slab_arm`): with `x = H_W`, `s = −⟨Y, W⟩ ∈ [q, 1]`, the gap `4xs − x² − (x + s − q)²` is positive on the
box. The hand proof's optimization over the angle is replaced by this slab bound.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset
open scoped Real

noncomputable section

/-! ## Linear bounds pass to the hull -/

/-- A linear bound on the corners of a polygon around `0` holds on every point it contains. -/
theorem ConvexAround.lin_le {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M) {e : ℂ} {β : ℝ}
    (hc : ∀ k, e.re * (b k).re + e.im * (b k).im ≤ β) {z : ℂ} (hz : Contains b M z) :
    e.re * z.re + e.im * z.im ≤ β := by
  have hedge : ∀ k {t : ℝ}, 0 ≤ t → t ≤ 1 → e.re * (edgePt b k t).re + e.im * (edgePt b k t).im ≤ β := by
    intro k t t0 t1
    have e1 : e.re * (edgePt b k t).re + e.im * (edgePt b k t).im =
        (1 - t) * (e.re * (b k).re + e.im * (b k).im) + t * (e.re * (b (k + 1)).re + e.im * (b (k + 1)).im) := by
      simp only [edgePt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [e1]
    have a1 := mul_le_mul_of_nonneg_left (hc k) (show 0 ≤ 1 - t by linarith)
    have a2 := mul_le_mul_of_nonneg_left (hc (k + 1)) t0
    linarith
  have hbd : ∀ ψ, ang b 0 ≤ ψ → e.re * (bd b ψ).re + e.im * (bd b ψ).im ≤ β := fun ψ hψ => by
    obtain ⟨l0, l1, -⟩ := hb.bd_spec hψ
    exact hedge _ l0 l1
  -- the bound at `0`, between two opposite boundary points
  have hpi := Real.pi_pos
  have hβ : 0 ≤ β := by
    obtain ⟨-, -, r1, h1⟩ := hb.bd_spec (le_refl (ang b 0))
    obtain ⟨-, -, r2, h2⟩ := hb.bd_spec (show ang b 0 ≤ ang b 0 + π by linarith)
    have b1 := hbd _ le_rfl
    have b2 := hbd (ang b 0 + π) (by linarith)
    rw [h1] at b1
    rw [h2] at b2
    simp only [cis, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Real.cos_add_pi] at b1 b2
    rw [Real.sin_add_pi] at b2
    obtain ⟨A, hA⟩ : ∃ A, A = e.re * Real.cos (ang b 0) + e.im * Real.sin (ang b 0) := ⟨_, rfl⟩
    have b1' : ‖bd b (ang b 0)‖ * A ≤ β := by rw [hA]; linarith
    have b2' : -(‖bd b (ang b 0 + π)‖ * A) ≤ β := by rw [hA]; linarith
    have := mul_le_mul_of_nonneg_left b1' r2.le
    have := mul_le_mul_of_nonneg_left b2' r1.le
    have : 0 ≤ (‖bd b (ang b 0)‖ + ‖bd b (ang b 0 + π)‖) * β := by linarith
    exact nonneg_of_mul_nonneg_right (by linarith) (by linarith : 0 < ‖bd b (ang b 0)‖ + ‖bd b (ang b 0 + π)‖)
  obtain ⟨ψ, t, hψ, t0, t1, rfl⟩ := hb.contained_ray hz
  have h := hbd ψ hψ
  have e1 : e.re * ((t : ℂ) * bd b ψ).re + e.im * ((t : ℂ) * bd b ψ).im =
      t * (e.re * (bd b ψ).re + e.im * (bd b ψ).im) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [e1]
  have := mul_le_mul_of_nonneg_left h t0
  have := mul_le_mul_of_nonneg_right t1 hβ
  linarith

variable {c : ℕ → ℂ} {κ : ℕ → ℤ} {n M : ℕ}

/-- A linear bound on the corners `c` holds on every point of the sampled polygon. -/
theorem SampleData.lin_le (hd : SampleData c κ n M) {e : ℂ} {β : ℝ}
    (hc : ∀ j, e.re * (c j).re + e.im * (c j).im ≤ β) {z : ℂ} (hz : Contains (sample c κ) M z) :
    e.re * z.re + e.im * z.im ≤ β := by
  refine hd.convexAround.lin_le (fun k => ?_) hz
  obtain ⟨s1, s2⟩ := hd.sideOf_spec k
  obtain ⟨t0, t1⟩ := hd.tpar_mem s1 s2
  rw [sample_def]
  generalize tpar κ (sideOf κ k) k = t at t0 t1
  generalize sideOf κ k = j
  have e1 : e.re * (c j + (t : ℂ) * (c (j + 1) - c j)).re + e.im * (c j + (t : ℂ) * (c (j + 1) - c j)).im =
      (1 - t) * (e.re * (c j).re + e.im * (c j).im) + t * (e.re * (c (j + 1)).re + e.im * (c (j + 1)).im) := by
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
    ring
  rw [e1]
  have a1 := mul_le_mul_of_nonneg_left (hc j) (show 0 ≤ 1 - t by linarith)
  have a2 := mul_le_mul_of_nonneg_left (hc (j + 1)) t0
  linarith

/-- **The slab**: if every corner is within `1/2` of `Y` or of `Y + L e`, `‖e‖ = 1`, `L ≥ 0`, then every point of the
polygon has `|cross e (z − Y)| ≤ 1/2` and `⟨e, z − Y⟩ ≥ −1/2`. -/
theorem SampleData.slab (hd : SampleData c κ n M) {Y e : ℂ} {L : ℝ} (he : ‖e‖ = 1) (hL : 0 ≤ L)
    (hc : ∀ j, ‖c j - Y‖ ≤ 1 / 2 ∨ ‖c j - Y - (L : ℂ) * e‖ ≤ 1 / 2) {z : ℂ} (hz : Contains (sample c κ) M z) :
    |cross e (z - Y)| ≤ 1 / 2 ∧ -1 / 2 ≤ e.re * (z - Y).re + e.im * (z - Y).im := by
  -- each corner is `Y + λ e + d` with `λ ≥ 0`, `‖d‖ ≤ 1/2`
  have hcd : ∀ j, ∃ (l : ℝ) (d : ℂ), 0 ≤ l ∧ ‖d‖ ≤ 1 / 2 ∧ c j - Y = (l : ℂ) * e + d := fun j => by
    rcases hc j with h | h
    · exact ⟨0, c j - Y, le_rfl, h, by simp⟩
    · exact ⟨L, c j - Y - (L : ℂ) * e, hL, h, by ring⟩
  have he2 : e.re * e.re + e.im * e.im = 1 := by
    have := norm_sq_eq_re_im e; rw [he] at this; linarith
  -- the three functionals `±(ie)` and `−e`
  have hlin : ∀ E : ℂ, ‖E‖ = 1 → (E.re * e.re + E.im * e.im ≤ 0) →
      E.re * z.re + E.im * z.im ≤ 1 / 2 + (E.re * Y.re + E.im * Y.im) := by
    intro E hE hEe
    refine hd.lin_le (fun j => ?_) hz
    obtain ⟨l, d, l0, hd2, hj⟩ := hcd j
    have hj' : c j = Y + (l : ℂ) * e + d := by linear_combination hj
    rw [hj']
    have hEd := (abs_le.1 (abs_inner_le E d)).2
    rw [hE, one_mul] at hEd
    have : E.re * (Y + (l : ℂ) * e + d).re + E.im * (Y + (l : ℂ) * e + d).im =
        (E.re * Y.re + E.im * Y.im) + l * (E.re * e.re + E.im * e.im) + (E.re * d.re + E.im * d.im) := by
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [this]
    have := mul_nonpos_of_nonneg_of_nonpos l0 hEe
    linarith
  have hIe : ‖Complex.I * e‖ = 1 := by rw [norm_mul, Complex.norm_I, one_mul, he]
  have hIe' : ‖-(Complex.I * e)‖ = 1 := by rw [norm_neg, hIe]
  have hne : ‖-e‖ = 1 := by rw [norm_neg, he]
  have l1 := hlin _ hIe (by simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; linarith)
  have l2 := hlin _ hIe' (by simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]; linarith)
  have l3 := hlin _ hne (by simp only [Complex.neg_re, Complex.neg_im]; linarith)
  simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    at l1 l2 l3
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> simp only [cross, Complex.sub_re, Complex.sub_im] <;> linarith

/-! ## The arm against the slab -/

/-- The gap `4xs − x² − (x + s − q)²` is positive on `[q, 1]²` for `q > 1/2`. -/
theorem gap_pos {q x s : ℝ} (hq : 1 / 2 < q) (hx0 : q ≤ x) (hx1 : x ≤ 1) (hs0 : q ≤ s) (hs1 : s ≤ 1) :
    (x + s - q) ^ 2 < 4 * x * s - x ^ 2 := by
  have e : 4 * x * s - x ^ 2 - (x + s - q) ^ 2 =
      2 * ((x - q) * (1 - x)) + (s - q) * (1 - s) + (1 - x) * (2 - 2 * s) + (q + 1) * (s - q) + (4 * q - 2) := by
    ring
  have := mul_nonneg (sub_nonneg.2 hx0) (sub_nonneg.2 hx1)
  have := mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs1)
  have := mul_nonneg (sub_nonneg.2 hx1) (show 0 ≤ 2 - 2 * s by linarith)
  have := mul_nonneg (show 0 ≤ q + 1 by linarith) (sub_nonneg.2 hs0)
  linarith

/-- **The arm against the slab**: a point `w` with `|cross e w| ≤ 1/2`, `⟨e, w⟩ ≥ −1/2`, `‖e‖ = 1`, height
`H ∈ [q, 1]` and `H‖w‖² ∈ [q, 1]` has `H‖e − w‖² < q`. -/
theorem slab_arm {q H : ℝ} (hq : 1 / 2 < q) {e w : ℂ} (he : ‖e‖ = 1) (hn : |cross e w| ≤ 1 / 2)
    (ht : -1 / 2 ≤ e.re * w.re + e.im * w.im) (hH0 : q ≤ H) (hH1 : H ≤ 1) (hs0 : q ≤ H * ‖w‖ ^ 2)
    (hs1 : H * ‖w‖ ^ 2 ≤ 1) : H * ‖e - w‖ ^ 2 < q := by
  obtain ⟨t, htd⟩ : ∃ t, t = e.re * w.re + e.im * w.im := ⟨_, rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m, m = cross e w := ⟨_, rfl⟩
  rw [← htd] at ht
  rw [← hmd] at hn
  have hw2 : ‖w‖ ^ 2 = t ^ 2 + m ^ 2 := by
    have := inner_sq_add_cross_sq e w
    rw [he, one_pow, one_mul, ← htd] at this
    rw [← this, hmd]
    simp only [cross]; ring
  have hew : ‖e - w‖ ^ 2 = 1 - 2 * t + ‖w‖ ^ 2 := by
    have := norm_sq_eq_re_im e
    rw [he] at this
    rw [norm_sq_eq_re_im (e - w), norm_sq_eq_re_im w, htd]
    simp only [Complex.sub_re, Complex.sub_im]
    linear_combination -this
  have hm2 : m ^ 2 ≤ 1 / 4 := by
    have := sq_abs m
    have h0 := abs_nonneg m
    nlinarith
  have hq0 : 0 < q := by linarith
  have hH : 0 < H := by linarith
  -- `t > 0`: otherwise `‖w‖² ≤ 1/2`
  have ht0 : 0 < t := by
    by_contra hc
    push Not at hc
    have : t ^ 2 ≤ 1 / 4 := by nlinarith
    have h2 : ‖w‖ ^ 2 ≤ 1 / 2 := by rw [hw2]; linarith
    have : H * ‖w‖ ^ 2 ≤ 1 * (1 / 2) := mul_le_mul hH1 h2 (sq_nonneg _) zero_le_one
    linarith
  obtain ⟨s, hsd⟩ : ∃ s, s = H * ‖w‖ ^ 2 := ⟨_, rfl⟩
  rw [← hsd] at hs0 hs1
  rw [hew]
  by_contra hc
  push Not at hc
  -- `2 H t ≤ H + s − q`, and `4 (H t)² ≥ 4 H s − H²`
  have h1 : 2 * (H * t) ≤ H + s - q := by
    have : H * (1 - 2 * t + ‖w‖ ^ 2) = H - 2 * (H * t) + s := by rw [hsd]; ring
    linarith
  have h2 : 4 * H * s - H ^ 2 ≤ 4 * (H * t) ^ 2 := by
    have : 4 * H * s - H ^ 2 = 4 * (H * t) ^ 2 + H ^ 2 * (4 * m ^ 2 - 1) := by rw [hsd, hw2]; ring
    have : H ^ 2 * (4 * m ^ 2 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    linarith
  have h3 : (2 * (H * t)) ^ 2 ≤ (H + s - q) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have := gap_pos hq hH0 hH1 hs0 hs1
  have : (2 * (H * t)) ^ 2 = 4 * (H * t) ^ 2 := by ring
  linarith

/-! ## At a unit neighbour -/

section Net

variable {N : Net} {R : RivinWitness N}

/-- **A long side at a unit neighbour, with the polygon near its two ends** (nw2920 §8): let the fan corner `u` at
`x` be a unit neighbour `Y`, and either (first) the side after `Y` have length `L ≥ 1`, the corners up to `c'` be
within `1/2` of its far end along the fan and those after `c'` within `1/2` of `Y` one period on; or (last) the
mirror, with the side before `Y`. Then the supplied vertices at the marks `1` and `−1` from `Y` are too close. -/
theorem slab_false (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 1 / 2 < q)
    (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (hb0 : 0 ≤ fanB F₀ Y₀ 0) (hb1 : fanB F₀ Y₀ 0 < 1)
    (h3 : 3 ≤ N.deg F₀.labs.1) {u : ℕ} (hk : tlam R (fseq F₀ u).t (fseq F₀ u).i = 1)
    (hcase : (1 ≤ fanB F₀ Y₀ u - fanB F₀ Y₀ (u + 1) ∧ ∃ c', u < c' ∧ c' < u + nper R F₀.labs.1 ∧
        fanB F₀ Y₀ (u + 1) - fanB F₀ Y₀ c' ≤ 1 / 2 ∧
        fanB F₀ Y₀ (c' + 1) - fanB F₀ Y₀ (u + nper R F₀.labs.1) ≤ 1 / 2) ∨
      (∃ b, b + 1 = u ∧ 1 ≤ fanB F₀ Y₀ b - fanB F₀ Y₀ u ∧ ∃ c', u ≤ c' ∧ c' < b + nper R F₀.labs.1 ∧
        fanB F₀ Y₀ u - fanB F₀ Y₀ c' ≤ 1 / 2 ∧
        fanB F₀ Y₀ (c' + 1) - fanB F₀ Y₀ (b + nper R F₀.labs.1) ≤ 1 / 2)) : False := by
  set X := F₀.labs.1 with hXdef
  set d := N.deg X with hddef
  have hvx : ell F₀ u ≠ X := (ell_ne_x F₀ u).symm
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hvx
  obtain ⟨g, hd, hside, -, -, hcon, harm⟩ := cusp_from hN hP hF F₀ Y₀ rfl hXY hb0
  -- the unit corner is the spoke `m₀`
  obtain ⟨n0, hn0⟩ := fan_num F₀ hXY u
  rw [hk, Int.cast_one, mul_one] at hn0
  have hanti : Antitone (fanB F₀ Y₀) := (strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)).antitone
  have hn00 : 0 ≤ n0 := by
    have := hanti (Nat.zero_le u)
    have : (-1 : ℝ) < n0 := by linarith
    have : (-1 : ℤ) < n0 := by exact_mod_cast this
    omega
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, (m₀ : ℤ) = n0 := ⟨_, Int.toNat_of_nonneg hn00⟩
  have hbj : fanB F₀ Y₀ u = -(m₀ : ℝ) := by
    have : (m₀ : ℝ) = n0 := by exact_mod_cast hm₀
    linarith
  have hYW := kept_lab hN F₀ hXY u m₀ hbj
  have hHY := kept_corner hN F₀ hXY u m₀ hbj
  rw [F₀.lab_pts.1] at hHY
  have hsd : ∀ i, ‖(fun i => cpt F₀ e₁ e₂ i - g) (i + 1) - (fun i => cpt F₀ e₁ e₂ i - g) i‖ =
      fanB F₀ Y₀ i - fanB F₀ Y₀ (i + 1) := fun i => by
    show ‖(cpt F₀ e₁ e₂ (i + 1) - g) - (cpt F₀ e₁ e₂ i - g)‖ = _
    rw [sub_sub_sub_cancel_right, hside i, fanB_drop F₀ hXY i]
  have hzv : chart (R.vec X) e₁ e₂ (R.vec (ell F₀ u)) - g = (fun i => cpt F₀ e₁ e₂ i - g) u := rfl
  have hκ := kposD_eq F₀ hXY
  have hρ := rhoF_pos F₀ hXY
  have hper := fanB_period F₀ hXY
  generalize (fun i => cpt F₀ e₁ e₂ i - g) = c at hd hcon hsd hzv harm
  generalize kposD F₀ Y₀ = κ at hd hcon hκ harm
  generalize rhoF F₀ = ρ at hd hcon hκ hρ harm
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast h3
  -- every corner is a corner of the window `[w₀, w₀ + n)`
  have hwin : ∀ w₀ i, ∃ i', w₀ ≤ i' ∧ i' < w₀ + nper R X ∧ c i = c i' := fun w₀ i => by
    have hn := hd.pos
    obtain ⟨P, hPd⟩ : ∃ P, P = nper R X * w₀ := ⟨_, rfl⟩
    have hw : w₀ ≤ P := hPd ▸ Nat.le_mul_of_pos_left w₀ hn
    obtain ⟨D, hD⟩ : ∃ D, D = i + P - w₀ := ⟨_, rfl⟩
    have hdm := Nat.mod_add_div D (nper R X)
    have hlt := Nat.mod_lt D hn
    obtain ⟨r, hr⟩ : ∃ r, r = D % nper R X := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = nper R X * (D / nper R X) := ⟨_, rfl⟩
    rw [← hr, ← hQ] at hdm
    rw [← hr] at hlt
    refine ⟨w₀ + r, by omega, by omega, ?_⟩
    rw [← hd.cper_mul i w₀, ← hd.cper_mul (w₀ + r) (D / nper R X), ← hPd, ← hQ]
    congr 1
    omega
  have hnear : ∀ a b, a ≤ b → ‖c b - c a‖ ≤ fanB F₀ Y₀ a - fanB F₀ Y₀ b := fun a b h =>
    norm_sub_le_drop c (fanB F₀ Y₀) hsd h
  -- the supplied vertices around `x`
  set W : ℕ → Fin N.V := fun i => N.linkIter X (R.lab Y₀) i with hWdef
  have harc : ∀ i, (W i, W (i + 1)) ∈ N.linkArcs X := fun i => by
    have := line_arc (R := R) hN hXY i; rwa [F₀.lab_pts.1] at this
  have hWx : ∀ i, W i ≠ X := fun i => ((ne_of_mem_linkArcs hN (harc i)).1).symm
  have hstep : ∀ i r, r % d ≠ 0 → W (i + r) ≠ W i := fun i r hr => by
    have := linkIter_ne hN (hL X) (harc i) hr
    rwa [hWdef, ← linkIter_add] at this
  have hperW : W (m₀ + d) = W m₀ := by
    have hp := (linkIter_exact_period hN (hL X) (harc m₀)).1
    rw [length_linkArcs hN] at hp
    show N.linkIter X (R.lab Y₀) (m₀ + d) = _
    rw [linkIter_add]; exact hp
  have hfar : W (m₀ + 1 + (d - 2)) ≠ W (m₀ + 1) :=
    hstep (m₀ + 1) (d - 2) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  -- heights and the chart
  set z : Fin N.V → ℂ := fun v => chart (R.vec X) e₁ e₂ (R.vec v) - g with hzdef
  set H : Fin N.V → ℝ := fun v => ht (R.vec X) (R.vec v) with hHdef
  have hmk : ∀ u v, u ≠ X → v ≠ X → -mink (R.vec u) (R.vec v) = H u * H v * ‖z u - z v‖ ^ 2 := by
    intro u v hu hv
    rw [hF.neg_mink_chart (R.null u) (R.null v) (ht_pos R hu).ne' (ht_pos R hv).ne']
    simp only [hzdef, hHdef, sub_sub_sub_cancel_right]
  have hH := hingeCmp_of_poly hP
  have hHn : ∀ i, H (W i) ≤ 1 := fun i => by
    have := edge_upper hH hN (hL X) (dedges_of_mem_linkArcs (harc i)).1 (by omega)
    simp only [hHdef, ht]; rw [mink_comm]; exact this
  have hHq : ∀ i, q ≤ H (W i) := fun i => by
    simp only [hHdef, ht]; exact hmin _ _ (hWx i)
  have hedge : ∀ i, -mink (R.vec (W i)) (R.vec (W (i + 1))) ≤ 1 := fun i => by
    have hd' := (dedges_of_mem_linkArcs (harc i)).2.1
    exact edge_upper hH hN (hL _) hd' (deg_ne_zero_of_dedge hN hd')
  have hHY1 : H (ell F₀ u) = 1 := by
    simp only [hHdef, ht]; rw [mink_comm, hYW]; exact hHY
  have hzY : z (ell F₀ u) = c u := hzv
  have hYWm : ell F₀ u = W m₀ := hYW
  -- the arm of a mark at `Y + e` against a neighbour of `Y` in the slab
  have key : ∀ (a o : ℕ) (e : ℂ) (L : ℝ), ‖e‖ = 1 → 0 ≤ L → sample c κ (ρ * a) = c u + e →
      -mink (R.vec (W m₀)) (R.vec (W o)) ≤ 1 → W m₀ ≠ W o → W a ≠ W o →
      (∀ i, ‖c i - c u‖ ≤ 1 / 2 ∨ ‖c i - c u - (L : ℂ) * e‖ ≤ 1 / 2) → False := by
    intro a o e L he hL0 hsa hYo hYo' hao hc
    have hv := hWx o
    have hA : -mink (R.vec (W a)) (R.vec (W o)) ≤ H (W o) * ‖sample c κ (ρ * a) - z (W o)‖ ^ 2 :=
      harm a (W o) hv
    rw [hsa, show c u + e - z (W o) = e - (z (W o) - c u) by ring] at hA
    have hq1 := hmin _ _ hao
    have hsl := hd.slab he hL0 hc (hcon (W o) hv)
    have es : -mink (R.vec (W m₀)) (R.vec (W o)) = H (W o) * ‖z (W o) - c u‖ ^ 2 := by
      rw [hmk _ _ (hWx _) hv, ← hYWm, hHY1, hzY, norm_sub_rev]; ring
    have hs0 := hmin _ _ hYo'
    rw [es] at hs0 hYo
    have := slab_arm hq he hsl.1 hsl.2 (hHq o) (hHn o) hs0 hYo
    linarith
  rcases hcase with ⟨hL1, c', hc1, hc2, hr2, hr1⟩ | ⟨b, rfl, hL1, c', hc1, hc2, hr2, hr1⟩
  · -- first: the mark `m₀ + 1` on the side `u`
    obtain ⟨L, hLd⟩ : ∃ L, L = fanB F₀ Y₀ u - fanB F₀ Y₀ (u + 1) := ⟨_, rfl⟩
    rw [← hLd] at hL1
    have hL0 : 0 < L := by linarith
    have hLne : L ≠ 0 := hL0.ne'
    have hκu : (κ u : ℝ) = ρ * m₀ := by rw [hκ, hbj]; ring
    have hκu1 : (κ (u + 1) : ℝ) = ρ * (m₀ + L) := by rw [hκ]; rw [hbj] at hLd; rw [show fanB F₀ Y₀ (u + 1) = -(m₀ : ℝ) - L by linarith]; ring
    have s1 : κ u ≤ ((ρ * (m₀ + 1) : ℕ) : ℤ) := by
      have : (κ u : ℝ) ≤ ((ρ * (m₀ + 1) : ℕ) : ℝ) := by push_cast; rw [hκu]; nlinarith
      exact_mod_cast this
    have s2 : ((ρ * (m₀ + 1) : ℕ) : ℤ) ≤ κ (u + 1) := by
      have : ((ρ * (m₀ + 1) : ℕ) : ℝ) ≤ (κ (u + 1) : ℝ) := by push_cast; rw [hκu1]; nlinarith
      exact_mod_cast this
    have htp : tpar κ u ((ρ * (m₀ + 1) : ℕ) : ℤ) = 1 / L := by
      simp only [tpar]; push_cast; rw [hκu, hκu1]
      rw [div_eq_iff (ne_of_gt (by nlinarith [mul_pos hρ' hL0]))]
      field_simp; ring
    have hsu := hsd u
    rw [← hLd] at hsu
    refine key (m₀ + 1) (m₀ + d - 1) (((1 / L : ℝ) : ℂ) * (c (u + 1) - c u)) L ?_ hL0.le ?_ ?_ ?_ ?_ ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hsu]; field_simp
    · rw [hd.sample_eq u _ s1 s2, onSide, htp]
    · have := hedge (m₀ + d - 1)
      rw [show m₀ + d - 1 + 1 = m₀ + d by omega, hperW, mink_comm] at this
      exact this
    · have := hstep (m₀ + d - 1) 1 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [show m₀ + d - 1 + 1 = m₀ + d by omega, hperW] at this
      exact this
    · rw [show m₀ + 1 + (d - 2) = m₀ + d - 1 by omega] at hfar
      exact hfar.symm
    · intro i
      obtain ⟨i', h1, h2, hi⟩ := hwin u i
      rw [hi]
      have eL : (L : ℂ) * (((1 / L : ℝ) : ℂ) * (c (u + 1) - c u)) = c (u + 1) - c u := by
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel hL0.ne', Complex.ofReal_one, one_mul]
      rw [eL, show c i' - c u - (c (u + 1) - c u) = c i' - c (u + 1) by ring]
      rcases Nat.lt_or_ge c' i' with h | h
      · left
        have := hnear i' (u + nper R X) h2.le
        rw [hd.cper] at this
        rw [norm_sub_rev]
        have := hanti (show c' + 1 ≤ i' by omega)
        linarith
      rcases Nat.lt_or_ge u i' with h' | h'
      · right
        have := hnear (u + 1) i' (by omega)
        have := hanti h
        linarith
      · left
        rw [show i' = u by omega, sub_self, norm_zero]; norm_num
  · -- last: the mark `m₀ + d − 1` on the side `b` one period on
    obtain ⟨L, hLd⟩ : ∃ L, L = fanB F₀ Y₀ b - fanB F₀ Y₀ (b + 1) := ⟨_, rfl⟩
    rw [← hLd] at hL1
    have hL0 : 0 < L := by linarith
    have hLne : L ≠ 0 := hL0.ne'
    obtain ⟨a, ha⟩ : ∃ a, a + 1 = m₀ + d := ⟨m₀ + d - 1, by omega⟩
    have har : (a : ℝ) + 1 = m₀ + d := by exact_mod_cast ha
    have hκb : (κ (b + nper R X) : ℝ) = ρ * (m₀ + d - L) := by
      rw [hκ, hper, hLd, hbj]; ring
    have hκb1 : (κ (b + nper R X + 1) : ℝ) = ρ * (m₀ + d) := by
      rw [show b + nper R X + 1 = b + 1 + nper R X by ring, hκ, hper, hbj]; ring
    have s1 : κ (b + nper R X) ≤ ((ρ * a : ℕ) : ℤ) := by
      have : (κ (b + nper R X) : ℝ) ≤ ((ρ * a : ℕ) : ℝ) := by
        push_cast; rw [hκb, show (a : ℝ) = m₀ + d - 1 by linarith]; nlinarith
      exact_mod_cast this
    have s2 : ((ρ * a : ℕ) : ℤ) ≤ κ (b + nper R X + 1) := by
      have : ((ρ * a : ℕ) : ℝ) ≤ (κ (b + nper R X + 1) : ℝ) := by
        push_cast; rw [hκb1, show (a : ℝ) = m₀ + d - 1 by linarith]; nlinarith
      exact_mod_cast this
    have htp : tpar κ (b + nper R X) ((ρ * a : ℕ) : ℤ) = 1 - 1 / L := by
      simp only [tpar]; push_cast; rw [hκb, hκb1, show (a : ℝ) = m₀ + d - 1 by linarith]
      rw [div_eq_iff (ne_of_gt (by nlinarith [mul_pos hρ' hL0]))]
      field_simp; ring
    have hsb := hsd b
    rw [← hLd] at hsb
    have hc0 : c (b + nper R X) = c b := hd.cper b
    have hc1' : c (b + nper R X + 1) = c (b + 1) := by
      rw [show b + nper R X + 1 = b + 1 + nper R X by ring, hd.cper]
    refine key a (m₀ + 1) (((1 / L : ℝ) : ℂ) * (c b - c (b + 1))) L ?_ hL0.le ?_ (hedge m₀) ?_ ?_ ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_sub_rev, hsb]; field_simp
    · rw [hd.sample_eq _ _ s1 s2, onSide, htp, hc0, hc1']; push_cast; ring
    · exact (hstep m₀ 1 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)).symm
    · rw [show m₀ + 1 + (d - 2) = a by omega] at hfar
      exact hfar
    · intro i
      obtain ⟨i', h1, h2, hi⟩ := hwin b i
      rw [hi]
      have eL : (L : ℂ) * (((1 / L : ℝ) : ℂ) * (c b - c (b + 1))) = c b - c (b + 1) := by
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel hL0.ne', Complex.ofReal_one, one_mul]
      rw [eL, show c i' - c (b + 1) - (c b - c (b + 1)) = c i' - c b by ring]
      rcases Nat.lt_or_ge c' i' with h | h
      · right
        have := hnear i' (b + nper R X) h2.le
        rw [hc0] at this
        rw [norm_sub_rev]
        have := hanti (show c' + 1 ≤ i' by omega)
        linarith
      rcases Nat.lt_or_ge b i' with h' | h'
      · left
        have := hnear (b + 1) i' (by omega)
        have := hanti h
        linarith
      · right
        rw [show i' = b by omega, sub_self, norm_zero]; norm_num

/-- **No vertex has two length-three sectors** (nw2920 §8): at a vertex of degree six, two consecutive unit sectors
`[j, j']`, `[j', j'']` are not both of length three. -/
theorem no_two_three (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 1 / 2 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
    (hb0 : 0 ≤ fanB F₀ Y₀ 0) (hb1 : fanB F₀ Y₀ 0 < 1) (h6 : N.deg F₀.labs.1 = 6) {j j' j'' : ℕ}
    (hjj : j < j') (hjj' : j' < j'')
    (h1 : tlam R (fseq F₀ j).t (fseq F₀ j).i = 1) (h2 : tlam R (fseq F₀ j').t (fseq F₀ j').i = 1)
    (h3 : tlam R (fseq F₀ j'').t (fseq F₀ j'').i = 1)
    (hm1 : ∀ i, j < i → i < j' → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i)
    (hm2 : ∀ i, j' < i → i < j'' → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i)
    (hs1 : fanB F₀ Y₀ j - fanB F₀ Y₀ j' = 3) (hs2 : fanB F₀ Y₀ j' - fanB F₀ Y₀ j'' = 3) : False := by
  obtain ⟨hk, hc, hd, hn, hu, hm, hone⟩ := fan_ladder hN hP hL hM hE hmin hq hq1 F₀ hXY
  -- a length-three sector is a long side `≥ 5/2` at one end and a remainder `≤ 1/2`
  have shape : ∀ a b, a < b → tlam R (fseq F₀ a).t (fseq F₀ a).i = 1 → tlam R (fseq F₀ b).t (fseq F₀ b).i = 1 →
      (∀ i, a < i → i < b → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i) → fanB F₀ Y₀ a - fanB F₀ Y₀ b = 3 →
      5 / 2 ≤ fanB F₀ Y₀ a - fanB F₀ Y₀ (a + 1) ∨
        (5 / 2 ≤ fanB F₀ Y₀ (b - 1) - fanB F₀ Y₀ b ∧ fanB F₀ Y₀ a - fanB F₀ Y₀ (b - 1) ≤ 1 / 2) := by
    intro a b hab ha hb hmid hs
    rcases Nat.lt_or_ge (a + 1) b with hlt | hge
    · obtain ⟨n, -, hA, hB⟩ := Ladder.sector_floor hk hc hd hn hu hm hone (show a + 2 ≤ b by omega) ha hb hmid
      try simp only at hA hB
      rcases hA with ⟨hA, hA'⟩ | ⟨hA, hA'⟩ <;> rcases hB with ⟨hB, hB'⟩ | ⟨hB, hB'⟩
      · linarith
      · right; constructor <;> linarith
      · left; linarith
      · linarith
    · have e : b = a + 1 := by omega
      subst e
      rcases Ladder.unit_step (p := fun j => -fanB F₀ Y₀ j) hc hd hm ha hb with ⟨-, h⟩ | ⟨-, h⟩ <;> try simp only at h
      all_goals linarith
  have hanti := strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)
  have hper := fanB_period F₀ hXY
  rw [h6] at hper
  have h3d : 3 ≤ N.deg F₀.labs.1 := by omega
  -- the second sector ends one period on
  have hj'' : j'' = j + nper R F₀.labs.1 := by
    apply hanti.injective
    rw [hper]; push_cast; linarith
  subst hj''
  have hper1 : ∀ i, fanB F₀ Y₀ (i + 1 + nper R F₀.labs.1) - fanB F₀ Y₀ (i + nper R F₀.labs.1 + 1) = 0 := fun i => by
    rw [show i + nper R F₀.labs.1 + 1 = i + 1 + nper R F₀.labs.1 by ring]; ring
  rcases shape j j' hjj h1 h2 hm1 hs1 with s1 | ⟨s1, r1⟩ <;>
    rcases shape j' (j + nper R F₀.labs.1) hjj' h2 h3 hm2 hs2 with s2 | ⟨s2, r2⟩
  · -- both long sides first: at `Y = j'`
    refine slab_false hN hP hL hmin hq F₀ hXY hb0 hb1 h3d h2 (Or.inl ⟨by linarith, j + nper R F₀.labs.1,
      hjj', by omega, by linarith, ?_⟩)
    rw [show j + nper R F₀.labs.1 + 1 = j + 1 + nper R F₀.labs.1 by ring, hper, hper]
    linarith
  · -- the long sides meet at `j'' = j + n`
    have hk' : tlam R (fseq F₀ (j + nper R F₀.labs.1 - 1 + 1)).t (fseq F₀ (j + nper R F₀.labs.1 - 1 + 1)).i = 1 := by
      rwa [Nat.sub_add_cancel (by omega)]
    refine no_long_two hN hP hL hM hmin hq F₀ hXY hb0 hb1 hk' (Or.inl ⟨?_, ?_⟩)
    · rw [Nat.sub_add_cancel (by omega)]; exact s2
    · rw [show j + nper R F₀.labs.1 - 1 + 2 = j + 1 + nper R F₀.labs.1 by omega, Nat.sub_add_cancel (by omega),
        hper, hper]
      linarith
  · -- the long sides meet at `j'`
    have hk' : tlam R (fseq F₀ (j' - 1 + 1)).t (fseq F₀ (j' - 1 + 1)).i = 1 := by
      rwa [Nat.sub_add_cancel (by omega)]
    refine no_long_two hN hP hL hM hmin hq F₀ hXY hb0 hb1 hk' (Or.inl ⟨?_, ?_⟩)
    · rw [Nat.sub_add_cancel (by omega)]; exact s1
    · rw [show j' - 1 + 2 = j' + 1 by omega, Nat.sub_add_cancel (by omega)]; linarith
  · -- both long sides last: at `Y = j'`
    refine slab_false hN hP hL hmin hq F₀ hXY hb0 hb1 h3d h2 (Or.inr ⟨j' - 1, by omega, ?_,
      j + nper R F₀.labs.1 - 1, by omega, by omega, r2, ?_⟩)
    · linarith
    · rw [Nat.sub_add_cancel (by omega), hper, show j' - 1 + nper R F₀.labs.1 = j' - 1 + nper R F₀.labs.1 from rfl,
        hper]
      linarith

end Net

end

end IdealPrime
