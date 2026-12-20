import IdealPrime.RangeCore
import IdealPrime.Faces
import IdealPrime.Support

/-!
# The anchor face in its cusp chart

`notes/g1-specs/2026-11-05-idealprime-range-anchor.md` §3. The chart at the anchor vertex `x` read from the anchor
face (`TFace.ofT`, identity deck): its side from `Y` to `Z` is the face's opposite side, of length the corner
`h = C/(AB)`. The Farey point `Y₀` is aligned so that `0 ≤ s = fanB 0 < 1`; then `s ∈ A⁻¹ℤ`, and `s = 0` iff `A = 1`
(primitivity); likewise `r = −fanB 1 = h − s ∈ B⁻¹ℤ`. Along the side the polygon is a straight run of samples
(`side_pt`); everything on the polygon is on its left (`left_side`), and the polygon meets the open side only there
(`ray_fwd`, `ray_bwd`).
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset
open scoped Real

noncomputable section

/-! ## Polygon tools -/

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

/-- **No return to a chord.** Within one period the boundary does not pass a vertex again on a chord
`b m b m'` with `0 ≤ cross (b m) (b m')`. -/
theorem no_return_chord {k m m' : ℕ} (hkm : k < m) (hmm : m < m') (hm' : m' < k + M)
    (hc : 0 ≤ cross (b m) (b m')) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    b m + (t : ℂ) * (b m' - b m) ≠ b k := by
  intro he
  have c1 : cross (b m) (b k) = t * cross (b m) (b m') := by
    rw [← he]; simp only [cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]; ring
  have c2 : cross (b k) (b m') = (1 - t) * cross (b m) (b m') := by
    rw [← he]; simp only [cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]; ring
  have p1 : cross (b m) (b k) = ‖b m‖ * ‖b k‖ * Real.sin (ang b k - ang b m) := by
    rw [hb.polar_ang m, hb.polar_ang k, cross_polar, ← hb.polar_ang m, ← hb.polar_ang k]
  have p2 : cross (b k) (b m') = ‖b k‖ * ‖b m'‖ * Real.sin (ang b m' - ang b k) := by
    rw [hb.polar_ang k, hb.polar_ang m', cross_polar, ← hb.polar_ang k, ← hb.polar_ang m']
  have nk := norm_pos_iff.2 (hb.ne_zero k)
  have nm := norm_pos_iff.2 (hb.ne_zero m)
  have nm' := norm_pos_iff.2 (hb.ne_zero m')
  have a1 := hb.ang_strictMono hkm
  have a2 := hb.ang_strictMono hmm
  have a4 : ang b m' < ang b k + 2 * π := by
    rw [← hb.ang_add_period k]; exact hb.ang_strictMono hm'
  have s1 : 0 ≤ Real.sin (ang b k - ang b m) := by
    have : 0 ≤ ‖b m‖ * ‖b k‖ * Real.sin (ang b k - ang b m) := by
      rw [← p1, c1]; exact mul_nonneg h0 hc
    by_contra hc'; push Not at hc'
    have := mul_neg_of_pos_of_neg (mul_pos nm nk) hc'; linarith
  have hπ : π ≤ ang b m - ang b k := by
    by_contra hc'; push Not at hc'
    have := Real.sin_pos_of_pos_of_lt_pi (x := ang b m - ang b k) (by linarith) hc'
    rw [show ang b k - ang b m = -(ang b m - ang b k) by ring, Real.sin_neg] at s1; linarith
  have s2 : Real.sin (ang b m' - ang b k) < 0 := by
    rw [← Real.sin_sub_two_pi]; exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have : 0 ≤ ‖b k‖ * ‖b m'‖ * Real.sin (ang b m' - ang b k) := by
    rw [← p2, c2]; exact mul_nonneg (by linarith) hc
  have := mul_neg_of_pos_of_neg (mul_pos nk nm') s2
  linarith

/-- Every point is congruent to one in a given period. -/
theorem exists_in_period (a j : ℕ) : ∃ j', a ≤ j' ∧ j' < a + M ∧ b j' = b j := by
  have hM := hb.pos
  refine ⟨a + (j + a * M - a) % M, by omega, by have := Nat.mod_lt (j + a * M - a) hM; omega, ?_⟩
  have e1 : b (a + (j + a * M - a)) = b j := by
    rw [show a + (j + a * M - a) = j + a * M by
      have : a ≤ a * M := Nat.le_mul_of_pos_right a hM
      omega, hb.periodic_mul]
  rw [← e1]
  obtain ⟨q, r, hr, hn⟩ : ∃ q r, r = (j + a * M - a) % M ∧ j + a * M - a = r + q * M :=
    ⟨_, _, rfl, (Nat.mod_add_div' _ _).symm⟩
  rw [← hr, hn, ← add_assoc, hb.periodic_mul]

end ConvexAround

/-- Coordinates along a unit vector: `u = ⟨u, e⟩ e + (cross e u) i e`. -/
theorem decomp {e : ℂ} (he : ‖e‖ = 1) (u : ℂ) :
    u = (dot u e : ℂ) * e + (cross e u : ℂ) * (Complex.I * e) := by
  have h : e.re ^ 2 + e.im ^ 2 = 1 := by rw [← sq_norm_eq, he]; norm_num
  apply Complex.ext <;>
    simp only [dot, cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
  · linear_combination (-u.re) * h
  · linear_combination (-u.im) * h

/-! ## The side -/

section Side

variable {b : ℕ → ℂ} {M ρ iY iZ : ℕ} {e : ℂ} {h : ℝ}

theorem arc_eq (hstep : ∀ k, ‖b (k + 1) - b k‖ = 1 / ρ) {k k' : ℕ} (hk : k ≤ k') :
    arcLen b k k' = ((k' : ℝ) - k) / ρ := by
  simp only [arcLen, hstep, sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [Nat.cast_sub hk]; ring

/-- The direction of a straight run of samples. -/
theorem exists_dir (hρ : 0 < ρ) (hstep : ∀ k, ‖b (k + 1) - b k‖ = 1 / ρ) (hYZ : iY < iZ)
    (hlin : ∀ k, iY ≤ k → k ≤ iZ →
      b k = b iY + ((((k : ℝ) - iY) / ((iZ : ℝ) - iY) : ℝ) : ℂ) * (b iZ - b iY)) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ k, iY ≤ k → k ≤ iZ → b k = b iY + ((((k : ℝ) - iY) / ρ : ℝ) : ℂ) * e := by
  have hd : (0 : ℝ) < (iZ : ℝ) - iY := by have : (iY : ℝ) < iZ := by exact_mod_cast hYZ
                                          linarith
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have h1 := hlin (iY + 1) (by omega) (by omega)
  have hn : ‖b iZ - b iY‖ = ((iZ : ℝ) - iY) / ρ := by
    have := hstep iY
    rw [h1, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
    push_cast at this
    rw [show ((iY : ℝ) + 1 - iY) = 1 by ring, abs_of_pos (by positivity)] at this
    field_simp at this ⊢; linarith
  have hn0 : 0 < ‖b iZ - b iY‖ := by rw [hn]; positivity
  refine ⟨((‖b iZ - b iY‖)⁻¹ : ℝ) * (b iZ - b iY), ?_, fun k hk1 hk2 => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn0), inv_mul_cancel₀ hn0.ne']
  · rw [hlin k hk1 hk2]
    congr 1
    rw [← mul_assoc]; congr 1
    rw [hn, ← Complex.ofReal_mul]; congr 1; field_simp

theorem side_Z (hYZ : iY < iZ)
    (hside : ∀ k, iY ≤ k → k ≤ iZ → b k = b iY + ((((k : ℝ) - iY) / ρ : ℝ) : ℂ) * e)
    (hh : h = ((iZ : ℝ) - iY) / ρ) : b iZ = b iY + (h : ℂ) * e := by
  rw [hside iZ hYZ.le le_rfl, hh]

theorem side_nonneg (hYZ : iY < iZ) (hh : h = ((iZ : ℝ) - iY) / ρ) : 0 ≤ h := by
  rw [hh]; have : (iY : ℝ) ≤ iZ := by exact_mod_cast hYZ.le
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

theorem side_norm (hYZ : iY < iZ) (he : ‖e‖ = 1)
    (hside : ∀ k, iY ≤ k → k ≤ iZ → b k = b iY + ((((k : ℝ) - iY) / ρ : ℝ) : ℂ) * e)
    (hh : h = ((iZ : ℝ) - iY) / ρ) : ‖b iZ - b iY‖ = h := by
  rw [side_Z hYZ hside hh, add_sub_cancel_left, norm_mul, he, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (side_nonneg hYZ hh)]

/-- Everything on the closed left of every edge is on the left of the side. -/
theorem left_side (hρ : 0 < ρ) (hYZ : iY < iZ)
    (hside : ∀ k, iY ≤ k → k ≤ iZ → b k = b iY + ((((k : ℝ) - iY) / ρ : ℝ) : ℂ) * e)
    {p : ℂ} (hp : Contains b M p) : 0 ≤ cross e (p - b iY) := by
  have h1 := hp iY
  rw [hside (iY + 1) (by omega) (by omega)] at h1
  have e1 : orient (b iY) (b iY + ((((iY + 1 : ℕ) : ℝ) - iY) / ρ : ℝ) * e) p =
      ((((iY + 1 : ℕ) : ℝ) - iY) / ρ) * cross e (p - b iY) := by
    simp only [orient, cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im]; ring
  rw [e1] at h1
  have : (0 : ℝ) < (((iY + 1 : ℕ) : ℝ) - iY) / ρ := by
    push_cast; have : (0 : ℝ) < ρ := by exact_mod_cast hρ
    rw [show (iY : ℝ) + 1 - iY = 1 by ring]; positivity
  exact (mul_nonneg_iff_of_pos_left this).1 h1

theorem cross_YZ (hb : ConvexAround b M) (hρ : 0 < ρ) (hYZ : iY < iZ)
    (hside : ∀ k, iY ≤ k → k ≤ iZ → b k = b iY + ((((k : ℝ) - iY) / ρ : ℝ) : ℂ) * e)
    (hh : h = ((iZ : ℝ) - iY) / ρ) : 0 ≤ cross (b iY) (b iZ) := by
  have h0 := left_side (M := M) hρ hYZ hside (p := 0) (fun j => (hb.inside j).le)
  rw [side_Z hYZ hside hh]
  have : cross (b iY) (b iY + (h : ℂ) * e) = h * cross e (0 - b iY) := by
    simp only [cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im]; ring
  rw [this]
  exact mul_nonneg (side_nonneg hYZ hh) h0

end Side


/-! ## Along the side -/

section Ray

variable {b : ℕ → ℂ} {M ρ iY iZ : ℕ} {e : ℂ} {h : ℝ}

theorem arc_le (hstep : ∀ k, ‖b (k + 1) - b k‖ = 1 / ρ) {k k' : ℕ} (hk : k ≤ k') :
    ‖b k' - b k‖ ≤ ((k' : ℝ) - k) / ρ :=
  (norm_sub_le_arcLen b hk).trans_eq (arc_eq hstep hk)

theorem side_pos (hρ : 0 < ρ) (hYZ : iY < iZ) (hh : h = ((iZ : ℝ) - iY) / ρ) : 0 < h := by
  rw [hh]; have : (iY : ℝ) < iZ := by exact_mod_cast hYZ
  have : (0 : ℝ) < ρ := by exact_mod_cast hρ
  exact div_pos (by linarith) this

/-- A point at distance `< h` from `Y` on the line of the side, ahead of `Y`, is on the side. -/
theorem on_chord {Y Z p : ℂ} (he : ‖e‖ = 1) (hZ : Z = Y + (h : ℂ) * e) (hh0 : 0 < h)
    (hc : cross e (p - Y) = 0) : p = Y + ((dot (p - Y) e / h : ℝ) : ℂ) * (Z - Y) := by
  have hd := decomp he (p - Y)
  rw [hc, Complex.ofReal_zero, zero_mul, add_zero] at hd
  rw [hZ, add_sub_cancel_left, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hh0.ne', ← hd]; ring

/-- **The ray forward.** A vertex before the side, within one period, on the line of the side and nearer `Y` than
`h`, is behind `Y`. -/
theorem ray_fwd (hb : ConvexAround b M) (hρ : 0 < ρ) (he : ‖e‖ = 1) (hYZ : iY < iZ)
    (hside : ∀ k, iY ≤ k → k ≤ iZ → b k = b iY + ((((k : ℝ) - iY) / ρ : ℝ) : ℂ) * e)
    (hh : h = ((iZ : ℝ) - iY) / ρ) {k : ℕ} (hk : k < iY) (hkM : iZ < k + M) (hlt : ‖b k - b iY‖ < h)
    (hc : cross e (b k - b iY) = 0) : dot (b k - b iY) e ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hh0 := side_pos hρ hYZ hh
  have hZ := side_Z hYZ hside hh
  have hp := on_chord he hZ hh0 hc
  have hle := (abs_dot_le he (b k - b iY)).2
  exact hb.no_return_chord hk hYZ hkM (cross_YZ hb hρ hYZ hside hh) (t := dot (b k - b iY) e / h)
    (div_nonneg hpos.le hh0.le) ((div_le_one hh0).2 (by linarith)) hp.symm

/-- **The ray backward.** A vertex after the side, within one period, on the line of the side and nearer `Z` than
`h`, is beyond `Z`. -/
theorem ray_bwd (hb : ConvexAround b M) (hρ : 0 < ρ) (he : ‖e‖ = 1) (hYZ : iY < iZ)
    (hside : ∀ k, iY ≤ k → k ≤ iZ → b k = b iY + ((((k : ℝ) - iY) / ρ : ℝ) : ℂ) * e)
    (hh : h = ((iZ : ℝ) - iY) / ρ) {k : ℕ} (hk1 : iZ < k) (hk2 : k < iY + M) (hlt : ‖b k - b iZ‖ < h)
    (hc : cross e (b k - b iZ) = 0) : 0 ≤ dot (b k - b iZ) e := by
  by_contra hneg; push Not at hneg
  have hh0 := side_pos hρ hYZ hh
  have hZ := side_Z hYZ hside hh
  have hc' : cross e (b k - b iY) = 0 := by
    have : b k - b iY = (b k - b iZ) + (h : ℂ) * e := by rw [hZ]; ring
    rw [this]; simp only [cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] at hc ⊢; linarith
  have hdd : dot (b k - b iY) e = dot (b k - b iZ) e + h := by
    have : b k - b iY = (b k - b iZ) + (h : ℂ) * e := by rw [hZ]; ring
    rw [this, dot_add_left, dot_real_mul_left, dot_self_unit he, mul_one]
  have hp := on_chord he hZ hh0 hc'
  have hle := (abs_dot_le he (b k - b iZ)).1
  have hY : b (iY + M) = b iY := hb.periodic iY
  have hZ' : b (iZ + M) = b iZ := hb.periodic iZ
  refine hb.no_return_chord (k := k) (m := iY + M) (m' := iZ + M) hk2 (by omega) (by omega)
    (by rw [hY, hZ']; exact cross_YZ hb hρ hYZ hside hh) (t := dot (b k - b iY) e / h)
    (div_nonneg (by linarith) hh0.le) ((div_le_one hh0).2 (by linarith)) ?_
  rw [hY, hZ', ← hp]

/-- **Focal sums at the vertices**: `‖b j − Y‖ + ‖b j − Z‖ ≤ L`, `L` the length of the rest of the boundary. -/
theorem focal_vertex (hb : ConvexAround b M) (hstep : ∀ k, ‖b (k + 1) - b k‖ = 1 / ρ) (he : ‖e‖ = 1)
    (hYZ : iY < iZ) (hZM : iZ ≤ iY + M)
    (hside : ∀ k, iY ≤ k → k ≤ iZ → b k = b iY + ((((k : ℝ) - iY) / ρ : ℝ) : ℂ) * e)
    (hh : h = ((iZ : ℝ) - iY) / ρ) (j : ℕ) :
    ‖b j - b iY‖ + ‖b j - b iZ‖ ≤ (((iY + M : ℕ) : ℝ) - iZ) / ρ := by
  have hhalf : h ≤ (((iY + M : ℕ) : ℝ) - iZ) / ρ := by
    have := arc_le hstep hZM
    rw [hb.periodic iY, norm_sub_rev, side_norm hYZ he hside hh] at this; exact this
  obtain ⟨j', h1, h2, hj⟩ := hb.exists_in_period iY j
  rw [← hj]
  rcases le_or_gt j' iZ with h3 | h3
  · have e1 := hside j' h1 h3
    have hZ := side_Z hYZ hside hh
    have hj1 : (iY : ℝ) ≤ j' := by exact_mod_cast h1
    have ht0 : 0 ≤ ((j' : ℝ) - iY) / ρ := div_nonneg (by linarith) (Nat.cast_nonneg _)
    have ht1 : ((j' : ℝ) - iY) / ρ ≤ h := by
      rw [hh]; have : (j' : ℝ) ≤ iZ := by exact_mod_cast h3
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    rw [e1, hZ, add_sub_cancel_left,
      show b iY + ((((j' : ℝ) - iY) / ρ : ℝ) : ℂ) * e - (b iY + (h : ℂ) * e) =
        (((((j' : ℝ) - iY) / ρ - h : ℝ)) : ℂ) * e by push_cast; ring,
      norm_mul, norm_mul, he, mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_nonpos (by linarith)]
    linarith
  · have a1 := arc_le hstep h3.le
    have a2 := arc_le (b := b) hstep (show j' ≤ iY + M by omega)
    rw [hb.periodic iY] at a2
    rw [norm_sub_rev] at a2
    have : ((iY + M : ℕ) : ℝ) - j' + (j' - iZ) = ((iY + M : ℕ) : ℝ) - iZ := by ring
    have hρ' : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
    calc ‖b j' - b iY‖ + ‖b j' - b iZ‖ ≤ (((iY + M : ℕ) : ℝ) - j') / ρ + ((j' : ℝ) - iZ) / ρ := add_le_add a2 a1
      _ = _ := by rw [← add_div, this]

end Ray

/-! ## The anchor face -/

section Face

variable {N : Net} {R : RivinWitness N}

/-- The face `t` of `T` read from its `i`-th corner, with the identity deck transformation. -/
def TFace.ofT (t : Fin N.V × Fin N.V × Fin N.V) (ht : t ∈ R.T) (i : ℕ) : TFace R :=
  ⟨t, ht, i, 1, IsDeck.one R.lab⟩

theorem TFace.det_A (F : TFace R) : det2 F.pts.1 F.pts.2.1 = tlam R F.t F.i := by
  simp only [TFace.pts, det2_deck F.deck.1, TFace.lft]; rfl

theorem TFace.det_C (F : TFace R) : det2 F.pts.2.1 F.pts.2.2 = tlam R F.t (F.i + 1) := by
  simp only [TFace.pts, det2_deck F.deck.1, TFace.lft, tlam, rot3_iter_succ]; rfl

theorem TFace.det_B (F : TFace R) : det2 F.pts.2.2 F.pts.1 = tlam R F.t (F.i + 2) := by
  simp only [TFace.pts, det2_deck F.deck.1, TFace.lft, tlam, show F.i + 2 = F.i + 1 + 1 from rfl,
    rot3_iter_succ]; rfl

theorem fanB_zero (F : TFace R) (Y₀ : Z2) :
    fanB F Y₀ 0 = (det2 Y₀ F.pts.2.1 : ℝ) / tlam R F.t F.i := by
  show fanCoord F.pts.1 Y₀ F.pts.2.1 = _
  rw [fanCoord, F.det_A]

theorem fanB_one (F : TFace R) (Y₀ : Z2) :
    fanB F Y₀ 1 = -((det2 Y₀ F.pts.2.2 : ℝ) / tlam R F.t (F.i + 2)) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, fanB_succ]
  show fanCoord F.pts.1 Y₀ F.pts.2.2 = _
  rw [fanCoord, det2_comm F.pts.2.2 F.pts.1, F.det_B]; push_cast; rw [div_neg]

/-- The corner of the face at its first point, as the drop of the fan coordinate. -/
theorem face_drop (F : TFace R) {Y₀ : Z2} (hXY : det2 F.pts.1 Y₀ = 1) :
    fanB F Y₀ 0 - fanB F Y₀ 1 =
      (tlam R F.t (F.i + 1) : ℝ) / ((tlam R F.t F.i : ℝ) * tlam R F.t (F.i + 2)) := by
  rw [fanB_drop F hXY 0, show fseq F 0 = F from rfl, F.cornerAt_t]
  simp only [TFace.lft]; rw [corner_eq]; push_cast; rfl

/-- **An aligned Farey point**: `det2 X Y₀ = 1` and `0 ≤ fanB 0 < 1`. -/
theorem exists_aligned (F : TFace R) : ∃ Y₀ : Z2, det2 F.pts.1 Y₀ = 1 ∧ 0 ≤ fanB F Y₀ 0 ∧ fanB F Y₀ 0 < 1 := by
  obtain ⟨Y₁, h1⟩ := exists_Y0 F.primitive.1
  have hA : (0 : ℝ) < tlam R F.t F.i := by exact_mod_cast tlam_pos R F.mem F.i
  obtain ⟨f, hf⟩ : ∃ f, f = fanB F Y₁ 0 := ⟨_, rfl⟩
  refine ⟨Y₁ + (-⌊f⌋) • F.pts.1, by rw [det2_line, h1], ?_⟩
  have e : fanB F (Y₁ + (-⌊f⌋) • F.pts.1) 0 = f - ⌊f⌋ := by
    have : det2 (Y₁ + (-⌊f⌋) • F.pts.1) F.pts.2.1 = det2 Y₁ F.pts.2.1 + (-⌊f⌋) * tlam R F.t F.i := by
      rw [← F.det_A]; simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [fanB_zero, this, hf, fanB_zero]; push_cast; field_simp; ring
  rw [e, Int.self_sub_floor]; exact ⟨Int.fract_nonneg f, Int.fract_lt_one f⟩

/-- `V = det2 X V • Y₀ − det2 Y₀ V • X` when `det2 X Y₀ = 1`. -/
theorem coord_split {X Y₀ : Z2} (hXY : det2 X Y₀ = 1) (V : Z2) (k : Fin 2) :
    V k = det2 X V * Y₀ k - det2 Y₀ V * X k := by
  fin_cases k <;> simp only [det2] at hXY ⊢ <;> simp
  · linear_combination (-(V 0)) * hXY
  · linear_combination (-(V 1)) * hXY

/-- **Integrality**: if `det2 X V` divides `det2 Y₀ V`, primitivity makes it a unit. -/
theorem natAbs_eq_one_of_dvd {X Y₀ V : Z2} (hXY : det2 X Y₀ = 1) (hV : Primitive V)
    (hd : det2 X V ∣ det2 Y₀ V) : (det2 X V).natAbs = 1 := by
  have d : ∀ k, det2 X V ∣ V k := fun k => by
    rw [coord_split hXY V k]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hd _)
  have := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.2 (d 0)) (Int.natAbs_dvd_natAbs.2 (d 1))
  rw [show Nat.gcd (V 0).natAbs (V 1).natAbs = 1 from hV] at this
  exact Nat.dvd_one.1 this

variable (F : TFace R) {Y₀ : Z2} (hXY : det2 F.pts.1 Y₀ = 1) (h0 : 0 ≤ fanB F Y₀ 0) (h1 : fanB F Y₀ 0 < 1)
include hXY h0 h1

omit hXY in
/-- The near side's numerator: `0 ≤ det2 Y₀ B < A`. -/
theorem num_bounds : 0 ≤ det2 Y₀ F.pts.2.1 ∧ det2 Y₀ F.pts.2.1 < tlam R F.t F.i := by
  have hA : (0 : ℝ) < tlam R F.t F.i := by exact_mod_cast tlam_pos R F.mem F.i
  rw [fanB_zero] at h0 h1
  have a := (le_div_iff₀ hA).1 h0
  have c := (div_lt_iff₀ hA).1 h1
  constructor
  · have : (0 : ℝ) ≤ det2 Y₀ F.pts.2.1 := by linarith
    exact_mod_cast this
  · have : (det2 Y₀ F.pts.2.1 : ℝ) < tlam R F.t F.i := by linarith
    exact_mod_cast this

/-- **A unit near side**: `s = 0` and the near point is `Y₀`. -/
theorem unit_near (hA : tlam R F.t F.i = 1) : fanB F Y₀ 0 = 0 ∧ F.pts.2.1 = Y₀ := by
  obtain ⟨a, c⟩ := num_bounds F h0 h1
  have hn : det2 Y₀ F.pts.2.1 = 0 := by omega
  refine ⟨by rw [fanB_zero, hn]; simp, funext fun k => ?_⟩
  rw [coord_split hXY F.pts.2.1 k, F.det_A, hA, hn]; ring

/-- **A nonunit near side** of length 2 or 3: `s ∈ [1/3, 2/3]`. -/
theorem nonunit_near (hA2 : 2 ≤ tlam R F.t F.i) (hA3 : tlam R F.t F.i ≤ 3) :
    1 / 3 ≤ fanB F Y₀ 0 ∧ fanB F Y₀ 0 ≤ 2 / 3 := by
  obtain ⟨a, c⟩ := num_bounds F h0 h1
  have hn : det2 Y₀ F.pts.2.1 ≠ 0 := fun hn => by
    have := natAbs_eq_one_of_dvd hXY F.primitive.2.1 (by rw [hn]; exact dvd_zero _)
    rw [F.det_A] at this; omega
  rw [fanB_zero]
  generalize det2 Y₀ F.pts.2.1 = n at a c hn
  generalize tlam R F.t F.i = A at a c hA2 hA3
  interval_cases A <;> interval_cases n <;> (try norm_num at hn) <;> norm_num

omit hXY h0 h1 in
/-- The far side: `r = −fanB 1 = ℓ + s'` with `ℓ = m₀ / B`, `s' = (m₀ % B)/B`. -/
theorem far_split : -fanB F Y₀ 1 = ((det2 Y₀ F.pts.2.2 / tlam R F.t (F.i + 2) : ℤ) : ℝ) +
    ((det2 Y₀ F.pts.2.2 % tlam R F.t (F.i + 2) : ℤ) : ℝ) / tlam R F.t (F.i + 2) := by
  have hB : (0 : ℝ) < tlam R F.t (F.i + 2) := by exact_mod_cast tlam_pos R F.mem (F.i + 2)
  rw [fanB_one, neg_neg]
  have e := Int.emod_add_mul_ediv (det2 Y₀ F.pts.2.2) (tlam R F.t (F.i + 2))
  have e' : ((det2 Y₀ F.pts.2.2 : ℤ) : ℝ) = ((det2 Y₀ F.pts.2.2 % tlam R F.t (F.i + 2) : ℤ) : ℝ) +
      (tlam R F.t (F.i + 2) : ℝ) * ((det2 Y₀ F.pts.2.2 / tlam R F.t (F.i + 2) : ℤ) : ℝ) := by
    exact_mod_cast e.symm
  rw [e']; field_simp; ring

omit h0 h1 in
/-- **A unit far side**: the far point is `−(Y₀ + ℓ X)`. -/
theorem unit_far (hB : tlam R F.t (F.i + 2) = 1) :
    -fanB F Y₀ 1 = (det2 Y₀ F.pts.2.2 : ℝ) ∧ F.pts.2.2 = -(Y₀ + det2 Y₀ F.pts.2.2 • F.pts.1) := by
  refine ⟨by rw [fanB_one, hB]; simp, funext fun k => ?_⟩
  rw [coord_split hXY F.pts.2.2 k, det2_comm F.pts.2.2 F.pts.1, F.det_B, hB]
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

omit h0 h1 in
/-- **A nonunit far side** of length 2 or 3: `s' ∈ [1/3, 2/3]`. -/
theorem nonunit_far (hB2 : 2 ≤ tlam R F.t (F.i + 2)) (hB3 : tlam R F.t (F.i + 2) ≤ 3) :
    1 / 3 ≤ ((det2 Y₀ F.pts.2.2 % tlam R F.t (F.i + 2) : ℤ) : ℝ) / tlam R F.t (F.i + 2) ∧
      ((det2 Y₀ F.pts.2.2 % tlam R F.t (F.i + 2) : ℤ) : ℝ) / tlam R F.t (F.i + 2) ≤ 2 / 3 := by
  have hpos : 0 < tlam R F.t (F.i + 2) := by omega
  have a := Int.emod_nonneg (det2 Y₀ F.pts.2.2) hpos.ne'
  have c := Int.emod_lt_of_pos (det2 Y₀ F.pts.2.2) hpos
  have hn : det2 Y₀ F.pts.2.2 % tlam R F.t (F.i + 2) ≠ 0 := fun hn => by
    have hd : det2 F.pts.1 F.pts.2.2 ∣ det2 Y₀ F.pts.2.2 := by
      rw [det2_comm F.pts.2.2 F.pts.1, F.det_B, neg_dvd]; exact Int.dvd_of_emod_eq_zero hn
    have := natAbs_eq_one_of_dvd hXY F.primitive.2.2 hd
    rw [det2_comm F.pts.2.2 F.pts.1, F.det_B] at this; omega
  generalize det2 Y₀ F.pts.2.2 % tlam R F.t (F.i + 2) = n at a c hn
  generalize tlam R F.t (F.i + 2) = B at a c hB2 hB3 hpos
  interval_cases B <;> interval_cases n <;> (try norm_num at hn) <;> norm_num

end Face


/-! ## Mirror images and the arm in the chart -/

section Mirror

open ComplexConjugate

theorem cross_mir (e u : ℂ) : cross (-conj e) (conj u) = cross e u := by
  simp only [cross, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]; ring

theorem dot_mir (u e : ℂ) : dot (conj u) (-conj e) = -dot u e := by
  simp only [dot, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]; ring

theorem cross_conj (u v : ℂ) : cross (conj u) (conj v) = -cross u v := by
  simp only [cross, Complex.conj_re, Complex.conj_im]; ring

theorem cross_swap (u v : ℂ) : cross v u = -cross u v := by simp only [cross]; ring

theorem norm_conj_sub (a b : ℂ) : ‖conj a - conj b‖ = ‖a - b‖ := by
  rw [← map_sub, Complex.norm_conj]

/-- `core4` read from the far end of the side: the conjugate configuration, traversed backwards. -/
theorem core4_mir {Y Z e U V z0 : ℂ} {s h q w : ℝ} (he : ‖e‖ = 1) (hZ : Z = Y + (h : ℂ) * e) (hs1 : 1 / 3 ≤ s)
    (hs2 : s ≤ 2 / 3) (hh : 29 / 10 ≤ h) (hq : 5 / 8 < q) (hw : 1 ≤ w)
    (hU : ‖U - Z‖ ≤ 1 - s) (hV : ‖V - Y‖ ≤ 3 - h + s) (hUV : ‖V - U‖ ≤ 2)
    (hz : ‖z0 - Z‖ ≤ s * w) (harm : q * w ^ 2 ≤ ‖U - z0‖ ^ 2)
    (hcz : 0 ≤ cross e (z0 - Z)) (hcu : 0 ≤ cross e (U - Z)) (hray : cross e (U - Z) = 0 → 0 ≤ dot (U - Z) e)
    (hcap : cross (U - Z) (z0 - Z) < 0 → ‖z0 - U‖ + ‖z0 - Z‖ ≤ 1 - s) : False := by
  refine core4 (Y := conj Z) (Z := conj Y) (e := -conj e) (U := conj U) (V := conj V) (z0 := conj z0)
    (s := s) (h := h) (q := q) (w := w) ?_ ?_ hs1 hs2 hh hq hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [norm_neg, Complex.norm_conj, he]
  · rw [hZ]; simp only [map_add, map_mul, Complex.conj_ofReal]; ring
  · rw [norm_conj_sub]; exact hU
  · rw [norm_conj_sub]; exact hV
  · rw [norm_conj_sub]; exact hUV
  · rw [norm_conj_sub]; exact hz
  · rw [norm_conj_sub]; exact harm
  · rw [← map_sub, cross_mir]; exact hcz
  · rw [← map_sub, cross_mir]; exact hcu
  · rw [← map_sub, cross_mir, dot_mir]; intro h0; linarith [hray h0]
  · rw [← map_sub, ← map_sub, cross_conj]; simp only [norm_conj_sub, Complex.norm_conj]; intro hc
    exact hcap (by rw [cross_swap]; linarith)

/-- `core67` read from the far end of the side. -/
theorem core67_mir {Y Z e D E z1 z2 : ℂ} {α q w1 w2 : ℝ} (he : ‖e‖ = 1) (hZ : Z = Y + ((2 + α : ℝ) : ℂ) * e)
    (hα1 : 3 / 5 ≤ α) (hα2 : α < 1) (hq : 5 / 8 < q) (hq1 : q < 1)
    (hD : ‖D - Z‖ ≤ 1) (hE : ‖E - Y‖ ≤ 1 - α) (hDE : ‖E - D‖ ≤ 2)
    (hw1 : 1 ≤ w1) (hw1' : q * w1 ^ 2 ≤ 1) (hr1 : q * w1 ^ 2 ≤ ‖z1 - Z‖ ^ 2) (hr1' : ‖z1 - Z‖ ≤ w1)
    (harm1 : q * w1 ^ 2 ≤ ‖D - z1‖ ^ 2) (hc1 : 0 ≤ cross e (z1 - Z)) (hcD : 0 ≤ cross e (D - Z))
    (hrayD : cross e (D - Z) = 0 → 0 ≤ dot (D - Z) e)
    (hcap1 : cross (D - Z) (z1 - Z) < 0 → ‖z1 - D‖ + ‖z1 - Z‖ ≤ 1)
    (hw2 : 1 ≤ w2) (hw2' : q * w2 ^ 2 ≤ 1) (hz2 : ‖z2 - Y‖ ≤ α * w2) (harm2 : q * w2 ^ 2 ≤ ‖E - z2‖ ^ 2)
    (hc2 : 0 ≤ cross e (z2 - Y)) (hcE : 0 ≤ cross e (E - Y)) (hrayE : cross e (E - Y) = 0 → dot (E - Y) e ≤ 0)
    (hcap2 : cross (z2 - Y) (E - Y) < 0 → ‖z2 - Y‖ + ‖z2 - E‖ ≤ 1 - α) : False := by
  refine core67 (Y := conj Z) (Z := conj Y) (e := -conj e) (D := conj D) (E := conj E) (z1 := conj z1)
    (z2 := conj z2) (α := α) (q := q) (w1 := w1) (w2 := w2) ?_ ?_ hα1 hα2 hq hq1 ?_ ?_ ?_ hw1 hw1' ?_ ?_ ?_ ?_ ?_
    ?_ ?_ hw2 hw2' ?_ ?_ ?_ ?_ ?_ ?_
  · rw [norm_neg, Complex.norm_conj, he]
  · rw [hZ]; simp only [map_add, map_mul, Complex.conj_ofReal]; ring
  · rw [norm_conj_sub]; exact hD
  · rw [norm_conj_sub]; exact hE
  · rw [norm_conj_sub]; exact hDE
  · rw [norm_conj_sub]; exact hr1
  · rw [norm_conj_sub]; exact hr1'
  · rw [norm_conj_sub]; exact harm1
  · rw [← map_sub, cross_mir]; exact hc1
  · rw [← map_sub, cross_mir]; exact hcD
  · rw [← map_sub, cross_mir, dot_mir]; intro h0; linarith [hrayD h0]
  · rw [← map_sub, ← map_sub, cross_conj]; simp only [norm_conj_sub, Complex.norm_conj]; intro hc
    exact hcap1 (by rw [cross_swap]; linarith)
  · rw [norm_conj_sub]; exact hz2
  · rw [norm_conj_sub]; exact harm2
  · rw [← map_sub, cross_mir]; exact hc2
  · rw [← map_sub, cross_mir]; exact hcE
  · rw [← map_sub, cross_mir, dot_mir]; intro h0; linarith [hrayE h0]
  · rw [← map_sub, ← map_sub, cross_conj]; simp only [norm_conj_sub, Complex.norm_conj]; intro hc
    exact hcap2 (by rw [cross_swap]; linarith)

end Mirror

theorem le_of_sq_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ^ 2 ≤ c ^ 2) : a ≤ c := by
  rw [← Real.sqrt_sq ha, ← Real.sqrt_sq hc]; exact Real.sqrt_le_sqrt h

/-- The root `w = H^{−1/2}` of a height `H ∈ [q, 1]`. -/
theorem exists_root {q H : ℝ} (hq : 0 < q) (hqH : q ≤ H) (hH : H ≤ 1) :
    ∃ w, 1 ≤ w ∧ H * w ^ 2 = 1 ∧ q * w ^ 2 ≤ 1 := by
  have hH0 : 0 < H := by linarith
  have hsq : Real.sqrt (1 / H) ^ 2 = 1 / H := Real.sq_sqrt (by positivity)
  refine ⟨Real.sqrt (1 / H), ?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ 1 / H := by rw [le_div_iff₀ hH0]; linarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt h1
  · rw [hsq]; field_simp
  · rw [hsq, mul_one_div, div_le_one hH0]; exact hqH

/-- The arm against a point of known height: `H_n H_v ‖a‖² ≤ H_v t²` gives `‖a‖ ≤ t w_n`. -/
theorem arm_one {Hn Hv t w : ℝ} {a : ℂ} (hHv : 0 < Hv) (hw : Hn * w ^ 2 = 1) (hw0 : 0 ≤ w) (ht : 0 ≤ t)
    (h : Hn * Hv * ‖a‖ ^ 2 ≤ Hv * t ^ 2) : ‖a‖ ≤ t * w := by
  have h1 : Hn * ‖a‖ ^ 2 ≤ t ^ 2 :=
    le_of_mul_le_mul_left (by linarith [h] : Hv * (Hn * ‖a‖ ^ 2) ≤ Hv * t ^ 2) hHv
  refine le_of_sq_le (norm_nonneg _) (mul_nonneg ht hw0) ?_
  calc ‖a‖ ^ 2 = (Hn * w ^ 2) * ‖a‖ ^ 2 := by rw [hw, one_mul]
    _ = Hn * ‖a‖ ^ 2 * w ^ 2 := by ring
    _ ≤ t ^ 2 * w ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg w)
    _ = (t * w) ^ 2 := by ring

/-- The arm against a point at least `q` away: `q w_v² ≤ X`. -/
theorem arm_two {Hn Hv q w X : ℝ} {d : ℂ} (hq : q ≤ Hn * Hv * ‖d‖ ^ 2) (h : Hn * Hv * ‖d‖ ^ 2 ≤ Hv * X)
    (hw : Hv * w ^ 2 = 1) : q * w ^ 2 ≤ X :=
  calc q * w ^ 2 ≤ Hv * X * w ^ 2 := mul_le_mul_of_nonneg_right (hq.trans h) (sq_nonneg w)
    _ = (Hv * w ^ 2) * X := by ring
    _ = X := by rw [hw, one_mul]


/-! ## The four cases in the plane -/

section PlaneSide

variable {b : ℕ → ℂ} {ρ iY iZ : ℕ} {e : ℂ} {h : ℝ}

theorem side_sub_Y (he : ‖e‖ = 1)
    (hside : ∀ k, iY ≤ k → k ≤ iZ → b k = b iY + ((((k : ℝ) - iY) / ρ : ℝ) : ℂ) * e)
    {k : ℕ} (hk1 : iY ≤ k) (hk2 : k ≤ iZ) : ‖b k - b iY‖ = ((k : ℝ) - iY) / ρ := by
  rw [hside k hk1 hk2, add_sub_cancel_left, norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (by have : (iY : ℝ) ≤ k := by exact_mod_cast hk1
                                  linarith) (Nat.cast_nonneg _))]

theorem side_sub_Z (he : ‖e‖ = 1) (hYZ : iY < iZ)
    (hside : ∀ k, iY ≤ k → k ≤ iZ → b k = b iY + ((((k : ℝ) - iY) / ρ : ℝ) : ℂ) * e)
    (hh : h = ((iZ : ℝ) - iY) / ρ) {k : ℕ} (hk1 : iY ≤ k) (hk2 : k ≤ iZ) :
    ‖b k - b iZ‖ = h - ((k : ℝ) - iY) / ρ := by
  rw [hside k hk1 hk2, side_Z hYZ hside hh,
    show b iY + ((((k : ℝ) - iY) / ρ : ℝ) : ℂ) * e - (b iY + (h : ℂ) * e) =
      ((((k : ℝ) - iY) / ρ - h : ℝ) : ℂ) * e by push_cast; ring,
    norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos, neg_sub]
  rw [hh, sub_nonpos]
  have : (k : ℝ) ≤ iZ := by exact_mod_cast hk2
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem cross_Z {Y Z p : ℂ} (hZ : Z = Y + (h : ℂ) * e) : cross e (p - Z) = cross e (p - Y) := by
  rw [hZ]; simp only [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

theorem div_rho {ρ x c : ℝ} (hρ : 0 < ρ) (h : x = c * ρ) : x / ρ = c := by rw [div_eq_iff hρ.ne']; exact h

end PlaneSide

section Plane

set_option linter.unusedSectionVars false

variable {V : Type*} {z : V → ℂ} {H : V → ℝ} {n : ℕ → V} {yv zv : V}
  {b : ℕ → ℂ} {ρ iY iZ : ℕ} {e : ℂ} {h s q : ℝ}
  (hb : ConvexAround b (6 * ρ)) (hρ : 0 < ρ) (hstep : ∀ k, ‖b (k + 1) - b k‖ = 1 / ρ) (he : ‖e‖ = 1)
  (hYZ : iY < iZ) (hZM : iZ ≤ iY + 6 * ρ)
  (hside : ∀ k, iY ≤ k → k ≤ iZ → b k = b iY + ((((k : ℝ) - iY) / ρ : ℝ) : ℂ) * e)
  (hh : h = ((iZ : ℝ) - iY) / ρ) (hiY : (iY : ℝ) = 6 * ρ - ρ * s) (hs0 : 0 ≤ s) (hs1 : s < 1)
  (hq : 5 / 8 < q) (hq1 : q < 1)
  (hcont : ∀ j, Contains b (6 * ρ) (z (n j)))
  (hHq : ∀ j, q ≤ H (n j)) (hHn : ∀ j, H (n j) ≤ 1)
  (hne : ∀ i j, i % 6 ≠ j % 6 → n i ≠ n j)
  (hdist : ∀ i j, n i ≠ n j → q ≤ H (n i) * H (n j) * ‖z (n i) - z (n j)‖ ^ 2)
  (harmN : ∀ j i, H (n j) * H (n i) * ‖z (n j) - z (n i)‖ ^ 2 ≤ H (n i) * ‖b (ρ * j) - z (n i)‖ ^ 2)
  (hzY : z yv = b iY) (hzZ : z zv = b iZ) (hHY : 0 < H yv) (hHZ : 0 < H zv)
  (harmY : ∀ j, H (n j) * H yv * ‖z (n j) - z yv‖ ^ 2 ≤ H yv * ‖b (ρ * j) - z yv‖ ^ 2)
  (harmZ : ∀ j, H (n j) * H zv * ‖z (n j) - z zv‖ ^ 2 ≤ H zv * ‖b (ρ * j) - z zv‖ ^ 2)
  (hedge : ∀ j, H (n j) * H (n (j + 1)) * ‖z (n j) - z (n (j + 1))‖ ^ 2 ≤ 1)
include hb hρ hstep he hYZ hZM hside hh hiY hs0 hs1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY hHZ harmY
  harmZ hedge

theorem plane_iZ : (iZ : ℝ) = 6 * ρ - ρ * s + ρ * h := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  rw [hh, ← hiY]; field_simp; ring

/-- **The corner is `< 107/36`** (nw2720 §2, `core2`). -/
theorem plane_lt : h < 107 / 36 := by
  have hZ := side_Z hYZ hside hh
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hL : (((iY + 6 * ρ : ℕ) : ℝ) - iZ) / ρ = 6 - h := by
    rw [hh]; push_cast; field_simp; ring
  refine core2 he hZ (fun i : Fin 6 => z (n i)) (fun i => left_side hρ hYZ hside (hcont i))
    (fun i => ?_) (fun i j hij => ?_)
  · rw [← hL]
    exact hb.focal_le (fun j => focal_vertex hb hstep he hYZ hZM hside hh j) (hcont i)
  · have hn : n i ≠ n j := hne i j (by
      rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2]; exact fun h' => hij (Fin.ext h'))
    have h1 := hdist i j hn
    have hq0 : 0 < q := by linarith
    have hi0 : 0 ≤ H (n i) := by linarith [hHq i]
    have hHH : H (n i) * H (n j) ≤ 1 := by
      calc H (n i) * H (n j) ≤ 1 * 1 := mul_le_mul (hHn i) (hHn j) (by linarith [hHq j]) zero_le_one
        _ = 1 := by ring
    have : H (n i) * H (n j) * ‖z (n i) - z (n j)‖ ^ 2 ≤ ‖z (n i) - z (n j)‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hHH
    show 1 / 2 < ‖z (n i) - z (n j)‖ ^ 2
    linarith

/-- **No nonunit anchor, near side** (nw2720 §4, `core4`). -/
theorem plane_nfwd (hs1' : 1 / 3 ≤ s) (hs2' : s ≤ 2 / 3) (hh1 : 29 / 10 ≤ h) : False := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hlt := plane_lt hb hρ hstep he hYZ hZM hside hh hiY hs0 hs1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY
    hHZ harmY harmZ hedge
  have hiZ := plane_iZ hb hρ hstep he hYZ hZM hside hh hiY hs0 hs1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ
    hHY hHZ harmY harmZ hedge
  have hZ := side_Z hYZ hside hh
  have hq0 : 0 < q := by linarith
  -- positions: `5ρ < i_Y ≤ 6ρ`, `i_Z ≤ 9ρ`
  have p1 : ρ * 5 < iY := by
    have : ((ρ * 5 : ℕ) : ℝ) < iY := by push_cast; nlinarith
    exact_mod_cast this
  have p2 : iY ≤ ρ * 6 := by
    have : (iY : ℝ) ≤ ((ρ * 6 : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have p3 : ρ * 6 ≤ iZ := by
    have : ((ρ * 6 : ℕ) : ℝ) ≤ iZ := by push_cast; nlinarith
    exact_mod_cast this
  have p4 : iZ ≤ ρ * 9 := by
    have : (iZ : ℝ) ≤ ((ρ * 9 : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  obtain ⟨w, hw1, hwH, -⟩ := exists_root hq0 (hHq 6) (hHn 6)
  have hd56 := hdist 5 6 (hne 5 6 (by norm_num))
  refine core4 (Y := b iY) (Z := b iZ) (e := e) (U := b (ρ * 5)) (V := b (ρ * 9)) (z0 := z (n 6)) (s := s)
    (h := h) (q := q) (w := w) he hZ hs1' hs2' hh1 hq hw1 ?_ ?_ ?_ ?_ ?_ (left_side hρ hYZ hside (hcont 6))
    (left_side hρ hYZ hside (hb.contains_vertex _)) ?_ ?_
  · rw [norm_sub_rev]; refine (arc_le hstep p1.le).trans_eq ?_
    rw [hiY]; push_cast; field_simp; ring
  · refine (arc_le hstep p4).trans_eq ?_
    rw [hiZ]; push_cast; field_simp; ring
  · have := arc_le (b := b) hstep (show ρ * 9 ≤ ρ * 11 by omega)
    rw [show ρ * 11 = ρ * 5 + 6 * ρ by ring, hb.periodic] at this
    refine (norm_sub_rev _ _).le.trans (this.trans_eq ?_)
    push_cast; field_simp; ring
  · have h6 := harmY 6
    rw [hzY, side_sub_Y he hside p2 p3] at h6
    have hs6 : ((ρ * 6 : ℕ) : ℝ) - iY = ρ * s := by rw [hiY]; push_cast; ring
    rw [hs6, mul_div_cancel_left₀ _ hρ'.ne'] at h6
    exact arm_one hHY hwH (by linarith) hs0 h6
  · exact arm_two hd56 (harmN 5 6) hwH
  · intro hc
    by_contra hpos; push Not at hpos
    have hle := (abs_dot_le he (b (ρ * 5) - b iY)).2
    have hU : ‖b (ρ * 5) - b iY‖ < h := by
      rw [norm_sub_rev]; refine (arc_le hstep p1.le).trans_lt ?_
      rw [hiY]; push_cast; field_simp; nlinarith
    exact absurd (ray_fwd hb hρ he hYZ hside hh p1 (by omega) hU hc) (not_le.2 hpos)
  · intro hc
    have := cap_focal (hcont 6) p1 (by rw [orient_end]; exact hc)
    rw [arc_eq hstep p1.le] at this
    rw [norm_sub_rev (z (n 6)) (b iY)] at this ⊢
    refine this.trans_eq ?_
    rw [hiY]; push_cast; field_simp; ring



/-- **No nonunit anchor, far side** (nw2720 §4 mirrored, `core4_mir`); `ℓ = ⌊h − s⌋ = 2`. -/
theorem plane_nmir {s' : ℝ} {ℓ : ℕ} (hr : h - s = ℓ + s') (hs1' : 1 / 3 ≤ s') (hs2' : s' ≤ 2 / 3)
    (hh1 : 29 / 10 ≤ h) : False := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hlt := plane_lt hb hρ hstep he hYZ hZM hside hh hiY hs0 hs1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY
    hHZ harmY harmZ hedge
  have hiZ := plane_iZ hb hρ hstep he hYZ hZM hside hh hiY hs0 hs1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ
    hHY hHZ harmY harmZ hedge
  have hl : ℓ = 2 := by
    have a : (1 : ℝ) < ℓ := by linarith
    have c : (ℓ : ℝ) < 3 := by linarith
    have : 1 < ℓ := by exact_mod_cast a
    have : ℓ < 3 := by exact_mod_cast c
    omega
  subst hl
  push_cast at hr
  have hZ := side_Z hYZ hside hh
  have hq0 : 0 < q := by linarith
  have p1 : ρ * 5 < iY := by
    have : ((ρ * 5 : ℕ) : ℝ) < iY := by push_cast; nlinarith
    exact_mod_cast this
  have p2 : iY ≤ ρ * 8 := by
    have : (iY : ℝ) ≤ ((ρ * 8 : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have p3 : ρ * 8 ≤ iZ := by
    have : ((ρ * 8 : ℕ) : ℝ) ≤ iZ := by push_cast; rw [hiZ]; nlinarith
    exact_mod_cast this
  have p4 : iZ < ρ * 9 := by
    have : (iZ : ℝ) < ((ρ * 9 : ℕ) : ℝ) := by push_cast; rw [hiZ]; nlinarith
    exact_mod_cast this
  have aU : (((ρ * 9 : ℕ) : ℝ) - iZ) / ρ = 1 - s' := div_rho hρ' (by push_cast; rw [hiZ]; linear_combination (-(ρ : ℝ)) * hr)
  have aV : ((iY : ℝ) - ((ρ * 5 : ℕ) : ℝ)) / ρ = 1 - s := div_rho hρ' (by push_cast; rw [hiY]; ring)
  obtain ⟨w, hw1, hwH, -⟩ := exists_root hq0 (hHq 8) (hHn 8)
  refine core4_mir (Y := b iY) (Z := b iZ) (e := e) (U := b (ρ * 9)) (V := b (ρ * 5)) (z0 := z (n 8)) (s := s')
    (h := h) (q := q) (w := w) he hZ hs1' hs2' hh1 hq hw1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (arc_le hstep p4.le).trans_eq aU
  · rw [norm_sub_rev]; have := arc_le hstep p1.le; rw [aV] at this; linarith
  · have := arc_le (b := b) hstep (show ρ * 9 ≤ ρ * 11 by omega)
    rw [show ρ * 11 = ρ * 5 + 6 * ρ by ring, hb.periodic] at this
    refine this.trans_eq ?_
    push_cast; field_simp; ring
  · have h8 := harmZ 8
    rw [hzZ, side_sub_Z he hYZ hside hh p2 p3] at h8
    have c : (((ρ * 8 : ℕ) : ℝ) - iY) / ρ = 2 + s := div_rho hρ' (by push_cast; rw [hiY]; ring)
    rw [c, show h - (2 + s) = s' by linarith] at h8
    exact arm_one hHZ hwH (by linarith) (by linarith) h8
  · exact arm_two (hdist 9 8 (hne 9 8 (by norm_num))) (harmN 9 8) hwH
  · rw [cross_Z hZ]; exact left_side hρ hYZ hside (hcont 8)
  · rw [cross_Z hZ]; exact left_side hρ hYZ hside (hb.contains_vertex _)
  · intro hc
    refine ray_bwd hb hρ he hYZ hside hh p4 (by omega) ?_ hc
    refine (arc_le hstep p4.le).trans_lt ?_
    rw [aU]; linarith
  · intro hc
    have := cap_focal (hcont 8) p4 hc
    rw [arc_eq hstep p4.le, aU] at this
    rw [norm_sub_rev (z (n 8)) (b iZ)] at this ⊢
    linarith

/-- **No unit anchor, near side** (nw2720 §§6–7, `core67`): `A = 1`, `s = 0`, `n_6 = Y`. -/
theorem plane_ufwd (hs : s = 0) (hn6 : n 6 = yv) (hHY1 : H yv = 1) (hh1 : 13 / 5 ≤ h) : False := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hlt := plane_lt hb hρ hstep he hYZ hZM hside hh hiY hs0 hs1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY
    hHZ harmY harmZ hedge
  have hiZ := plane_iZ hb hρ hstep he hYZ hZM hside hh hiY hs0 hs1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ
    hHY hHZ harmY harmZ hedge
  subst hs
  have hZ := side_Z hYZ hside hh
  have hq0 : 0 < q := by linarith
  have p1 : ρ * 5 < iY := by
    have : ((ρ * 5 : ℕ) : ℝ) < iY := by push_cast; nlinarith
    exact_mod_cast this
  have p2 : iY ≤ ρ * 8 := by
    have : (iY : ℝ) ≤ ((ρ * 8 : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have p3 : ρ * 8 ≤ iZ := by
    have : ((ρ * 8 : ℕ) : ℝ) ≤ iZ := by push_cast; rw [hiZ]; nlinarith
    exact_mod_cast this
  have p4 : iZ < ρ * 9 := by
    have : (iZ : ℝ) < ((ρ * 9 : ℕ) : ℝ) := by push_cast; rw [hiZ]; nlinarith
    exact_mod_cast this
  have aD : ((iY : ℝ) - ((ρ * 5 : ℕ) : ℝ)) / ρ = 1 := div_rho hρ' (by push_cast; rw [hiY]; ring)
  have aE : (((ρ * 9 : ℕ) : ℝ) - iZ) / ρ = 1 - (h - 2) := div_rho hρ' (by push_cast; rw [hiZ]; ring)
  obtain ⟨w1, hw1, hw1H, hw1'⟩ := exists_root hq0 (hHq 7) (hHn 7)
  obtain ⟨w2, hw2, hw2H, hw2'⟩ := exists_root hq0 (hHq 8) (hHn 8)
  refine core67 (Y := b iY) (Z := b iZ) (e := e) (D := b (ρ * 5)) (E := b (ρ * 9)) (z1 := z (n 7))
    (z2 := z (n 8)) (α := h - 2) (q := q) (w1 := w1) (w2 := w2) he (by rw [hZ]; push_cast; ring)
    (by linarith) (by linarith) hq hq1 ?_ ?_ ?_ hw1 hw1' ?_ ?_ ?_ (left_side hρ hYZ hside (hcont 7))
    (left_side hρ hYZ hside (hb.contains_vertex _)) ?_ ?_ hw2 hw2' ?_ ?_ ?_ ?_ ?_ ?_
  · rw [norm_sub_rev]; exact (arc_le hstep p1.le).trans_eq aD
  · exact (arc_le hstep p4.le).trans_eq aE
  · have := arc_le (b := b) hstep (show ρ * 9 ≤ ρ * 11 by omega)
    rw [show ρ * 11 = ρ * 5 + 6 * ρ by ring, hb.periodic] at this
    refine (norm_sub_rev _ _).le.trans (this.trans_eq ?_)
    push_cast; field_simp; ring
  · have := hdist 7 6 (hne 7 6 (by norm_num))
    rw [hn6, hHY1, hzY, mul_one] at this
    calc q * w1 ^ 2 ≤ H (n 7) * ‖z (n 7) - b iY‖ ^ 2 * w1 ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = (H (n 7) * w1 ^ 2) * ‖z (n 7) - b iY‖ ^ 2 := by ring
      _ = _ := by rw [hw1H, one_mul]
  · have := hedge 6
    rw [hn6, hHY1, hzY, one_mul, norm_sub_rev] at this
    have := arm_one (Hv := 1) one_pos hw1H (by linarith) zero_le_one (by rw [mul_one, one_mul, one_pow]; exact this)
    linarith
  · exact arm_two (hdist 5 7 (hne 5 7 (by norm_num))) (harmN 5 7) hw1H
  · intro hc
    refine ray_fwd hb hρ he hYZ hside hh p1 (by omega) ?_ hc
    rw [norm_sub_rev]; refine (arc_le hstep p1.le).trans_lt ?_
    rw [aD]; linarith
  · intro hc
    have := cap_focal (hcont 7) p1 (by rw [orient_end]; exact hc)
    rw [arc_eq hstep p1.le, aD, norm_sub_rev (z (n 7)) (b iY)] at this
    rw [norm_sub_rev (z (n 7)) (b iY)]; exact this
  · have h8 := harmZ 8
    rw [hzZ, side_sub_Z he hYZ hside hh p2 p3] at h8
    have c : (((ρ * 8 : ℕ) : ℝ) - iY) / ρ = 2 := div_rho hρ' (by push_cast; rw [hiY]; ring)
    rw [c] at h8
    exact arm_one hHZ hw2H (by linarith) (by linarith) h8
  · exact arm_two (hdist 9 8 (hne 9 8 (by norm_num))) (harmN 9 8) hw2H
  · rw [cross_Z hZ]; exact left_side hρ hYZ hside (hcont 8)
  · rw [cross_Z hZ]; exact left_side hρ hYZ hside (hb.contains_vertex _)
  · intro hc
    refine ray_bwd hb hρ he hYZ hside hh p4 (by omega) ?_ hc
    refine (arc_le hstep p4.le).trans_lt ?_
    rw [aE]; linarith
  · intro hc
    have := cap_focal (hcont 8) p4 hc
    rw [arc_eq hstep p4.le, aE] at this
    rw [norm_sub_rev (z (n 8)) (b iZ)] at this ⊢
    linarith

/-- **No unit anchor, far side** (nw2720 §§6–7 mirrored, `core67_mir`): `B = 1`, `h − s = ℓ = 2`, `n_8 = Z`. -/
theorem plane_umir {ℓ : ℕ} (hr : h - s = ℓ) (hn : n (ℓ + 6) = zv) (hHZ1 : H zv = 1) (hh1 : 13 / 5 ≤ h) :
    False := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hlt := plane_lt hb hρ hstep he hYZ hZM hside hh hiY hs0 hs1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY
    hHZ harmY harmZ hedge
  have hiZ := plane_iZ hb hρ hstep he hYZ hZM hside hh hiY hs0 hs1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ
    hHY hHZ harmY harmZ hedge
  have hl : ℓ = 2 := by
    have a : (1 : ℝ) < ℓ := by linarith
    have c : (ℓ : ℝ) < 3 := by linarith
    have : 1 < ℓ := by exact_mod_cast a
    have : ℓ < 3 := by exact_mod_cast c
    omega
  subst hl
  push_cast at hr
  have hZ := side_Z hYZ hside hh
  have hq0 : 0 < q := by linarith
  have p1 : ρ * 5 < iY := by
    have : ((ρ * 5 : ℕ) : ℝ) < iY := by push_cast; nlinarith
    exact_mod_cast this
  have p4' : iZ = ρ * 8 := by
    have : (iZ : ℝ) = ((ρ * 8 : ℕ) : ℝ) := by push_cast; rw [hiZ]; linear_combination (ρ : ℝ) * hr
    exact_mod_cast this
  have p4 : iZ < ρ * 9 := by rw [p4']; omega
  have aD : (((ρ * 9 : ℕ) : ℝ) - iZ) / ρ = 1 := div_rho hρ' (by rw [p4']; push_cast; ring)
  have aE : ((iY : ℝ) - ((ρ * 5 : ℕ) : ℝ)) / ρ = 1 - s := div_rho hρ' (by push_cast; rw [hiY]; ring)
  obtain ⟨w1, hw1, hw1H, hw1'⟩ := exists_root hq0 (hHq 7) (hHn 7)
  obtain ⟨w2, hw2, hw2H, hw2'⟩ := exists_root hq0 (hHq 6) (hHn 6)
  refine core67_mir (Y := b iY) (Z := b iZ) (e := e) (D := b (ρ * 9)) (E := b (ρ * 5)) (z1 := z (n 7))
    (z2 := z (n 6)) (α := s) (q := q) (w1 := w1) (w2 := w2) he (by rw [hZ, show h = 2 + s by linarith])
    (by linarith) hs1 hq hq1 ?_ ?_ ?_ hw1 hw1' ?_ ?_ ?_ ?_ ?_ ?_ ?_ hw2 hw2' ?_ ?_
    (left_side hρ hYZ hside (hcont 6)) (left_side hρ hYZ hside (hb.contains_vertex _)) ?_ ?_
  · exact (arc_le hstep p4.le).trans_eq aD
  · rw [norm_sub_rev]; exact (arc_le hstep p1.le).trans_eq aE
  · have := arc_le (b := b) hstep (show ρ * 9 ≤ ρ * 11 by omega)
    rw [show ρ * 11 = ρ * 5 + 6 * ρ by ring, hb.periodic] at this
    refine this.trans_eq ?_
    push_cast; field_simp; ring
  · have := hdist 7 8 (hne 7 8 (by norm_num))
    rw [hn, hHZ1, hzZ, mul_one] at this
    calc q * w1 ^ 2 ≤ H (n 7) * ‖z (n 7) - b iZ‖ ^ 2 * w1 ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = (H (n 7) * w1 ^ 2) * ‖z (n 7) - b iZ‖ ^ 2 := by ring
      _ = _ := by rw [hw1H, one_mul]
  · have := hedge 7
    rw [hn, hHZ1, hzZ, mul_one] at this
    have := arm_one (Hv := 1) one_pos hw1H (by linarith) zero_le_one (by rw [mul_one, one_mul, one_pow]; exact this)
    linarith
  · exact arm_two (hdist 9 7 (hne 9 7 (by norm_num))) (harmN 9 7) hw1H
  · rw [cross_Z hZ]; exact left_side hρ hYZ hside (hcont 7)
  · rw [cross_Z hZ]; exact left_side hρ hYZ hside (hb.contains_vertex _)
  · intro hc
    refine ray_bwd hb hρ he hYZ hside hh p4 (by omega) ?_ hc
    refine (arc_le hstep p4.le).trans_lt ?_
    rw [aD]; linarith
  · intro hc
    have := cap_focal (hcont 7) p4 hc
    rw [arc_eq hstep p4.le, aD] at this
    rw [norm_sub_rev (z (n 7)) (b iZ)] at this ⊢
    linarith
  · have h6 := harmY 6
    rw [hzY, side_sub_Y he hside (by
      have : (iY : ℝ) ≤ ((ρ * 6 : ℕ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast this) (by rw [p4']; omega)] at h6
    have c : (((ρ * 6 : ℕ) : ℝ) - iY) / ρ = s := div_rho hρ' (by push_cast; rw [hiY]; ring)
    rw [c] at h6
    exact arm_one hHY hw2H (by linarith) hs0 h6
  · exact arm_two (hdist 5 6 (hne 5 6 (by norm_num))) (harmN 5 6) hw2H
  · intro hc
    refine ray_fwd hb hρ he hYZ hside hh p1 (by omega) ?_ hc
    rw [norm_sub_rev]; refine (arc_le hstep p1.le).trans_lt ?_
    rw [aE]; linarith
  · intro hc
    have := cap_focal (hcont 6) p1 (by rw [orient_end]; exact hc)
    rw [arc_eq hstep p1.le, aE] at this
    rw [norm_sub_rev (z (n 6)) (b iY)] at this ⊢
    linarith

end Plane


/-! ## No anchor -/

section NoAnchor

variable {N : Net} {R : RivinWitness N}

/-- The labels along the line `Y₀ + j X` at a vertex of degree six: distinct mod 6, periodic mod 6. -/
theorem line_arc (hN : N.ClosedOriented) {X Y₀ : Z2} (hXY : det2 X Y₀ = 1) (j : ℕ) :
    (N.linkIter (R.lab X) (R.lab Y₀) j, N.linkIter (R.lab X) (R.lab Y₀) (j + 1)) ∈ N.linkArcs (R.lab X) := by
  have := arc_line (R := R) hN hXY j
  rwa [lab_line hN hXY j, lab_line hN hXY (j + 1)] at this

theorem line_period (hN : N.ClosedOriented) {X Y₀ : Z2} (hXY : det2 X Y₀ = 1)
    (hL : N.linkCycleB (R.lab X) = true) (hd : N.deg (R.lab X) = 6) (j : ℕ) :
    N.linkIter (R.lab X) (R.lab Y₀) (j + 6) = N.linkIter (R.lab X) (R.lab Y₀) j := by
  have hp := (linkIter_exact_period hN hL (line_arc (R := R) hN hXY j)).1
  rw [length_linkArcs hN, hd] at hp
  rw [linkIter_add, hp]

theorem line_ne (hN : N.ClosedOriented) {X Y₀ : Z2} (hXY : det2 X Y₀ = 1)
    (hL : N.linkCycleB (R.lab X) = true) (hd : N.deg (R.lab X) = 6) {i j : ℕ} (hij : i % 6 ≠ j % 6) :
    N.linkIter (R.lab X) (R.lab Y₀) i ≠ N.linkIter (R.lab X) (R.lab Y₀) j := by
  have key : ∀ i j, i < j → i % 6 ≠ j % 6 →
      N.linkIter (R.lab X) (R.lab Y₀) i ≠ N.linkIter (R.lab X) (R.lab Y₀) j := by
    intro i j hlt hm
    rw [show j = i + (j - i) by omega, linkIter_add]
    exact (linkIter_ne hN hL (line_arc (R := R) hN hXY i) (by rw [hd]; omega)).symm
  rcases lt_trichotomy i j with h | h | h
  · exact key i j h hij
  · exact absurd (h ▸ rfl) hij
  · exact (key j i h hij.symm).symm

/-- **No anchor face** (nw2720 §§2, 4, 6, 7). In the first proof's situation (`q` the least `−⟨u, v⟩`, with
`5/8 < q < 1`), no face of `T` has `exists_anchor`'s conclusion. -/
theorem no_anchor (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 5 / 8 < q)
    (hq1 : q < 1) :
    ¬ ∃ t ∈ R.T, ∃ i < 3, 0 ≤ defect (tlam R t i) (tlam R t (i + 2)) (tlam R t (i + 1)) ∧
      tlam R t i ≤ tlam R t (i + 1) ∧ tlam R t (i + 2) ≤ tlam R t (i + 1) ∧
      13 * tlam R t i * tlam R t (i + 2) ≤ 5 * tlam R t (i + 1) ∧
      (2 ≤ tlam R t i → 2 ≤ tlam R t (i + 2) → 36 * tlam R t (i + 1) < 107 * tlam R t i * tlam R t (i + 2) →
        (min (tlam R t i) (tlam R t (i + 2)) = 2 ∨ min (tlam R t i) (tlam R t (i + 2)) = 3) ∧
          29 * tlam R t i * tlam R t (i + 2) ≤ 10 * tlam R t (i + 1)) := by
  rintro ⟨t, htT, i, -, -, -, -, h13, hnon⟩
  set F : TFace R := TFace.ofT t htT i with hFdef
  have hA0 := tlam_pos R htT i
  have hB0 := tlam_pos R htT (i + 2)
  have hC0 := tlam_pos R htT (i + 1)
  -- the face and its chart
  obtain ⟨x, hx⟩ : ∃ x, F.labs.1 = x := ⟨_, rfl⟩
  have hyx : F.labs.2.1 ≠ x := by rw [← hx]; exact (ell_ne_x F 0).symm
  have hell1 : ell F 1 = F.labs.2.2 := (fseq_far F 0).symm
  have hzx : F.labs.2.2 ≠ x := by rw [← hx, ← hell1]; exact (ell_ne_x F 1).symm
  have hlX : R.lab F.pts.1 = x := F.lab_pts.1.trans hx
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hyx
  obtain ⟨Y₀, hXY, h0, h1⟩ := exists_aligned F
  obtain ⟨g, hd, -, hstep, -, hcon, harm⟩ := cusp_from hN hP hF F Y₀ hx hXY h0
  have hρ := rhoF_pos F hXY
  have hκ := kposD_eq F hXY
  have hdrop : fanB F Y₀ 0 - fanB F Y₀ 1 =
      (tlam R t (i + 1) : ℝ) / ((tlam R t i : ℝ) * tlam R t (i + 2)) := face_drop F hXY
  have hc0 : (fun j => cpt F e₁ e₂ j - g) 0 = chart (R.vec x) e₁ e₂ (R.vec F.labs.2.1) - g := by
    simp only [cpt, hx]; rfl
  have hc1 : (fun j => cpt F e₁ e₂ j - g) 1 = chart (R.vec x) e₁ e₂ (R.vec F.labs.2.2) - g := by
    simp only [cpt, hx, hell1]
  generalize (fun j => cpt F e₁ e₂ j - g) = c at hd hstep hcon harm hc0 hc1
  generalize kposD F Y₀ = κ at hd hstep hcon harm hκ
  generalize rhoF F = ρ at hd hstep hcon harm hκ hρ
  generalize hsdef : fanB F Y₀ 0 = s at h0 h1 hκ hdrop
  generalize hhdef : (tlam R t (i + 1) : ℝ) / ((tlam R t i : ℝ) * tlam R t (i + 2)) = h at hdrop
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hAr : (0 : ℝ) < tlam R t i := by exact_mod_cast hA0
  have hBr : (0 : ℝ) < tlam R t (i + 2) := by exact_mod_cast hB0
  have hh13 : 13 / 5 ≤ h := by
    rw [← hhdef, le_div_iff₀ (mul_pos hAr hBr)]
    have : ((13 * tlam R t i * tlam R t (i + 2) : ℤ) : ℝ) ≤ ((5 * tlam R t (i + 1) : ℤ) : ℝ) := by exact_mod_cast h13
    push_cast at this; linarith
  -- positions
  set nn := nper R x
  have hb := hd.convexAround
  have hM0 := hb.pos
  have hdeg1 : 1 ≤ N.deg x := Nat.pos_of_ne_zero fun h' => by rw [h', zero_mul] at hM0; exact lt_irrefl 0 hM0
  have hkn : κ nn = κ 0 + ((N.deg x * ρ : ℕ) : ℤ) := by have := hd.kper 0; rwa [zero_add] at this
  have hkn1 : κ (nn + 1) = κ 1 + ((N.deg x * ρ : ℕ) : ℤ) := by have := hd.kper 1; rwa [add_comm 1 nn] at this
  have hk0 := hκ 0
  have hk1 := hκ 1
  rw [hsdef] at hk0
  have hdegr : (1 : ℝ) ≤ N.deg x := by exact_mod_cast hdeg1
  have hnn0 : 0 ≤ κ nn := by
    have : (0 : ℝ) ≤ (κ nn : ℝ) := by
      rw [hkn]; push_cast; rw [hk0]
      nlinarith [mul_pos hρ' (sub_pos.2 h1), mul_le_mul_of_nonneg_right hdegr hρ'.le]
    exact_mod_cast this
  have hmono := hd.mono nn
  have hnn1 : 0 ≤ κ (nn + 1) := le_trans hnn0 hmono.le
  obtain ⟨iY, hiY⟩ : ∃ iY : ℕ, (iY : ℤ) = κ nn := ⟨_, Int.toNat_of_nonneg hnn0⟩
  obtain ⟨iZ, hiZ⟩ : ∃ iZ : ℕ, (iZ : ℤ) = κ (nn + 1) := ⟨_, Int.toNat_of_nonneg hnn1⟩
  have hYZ : iY < iZ := by omega
  have hZM : iZ ≤ iY + N.deg x * ρ := by
    have := hd.strictMono.monotone (show nn + 1 ≤ nn + nn by have := hd.pos; omega)
    have h2 := hd.kper nn
    push_cast at h2 ⊢; omega
  have hiYr : (iY : ℝ) = (κ nn : ℝ) := by exact_mod_cast hiY
  have hiZr : (iZ : ℝ) = (κ (nn + 1) : ℝ) := by exact_mod_cast hiZ
  have hcY : sample c κ iY = c 0 := by
    have := hd.sample_corner nn hnn0
    rw [show (κ nn).toNat = iY by omega] at this
    rw [this]; have := hd.cper 0; rwa [zero_add] at this
  have hcZ : sample c κ iZ = c 1 := by
    have := hd.sample_corner (nn + 1) hnn1
    rw [show (κ (nn + 1)).toNat = iZ by omega] at this
    rw [this]; have := hd.cper 1; rwa [add_comm 1 nn] at this
  have hlin : ∀ k, iY ≤ k → k ≤ iZ → sample c κ k = sample c κ iY +
      ((((k : ℝ) - iY) / ((iZ : ℝ) - iY) : ℝ) : ℂ) * (sample c κ iZ - sample c κ iY) := by
    intro k hk1 hk2
    rw [hd.sample_eq nn k (by omega) (by omega), hcY, hcZ, onSide]
    have e1 := hd.cper 0
    have e2 := hd.cper 1
    rw [zero_add] at e1; rw [add_comm 1 nn] at e2
    rw [e1, e2]; congr 2
    simp only [tpar]; rw [hiYr, hiZr]; push_cast; ring
  obtain ⟨e, he, hside⟩ := exists_dir hρ hstep hYZ hlin
  have hh : h = ((iZ : ℝ) - iY) / ρ := by
    rw [hiYr, hiZr, hkn, hkn1]; push_cast; rw [hk0, hk1, ← hdrop]
    rw [eq_div_iff hρ'.ne']; ring
  -- degree six
  have hdeg : N.deg x = 6 := by
    have a := arc_le hstep hZM
    rw [hb.periodic iY, norm_sub_rev, side_norm hYZ he hside hh, le_div_iff₀ hρ'] at a
    have hh' : h * ρ = (iZ : ℝ) - iY := by rw [hh]; field_simp
    push_cast at a
    have h2 : 2 * h ≤ N.deg x := by
      by_contra hc; push Not at hc; nlinarith
    have hle : N.deg x ≤ 6 := (deg_le_maxDeg x).trans hM
    have h5 : (5 : ℝ) < N.deg x := by linarith
    have : 5 < N.deg x := by exact_mod_cast h5
    omega
  rw [hdeg] at hb hcon hZM
  have hiY6 : (iY : ℝ) = 6 * ρ - ρ * s := by
    rw [hiYr, hkn, hdeg]; push_cast; rw [hk0]; ring
  -- the chart data
  have hX : R.lab F.pts.1 = x := hlX
  set n : ℕ → Fin N.V := fun j => N.linkIter x (R.lab Y₀) j with hndef
  have hn_arc : ∀ j, (n j, n (j + 1)) ∈ N.linkArcs x := fun j => by
    have := line_arc (R := R) hN hXY j; rwa [hX] at this
  have hnx : ∀ j, n j ≠ x := fun j => ((ne_of_mem_linkArcs hN (hn_arc j)).1).symm
  have hper : ∀ j, n (j + 6) = n j := fun j => by
    have := line_period (R := R) hN hXY (by rw [hX]; exact hL x) (by rw [hX]; exact hdeg) j
    rwa [hX] at this
  have hne : ∀ i j, i % 6 ≠ j % 6 → n i ≠ n j := fun i j hij => by
    have := line_ne (R := R) hN hXY (by rw [hX]; exact hL x) (by rw [hX]; exact hdeg) hij
    rwa [hX] at this
  set z : Fin N.V → ℂ := fun v => chart (R.vec x) e₁ e₂ (R.vec v) - g with hzdef
  set H : Fin N.V → ℝ := fun v => ht (R.vec x) (R.vec v) with hHdef
  have hmk : ∀ u v, u ≠ x → v ≠ x → -mink (R.vec u) (R.vec v) = H u * H v * ‖z u - z v‖ ^ 2 := by
    intro u v hu hv
    rw [hF.neg_mink_chart (R.null u) (R.null v) (ht_pos R hu).ne' (ht_pos R hv).ne']
    simp only [hzdef, hHdef, sub_sub_sub_cancel_right]
  have hH := hingeCmp_of_poly hP
  have hHq : ∀ j, q ≤ H (n j) := fun j => hmin (n j) x (hnx j)
  have hHn : ∀ j, H (n j) ≤ 1 := fun j => by
    have := edge_upper hH hN (hL x) (dedges_of_mem_linkArcs (hn_arc j)).1 (by rw [hdeg]; norm_num)
    simp only [hHdef, ht]; rw [mink_comm]; exact this
  have hdist : ∀ i j, n i ≠ n j → q ≤ H (n i) * H (n j) * ‖z (n i) - z (n j)‖ ^ 2 := fun i j hij => by
    rw [← hmk _ _ (hnx i) (hnx j)]; exact hmin _ _ hij
  have harmN : ∀ j i, H (n j) * H (n i) * ‖z (n j) - z (n i)‖ ^ 2 ≤ H (n i) * ‖sample c κ (ρ * j) - z (n i)‖ ^ 2 :=
    fun j i => by rw [← hmk _ _ (hnx j) (hnx i)]; exact harm j (n i) (hnx i)
  have harmY : ∀ j, H (n j) * H F.labs.2.1 * ‖z (n j) - z F.labs.2.1‖ ^ 2 ≤
      H F.labs.2.1 * ‖sample c κ (ρ * j) - z F.labs.2.1‖ ^ 2 :=
    fun j => by rw [← hmk _ _ (hnx j) hyx]; exact harm j _ hyx
  have harmZ : ∀ j, H (n j) * H F.labs.2.2 * ‖z (n j) - z F.labs.2.2‖ ^ 2 ≤
      H F.labs.2.2 * ‖sample c κ (ρ * j) - z F.labs.2.2‖ ^ 2 :=
    fun j => by rw [← hmk _ _ (hnx j) hzx]; exact harm j _ hzx
  have hedge : ∀ j, H (n j) * H (n (j + 1)) * ‖z (n j) - z (n (j + 1))‖ ^ 2 ≤ 1 := fun j => by
    have hd' := (dedges_of_mem_linkArcs (hn_arc j)).2.1
    rw [← hmk _ _ (hnx j) (hnx (j + 1))]
    exact edge_upper hH hN (hL _) hd' (deg_ne_zero_of_dedge hN hd')
  have hzY : z F.labs.2.1 = sample c κ iY := by rw [hcY, hc0]
  have hzZ : z F.labs.2.2 = sample c κ iZ := by rw [hcZ, hc1]
  have hHY := ht_pos R hyx
  have hHZ := ht_pos R hzx
  have hcont : ∀ j, Contains (sample c κ) (6 * ρ) (z (n j)) := fun j => hcon (n j) (hnx j)
  -- the four cases
  have hlt := plane_lt (z := z) (H := H) (n := n) (yv := F.labs.2.1) (zv := F.labs.2.2) hb hρ hstep he hYZ hZM
    hside hh hiY6 h0 h1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY hHZ harmY harmZ hedge
  by_cases hA1 : tlam R t i = 1
  · obtain ⟨hs, hY⟩ := unit_near F hXY (by rw [hsdef]; exact h0) (by rw [hsdef]; exact h1) hA1
    rw [hsdef] at hs
    have hn6 : n 6 = F.labs.2.1 := by
      rw [hper 0]; show N.linkIter x (R.lab Y₀) 0 = _
      rw [← hY]; exact F.lab_pts.2.1
    have hHY1 : H F.labs.2.1 = 1 := by
      have := neg_mink_tlam R htT i
      rw [hA1] at this
      simp only [hHdef, ht]; rw [mink_comm, ← hx]; simpa using this
    exact plane_ufwd (z := z) (H := H) (n := n) (yv := F.labs.2.1) (zv := F.labs.2.2) hb hρ hstep he hYZ hZM
      hside hh hiY6 h0 h1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY hHZ harmY harmZ hedge hs hn6 hHY1 hh13
  by_cases hB1 : tlam R t (i + 2) = 1
  · obtain ⟨hr, hZv⟩ := unit_far F hXY hB1
    have hrs : h - s = (det2 Y₀ F.pts.2.2 : ℝ) := by rw [← hr]; linarith
    have hm0 : 0 ≤ det2 Y₀ F.pts.2.2 := by
      have : (0 : ℝ) ≤ det2 Y₀ F.pts.2.2 := by rw [← hrs]; linarith
      exact_mod_cast this
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, (ℓ : ℤ) = det2 Y₀ F.pts.2.2 := ⟨_, Int.toNat_of_nonneg hm0⟩
    have hr' : h - s = ℓ := by rw [hrs, ← hℓ]; rfl
    have hnℓ : n (ℓ + 6) = F.labs.2.2 := by
      rw [hper ℓ]; show N.linkIter x (R.lab Y₀) ℓ = _
      rw [← F.lab_pts.2.2, hZv, R.farey.neg, ← hℓ, lab_line hN hXY ℓ, hX]
    have hHZ1 : H F.labs.2.2 = 1 := by
      have := neg_mink_tlam R htT (i + 2)
      rw [hB1, show i + 2 = i + 1 + 1 from rfl, rot3_iter_succ, rot3_iter_succ] at this
      simp only [hHdef, ht, ← hx]; simpa [rot3] using this
    exact plane_umir (z := z) (H := H) (n := n) (yv := F.labs.2.1) (zv := F.labs.2.2) hb hρ hstep he hYZ hZM
      hside hh hiY6 h0 h1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY hHZ harmY harmZ hedge hr' hnℓ hHZ1 hh13
  have hA2 : 2 ≤ tlam R t i := by omega
  have hB2 : 2 ≤ tlam R t (i + 2) := by omega
  have h36 : 36 * tlam R t (i + 1) < 107 * tlam R t i * tlam R t (i + 2) := by
    have : (tlam R t (i + 1) : ℝ) < 107 / 36 * ((tlam R t i : ℝ) * tlam R t (i + 2)) := by
      rw [← div_lt_iff₀ (mul_pos hAr hBr), hhdef]; exact hlt
    have : ((36 * tlam R t (i + 1) : ℤ) : ℝ) < ((107 * tlam R t i * tlam R t (i + 2) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  obtain ⟨hm23, h29⟩ := hnon hA2 hB2 h36
  have hh29 : 29 / 10 ≤ h := by
    rw [← hhdef, le_div_iff₀ (mul_pos hAr hBr)]
    have : ((29 * tlam R t i * tlam R t (i + 2) : ℤ) : ℝ) ≤ ((10 * tlam R t (i + 1) : ℤ) : ℝ) := by
      exact_mod_cast h29
    push_cast at this; linarith
  rcases le_total (tlam R t i) (tlam R t (i + 2)) with hAB | hAB
  · rw [min_eq_left hAB] at hm23
    obtain ⟨hs1, hs2⟩ := nonunit_near F hXY (by rw [hsdef]; exact h0) (by rw [hsdef]; exact h1) hA2
      (show tlam R t i ≤ 3 by omega)
    rw [hsdef] at hs1 hs2
    exact plane_nfwd (z := z) (H := H) (n := n) (yv := F.labs.2.1) (zv := F.labs.2.2) hb hρ hstep he hYZ hZM
      hside hh hiY6 h0 h1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY hHZ harmY harmZ hedge hs1 hs2 hh29
  · rw [min_eq_right hAB] at hm23
    obtain ⟨hs1, hs2⟩ := nonunit_far F hXY hB2 (show tlam R t (i + 2) ≤ 3 by omega)
    have hs1' : (1 : ℝ) / 3 ≤ ((det2 Y₀ F.pts.2.2 % tlam R t (i + 2) : ℤ) : ℝ) / tlam R t (i + 2) := hs1
    have hs2' : ((det2 Y₀ F.pts.2.2 % tlam R t (i + 2) : ℤ) : ℝ) / tlam R t (i + 2) ≤ 2 / 3 := hs2
    have hr : h - s = ((det2 Y₀ F.pts.2.2 / tlam R t (i + 2) : ℤ) : ℝ) +
        ((det2 Y₀ F.pts.2.2 % tlam R t (i + 2) : ℤ) : ℝ) / tlam R t (i + 2) :=
      (by linarith : h - s = -fanB F Y₀ 1).trans (far_split F (Y₀ := Y₀))
    generalize det2 Y₀ F.pts.2.2 / tlam R t (i + 2) = ℓz at hr
    have hℓ0 : 0 ≤ ℓz := by
      have : (-1 : ℝ) < ℓz := by linarith
      have : (-1 : ℤ) < ℓz := by exact_mod_cast this
      omega
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, (ℓ : ℤ) = ℓz := ⟨_, Int.toNat_of_nonneg hℓ0⟩
    have hr' : h - s = ℓ + ((det2 Y₀ F.pts.2.2 % tlam R t (i + 2) : ℤ) : ℝ) / tlam R t (i + 2) := by
      rw [hr, ← hℓ, Int.cast_natCast]
    exact plane_nmir (z := z) (H := H) (n := n) (yv := F.labs.2.1) (zv := F.labs.2.2) hb hρ hstep he hYZ hZM
      hside hh hiY6 h0 h1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY hHZ harmY harmZ hedge hr' hs1' hs2' hh29

end NoAnchor

end

end IdealPrime
