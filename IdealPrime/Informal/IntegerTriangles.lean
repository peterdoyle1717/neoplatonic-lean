import IdealPrime.RangeCore
import IdealPrime.Faces
import IdealPrime.Support
import IdealPrime.Informal.TwoViews

/-!
# §5. Integer triangles

The corner of a triangle of `T` in the chart at its vertex, and the three plane arguments of §5: `h < 2.912`, `a ≥ 2`
impossible, `a = 1` with `h ≥ 13/5` impossible. The chart tools below (`no_return_chord_i` to `div_rho`) are copies of
the polygon and face tools of `IdealPrime/Anchor.lean`, which is outside the module allowlist because it holds the
first proof's `no_anchor`; the copies omit `focal_vertex` and `core4_mir`, and the focal and cap bounds come from the
cap fact (Perimeter.lean) instead of `focal_le`/`cap_focal`.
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
theorem no_return_chord_i {k m m' : ℕ} (hkm : k < m) (hmm : m < m') (hm' : m' < k + M)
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
theorem exists_in_period_i (a j : ℕ) : ∃ j', a ≤ j' ∧ j' < a + M ∧ b j' = b j := by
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

end

end IdealPrime

namespace IdealPrime.Informal

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset
open scoped Real

noncomputable section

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
  exact hb.no_return_chord_i hk hYZ hkM (cross_YZ hb hρ hYZ hside hh) (t := dot (b k - b iY) e / h)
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
  refine hb.no_return_chord_i (k := k) (m := iY + M) (m' := iZ + M) hk2 (by omega) (by omega)
    (by rw [hY, hZ']; exact cross_YZ hb hρ hYZ hside hh) (t := dot (b k - b iY) e / h)
    (div_nonneg (by linarith) hh0.le) ((div_le_one hh0).2 (by linarith)) ?_
  rw [hY, hZ', ← hp]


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
  rw [fanCoord, (TFace.det_A F)]

theorem fanB_one (F : TFace R) (Y₀ : Z2) :
    fanB F Y₀ 1 = -((det2 Y₀ F.pts.2.2 : ℝ) / tlam R F.t (F.i + 2)) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, fanB_succ]
  show fanCoord F.pts.1 Y₀ F.pts.2.2 = _
  rw [fanCoord, det2_comm F.pts.2.2 F.pts.1, (TFace.det_B F)]; push_cast; rw [div_neg]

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
      rw [← (TFace.det_A F)]; simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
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
  rw [coord_split hXY F.pts.2.1 k, (TFace.det_A F), hA, hn]; ring

/-- **A nonunit near side** of length 2 or 3: `s ∈ [1/3, 2/3]`. -/
theorem nonunit_near (hA2 : 2 ≤ tlam R F.t F.i) (hA3 : tlam R F.t F.i ≤ 3) :
    1 / 3 ≤ fanB F Y₀ 0 ∧ fanB F Y₀ 0 ≤ 2 / 3 := by
  obtain ⟨a, c⟩ := num_bounds F h0 h1
  have hn : det2 Y₀ F.pts.2.1 ≠ 0 := fun hn => by
    have := natAbs_eq_one_of_dvd hXY F.primitive.2.1 (by rw [hn]; exact dvd_zero _)
    rw [(TFace.det_A F)] at this; omega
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
  rw [coord_split hXY F.pts.2.2 k, det2_comm F.pts.2.2 F.pts.1, (TFace.det_B F), hB]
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
      rw [det2_comm F.pts.2.2 F.pts.1, (TFace.det_B F), neg_dvd]; exact Int.dvd_of_emod_eq_zero hn
    have := natAbs_eq_one_of_dvd hXY F.primitive.2.2 hd
    rw [det2_comm F.pts.2.2 F.pts.1, (TFace.det_B F)] at this; omega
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

/-- **(3.3)** in the form §5 uses: the arm against a point of known height, `H_n H_v ‖a‖² ≤ H_v t²` gives
`‖a‖ ≤ t w_n` (`|z_i − Y| ≤ ℓ w_i`, with `t = ℓ`). -/
theorem arm_one {Hn Hv t w : ℝ} {a : ℂ} (hHv : 0 < Hv) (hw : Hn * w ^ 2 = 1) (hw0 : 0 ≤ w) (ht : 0 ≤ t)
    (h : Hn * Hv * ‖a‖ ^ 2 ≤ Hv * t ^ 2) : ‖a‖ ≤ t * w := by
  have h1 : Hn * ‖a‖ ^ 2 ≤ t ^ 2 :=
    le_of_mul_le_mul_left (by linarith [h] : Hv * (Hn * ‖a‖ ^ 2) ≤ Hv * t ^ 2) hHv
  refine le_of_sq_le (norm_nonneg _) (mul_nonneg ht hw0) ?_
  calc ‖a‖ ^ 2 = (Hn * w ^ 2) * ‖a‖ ^ 2 := by rw [hw, one_mul]
    _ = Hn * ‖a‖ ^ 2 * w ^ 2 := by ring
    _ ≤ t ^ 2 * w ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg w)
    _ = (t * w) ^ 2 := by ring

/-- **(3.2)**, second half, in the form §5 uses: the arm against a point at least `q` away, `q w_v² ≤ X`
(`|m_j − z_i| ≥ μ w_i`, squared). -/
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
/-! ## The cap fact at the points of `Q` -/

section Cap

variable {b : ℕ → ℂ} {M : ℕ}

/-- The cap fact (Perimeter.lean's `cap_fact`) at a point `y` strictly inside, strictly beyond the chord from `b i` to
`b j` on the side of the arc between them: the arc is longer than the two distances from `y` to its ends. -/
theorem cap_inner (hb : ConvexAround b M) {i j : ℕ} (hij : i < j) (hjM : j < i + M) {y : ℂ}
    (hy : ∀ k, 0 < orient (b k) (b (k + 1)) y) (hr : orient (b i) (b j) y < 0) :
    ‖y - b i‖ + ‖y - b j‖ < arcLen b i j := by
  have hc := around_of_loop y hb.pos hb.periodic hy hb.convex (fun s t h1 h2 => hb.inj h1 h2)
  have hcr : cross (b i - y) (b j - y) = orient (b i) (b j) y := by
    simp only [cross, orient, Complex.sub_re, Complex.sub_im]; ring
  have hsin := hc.cross_vert i j
  have hlt := hc.ang_strictMono hij
  have hlt2 : ang (fun k => b k - y) j < ang (fun k => b k - y) i + 2 * π := by
    rw [← hc.ang_add_period i]; exact hc.ang_strictMono hjM
  have hπ : ang (fun k => b k - y) i + π ≤ ang (fun k => b k - y) j := by
    by_contra hcon; push Not at hcon
    have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hlt) (by linarith)
    have h0 : 0 < ‖b i - y‖ * ‖b j - y‖ :=
      mul_pos (norm_pos_iff.2 (hc.ne_zero i)) (norm_pos_iff.2 (hc.ne_zero j))
    have := mul_pos h0 hs
    simp only at hsin
    linarith
  have := hc.cap_fact hij.le hjM hπ
  simp only [arcLen, sub_sub_sub_cancel_right] at this
  rw [norm_sub_rev y, norm_sub_rev y]; simpa only [arcLen] using this

/-- The cap fact at a point `z` of `Q`, from the points `z + t (0 − z)` strictly inside, `t ↓ 0`. -/
theorem cap_limit (hb : ConvexAround b M) {i j : ℕ} (hij : i < j) (hjM : j < i + M) {z : ℂ}
    (hz : Contains b M z) (hev : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      orient (b i) (b j) (z + (t : ℂ) * (0 - z)) < 0) :
    ‖z - b i‖ + ‖z - b j‖ ≤ arcLen b i j := by
  set f : ℝ → ℝ := fun t => ‖z + (t : ℂ) * (0 - z) - b i‖ + ‖z + (t : ℂ) * (0 - z) - b j‖ with hf
  have hcont : Continuous f := by simp only [hf]; fun_prop
  have hlim : Filter.Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (f 0)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  have h0 : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), 0 < t := self_mem_nhdsWithin
  have key : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), f t ≤ arcLen b i j := by
    filter_upwards [hev, h1, h0] with t ht ht1 ht0
    refine (cap_inner hb hij hjM (fun k => ?_) ht).le
    rw [orient_affine, orient_zero]
    have := hb.inside k
    rw [orient_zero] at this
    nlinarith [hz k]
  have := le_of_tendsto hlim key
  simpa [hf] using this

/-- The cap fact at a point of `Q` strictly beyond the chord. -/
theorem cap_strict (hb : ConvexAround b M) {i j : ℕ} (hij : i < j) (hjM : j < i + M) {z : ℂ}
    (hz : Contains b M z) (hr : orient (b i) (b j) z < 0) : ‖z - b i‖ + ‖z - b j‖ ≤ arcLen b i j := by
  refine cap_limit hb hij hjM hz ?_
  have hc : Continuous fun t : ℝ => orient (b i) (b j) (z + (t : ℂ) * (0 - z)) := by
    simp only [orient]; fun_prop
  have : ∀ᶠ t : ℝ in nhds (0 : ℝ), orient (b i) (b j) (z + (t : ℂ) * (0 - z)) < 0 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hr)
  exact nhdsWithin_le_nhds this

/-- The cap fact at a point of `Q` on the chord or beyond it, when the centre `0` is strictly beyond it. -/
theorem cap_closed (hb : ConvexAround b M) {i j : ℕ} (hij : i < j) (hjM : j < i + M) {z : ℂ}
    (hz : Contains b M z) (hr : orient (b i) (b j) z ≤ 0) (h0 : orient (b i) (b j) 0 < 0) :
    ‖z - b i‖ + ‖z - b j‖ ≤ arcLen b i j := by
  refine cap_limit hb hij hjM hz ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with t (ht : (0 : ℝ) < t)
    (ht1 : t < 1)
  rw [orient_affine]
  nlinarith [mul_nonneg (sub_nonneg.2 ht1.le) (neg_nonneg.2 hr)]

end Cap

/-! ## A corner is not too long: `h < 2.912` -/

section Long

variable {b : ℕ → ℂ} {M ρ iY iZ : ℕ} {e : ℂ} {h : ℝ}

/-- The centre `0` is strictly on the left of the side. -/
theorem side_strict (hb : ConvexAround b M) (hρ : 0 < ρ) (hYZ : iY < iZ)
    (hside : ∀ k, iY ≤ k → k ≤ iZ → b k = b iY + ((((k : ℝ) - iY) / ρ : ℝ) : ℂ) * e) :
    0 < cross e (0 - b iY) := by
  have h1 := hb.inside iY
  rw [hside (iY + 1) (by omega) (by omega)] at h1
  have e1 : orient (b iY) (b iY + ((((iY + 1 : ℕ) : ℝ) - iY) / ρ : ℝ) * e) 0 =
      ((((iY + 1 : ℕ) : ℝ) - iY) / ρ) * cross e (0 - b iY) := by
    simp only [orient, cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im]; ring
  rw [e1] at h1
  have : (0 : ℝ) < (((iY + 1 : ℕ) : ℝ) - iY) / ρ := by
    push_cast; have : (0 : ℝ) < ρ := by exact_mod_cast hρ
    rw [show (iY : ℝ) + 1 - iY = 1 by ring]; positivity
  exact (mul_pos_iff_of_pos_left this).1 h1

/-- **The focal bound.** A point of `Q` has sum of distances to the ends of a side at most the length of the rest of
the boundary (the cap fact on the rest, seen from the side's side of `Q`). -/
theorem focal_side (hb : ConvexAround b M) (hρ : 0 < ρ) (hstep : ∀ k, ‖b (k + 1) - b k‖ = 1 / ρ) (hYZ : iY < iZ)
    (hZM : iZ < iY + M) (hside : ∀ k, iY ≤ k → k ≤ iZ → b k = b iY + ((((k : ℝ) - iY) / ρ : ℝ) : ℂ) * e)
    (hh : h = ((iZ : ℝ) - iY) / ρ) {p : ℂ} (hp : Contains b M p) :
    ‖p - b iY‖ + ‖p - b iZ‖ ≤ (((iY + M : ℕ) : ℝ) - iZ) / ρ := by
  have hZ := side_Z hYZ hside hh
  have hh0 := side_pos hρ hYZ hh
  have hor : ∀ w, orient (b iZ) (b (iY + M)) w = -h * cross e (w - b iY) := by
    intro w; rw [hb.periodic, hZ]
    simp only [orient, cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im]; ring
  have := cap_closed hb (i := iZ) (j := iY + M) hZM (by omega) hp
    (by rw [hor]; nlinarith [left_side hρ hYZ hside hp]) (by rw [hor]; nlinarith [side_strict hb hρ hYZ hside])
  rw [hb.periodic, arc_eq hstep (by omega)] at this
  linarith

/-- Two vertices of `Q` (perimeter 6) are at most 3 apart: one of the two arcs between them is at most 3. -/
theorem width_three (hb : ConvexAround b (6 * ρ)) (hρ : 0 < ρ) (hstep : ∀ k, ‖b (k + 1) - b k‖ = 1 / ρ)
    (k l : ℕ) : ‖b k - b l‖ ≤ 3 := by
  obtain ⟨k', h1, h2, hk⟩ := hb.exists_in_period_i l k
  rw [← hk]
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have a1 := arc_le hstep h1
  have a2 := arc_le (b := b) hstep (show k' ≤ l + 6 * ρ by omega)
  rw [hb.periodic] at a2
  have hs : ((k' : ℝ) - l) / ρ + (((l + 6 * ρ : ℕ) : ℝ) - k') / ρ = 6 := by
    push_cast; field_simp; ring
  rcases le_total (((k' : ℝ) - l) / ρ) 3 with c | c
  · linarith
  · rw [norm_sub_rev] at a2; linarith

/-- **The diameter.** Two points of `Q` are at most 3 apart along any direction (support function at vertices). -/
theorem diam_three (hb : ConvexAround b (6 * ρ)) (hρ : 0 < ρ) (hstep : ∀ k, ‖b (k + 1) - b k‖ = 1 / ρ)
    (he : ‖e‖ = 1) {p p' : ℂ} (hp : Contains b (6 * ρ) p) (hp' : Contains b (6 * ρ) p') :
    dot (p - p') e ≤ 3 := by
  have key : ∀ u : ℂ, ‖u‖ = 1 → ∀ w, Contains b (6 * ρ) w → ∃ k, dot w u ≤ dot (b k) u := by
    intro u hu w hw
    have hcis : cis (Complex.arg (Complex.I * u)) = Complex.I * u := by
      have := polar (Complex.I * u)
      rw [norm_mul, Complex.norm_I, hu, one_mul, Complex.ofReal_one, one_mul] at this
      exact this.symm
    have hcd : ∀ v, cross v (Complex.I * u) = dot v u := fun v => by
      simp only [cross, dot, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
    have h1 := hb.cross_le_supp hw (Complex.arg (Complex.I * u))
    rw [supp, dif_pos hb.pos] at h1
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' (nonempty_range_iff.2 hb.pos.ne')
      (fun k => cross (b k) (cis (Complex.arg (Complex.I * u))))
    rw [hk, hcis, hcd, hcd] at h1
    exact ⟨k, h1⟩
  obtain ⟨k, hk⟩ := key e he p hp
  obtain ⟨l, hl⟩ := key (-e) (by rw [norm_neg, he]) p' hp'
  have hneg : ∀ v, dot v (-e) = -dot v e := fun v => by simp only [dot, Complex.neg_re, Complex.neg_im]; ring
  rw [hneg, hneg] at hl
  have := (abs_dot_le he (b k - b l)).2
  rw [dot_sub_left] at this ⊢
  linarith [width_three hb hρ hstep k l]

/-- Six reals pairwise at least `g` apart do not fit in a window narrower than `5 g`. -/
theorem six_spread (x : Fin 6 → ℝ) {g : ℝ} (hg : 0 < g) (hsep : ∀ i j, i ≠ j → g ≤ |x i - x j|)
    (hw : ∀ i j, x i - x j < 5 * g) : False := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  set m := Finset.univ.inf' Finset.univ_nonempty x with hm
  have hmle : ∀ i, m ≤ x i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  have hlt : ∀ i, ⌊(x i - m) / g⌋₊ < 5 := fun i => by
    have : (x i - m) / g < 5 := by rw [div_lt_iff₀ hg, hi₀]; exact hw i i₀
    exact (Nat.floor_lt (div_nonneg (sub_nonneg.2 (hmle i)) hg.le)).2 (by exact_mod_cast this)
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (⟨⌊(x i - m) / g⌋₊, hlt i⟩ : Fin 5)) (by simp)
  simp only [Fin.mk.injEq] at hfij
  have bnd : ∀ k, (⌊(x k - m) / g⌋₊ : ℝ) * g ≤ x k - m ∧ x k - m < ((⌊(x k - m) / g⌋₊ : ℝ) + 1) * g := by
    intro k
    have h0 : 0 ≤ (x k - m) / g := div_nonneg (sub_nonneg.2 (hmle k)) hg.le
    constructor
    · have := Nat.floor_le h0; rwa [le_div_iff₀ hg] at this
    · have := Nat.lt_floor_add_one ((x k - m) / g); rwa [div_lt_iff₀ hg] at this
  have bi := bnd i
  have bj := bnd j
  rw [hfij] at bi
  have : |x i - x j| < g := by
    rw [abs_sub_lt_iff]; constructor <;> linarith [bi.1, bi.2, bj.1, bj.2]
  linarith [hsep i j hij]

/-- **§5, a corner is not too long: `h < 2.912`.** With the corner `[Y, Z]` of length `h` on the axis and `Q` above
it, every point of `Q` lies in the upper half of the ellipse with foci `Y, Z` and focal sum `6 − h` (`focal_side`), of
height squared at most `9 − 3h ≤ .264`. The six net neighbours have feet in `Q` pairwise at least `μ` apart (3.2), so
their abscissas are pairwise more than `√.361 > .6008` apart, and the five gaps span more than `3`; but `Q` has
diameter at most `3` (`diam_three`). -/
theorem corner_lt {V : Type*} {z : V → ℂ} {H : V → ℝ} {n : ℕ → V} {q : ℝ}
    (hb : ConvexAround b (6 * ρ)) (hρ : 0 < ρ) (hstep : ∀ k, ‖b (k + 1) - b k‖ = 1 / ρ) (he : ‖e‖ = 1)
    (hYZ : iY < iZ) (hZM : iZ ≤ iY + 6 * ρ)
    (hside : ∀ k, iY ≤ k → k ≤ iZ → b k = b iY + ((((k : ℝ) - iY) / ρ : ℝ) : ℂ) * e)
    (hh : h = ((iZ : ℝ) - iY) / ρ) (hq : 5 / 8 < q)
    (hcont : ∀ j, Contains b (6 * ρ) (z (n j))) (hHq : ∀ j, q ≤ H (n j)) (hHn : ∀ j, H (n j) ≤ 1)
    (hne : ∀ i j, i % 6 ≠ j % 6 → n i ≠ n j)
    (hdist : ∀ i j, n i ≠ n j → q ≤ H (n i) * H (n j) * ‖z (n i) - z (n j)‖ ^ 2) : h < 364 / 125 := by
  by_contra hge; push Not at hge
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hh0 := side_pos hρ hYZ hh
  have hZM' : iZ < iY + 6 * ρ := by
    rcases hZM.lt_or_eq with c | c
    · exact c
    · exfalso
      have h1 := side_norm hYZ he hside hh
      rw [c, hb.periodic, sub_self, norm_zero] at h1; linarith
  have hZ := side_Z hYZ hside hh
  set Y := b iY with hYdef
  set x : Fin 6 → ℝ := fun j => dot (z (n j) - Y) e with hx
  set y : Fin 6 → ℝ := fun j => cross e (z (n j) - Y) with hy
  have hy0 : ∀ j : Fin 6, 0 ≤ y j := fun j => left_side hρ hYZ hside (hcont j)
  have hL : (((iY + 6 * ρ : ℕ) : ℝ) - iZ) / ρ = 6 - h := by rw [hh]; push_cast; field_simp; ring
  have hy2 : ∀ j : Fin 6, 4 * y j ^ 2 ≤ 36 - 12 * h := fun j => by
    have hf := focal_side hb hρ hstep hYZ hZM' hside hh (hcont j)
    rw [hL] at hf
    have ha2 : ‖z (n j) - Y‖ ^ 2 = x j ^ 2 + y j ^ 2 := norm_split he _
    have hc2 : ‖z (n j) - b iZ‖ ^ 2 = (x j - h) ^ 2 + y j ^ 2 := by
      rw [norm_split he, cross_Z hZ, show z (n j) - b iZ = (z (n j) - Y) - (h : ℂ) * e by rw [hZ]; ring,
        dot_sub_left, dot_real_mul_left, dot_self_unit he, mul_one]
    exact (ellipse (norm_nonneg _) (norm_nonneg _) ha2 hc2 hf).1
  have hsep : ∀ i j : Fin 6, i ≠ j → 751 / 1250 ≤ |x i - x j| := by
    intro i j hij
    have hn : n i ≠ n j := hne i j (by
      rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2]; exact fun h' => hij (Fin.ext h'))
    have h1 := hdist i j hn
    have hHH : H (n i) * H (n j) ≤ 1 := by
      calc H (n i) * H (n j) ≤ 1 * 1 := mul_le_mul (hHn i) (hHn j) (by linarith [hHq j]) zero_le_one
        _ = 1 := by ring
    have h2 : H (n i) * H (n j) * ‖z (n i) - z (n j)‖ ^ 2 ≤ ‖z (n i) - z (n j)‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hHH
    have h3 : ‖z (n i) - z (n j)‖ ^ 2 = (x i - x j) ^ 2 + (y i - y j) ^ 2 := by
      rw [show z (n i) - z (n j) = (z (n i) - Y) - (z (n j) - Y) by ring]; exact norm_sub_coord he _ _
    have hyi := hy0 i
    have hyj := hy0 j
    have hyi2 := hy2 i
    have hyj2 := hy2 j
    have h4 : (y i - y j) ^ 2 ≤ 9 - 3 * h := by
      rcases le_total (y i) (y j) with c | c <;> nlinarith
    have h5 : (751 / 1250 : ℝ) ^ 2 < (x i - x j) ^ 2 := by nlinarith
    by_contra hc; push Not at hc
    nlinarith [sq_abs (x i - x j), abs_nonneg (x i - x j)]
  refine six_spread x (g := 751 / 1250) (by norm_num) hsep (fun i j => ?_)
  have := diam_three hb hρ hstep he (hcont i) (hcont j)
  have e1 : x i - x j = dot (z (n i) - z (n j)) e := by
    simp only [hx, ← dot_sub_left]; congr 1; ring
  rw [e1]; linarith

end Long

/-! ## `a ≥ 2` is impossible -/

section Two

open ComplexConjugate

theorem dot_coord {e : ℂ} (he : ‖e‖ = 1) (r u : ℂ) : dot r u = dot r e * dot u e + cross e r * cross e u := by
  have h : e.re ^ 2 + e.im ^ 2 = 1 := by rw [← sq_norm_eq, he]; norm_num
  simp only [dot, cross]; linear_combination (-(r.re * u.re) - r.im * u.im) * h

theorem cross_coord {e : ℂ} (he : ‖e‖ = 1) (r u : ℂ) : cross r u = dot r e * cross e u - cross e r * dot u e := by
  have h : e.re ^ 2 + e.im ^ 2 = 1 := by rw [← sq_norm_eq, he]; norm_num
  simp only [dot, cross]; linear_combination (-(r.re * u.im) + r.im * u.re) * h

/-- **Rotating onto the side.** For `r` in the wedge between the side direction `e` and `u` (which is on the closed left
of the side, and behind it if on its line), turning `r` onto `e` can only lower `⟨r, u⟩`. -/
theorem wedge_dot {e r u : ℂ} (he : ‖e‖ = 1) (hr : 0 ≤ cross e r) (hru : 0 ≤ cross r u) (hu : 0 ≤ cross e u)
    (hray : cross e u = 0 → dot u e ≤ 0) : ‖r‖ * dot u e ≤ dot r u := by
  rw [dot_coord he r u]
  rw [cross_coord he r u] at hru
  have hR := norm_split he r
  set a1 := dot r e
  set b1 := cross e r
  set a2 := dot u e
  set b2 := cross e u
  have hR0 := norm_nonneg r
  have ha1 : a1 ≤ ‖r‖ := by nlinarith [sq_nonneg (‖r‖ - a1), sq_nonneg b1]
  rcases le_or_gt a2 0 with c | c
  · nlinarith [mul_nonneg hr hu]
  · have hb2 : 0 < b2 := lt_of_le_of_ne hu (fun h' => by linarith [hray h'.symm])
    have hba : 0 ≤ b1 * a2 := mul_nonneg hr c.le
    have ha10 : 0 ≤ a1 := by
      by_contra h'; push Not at h'; nlinarith [mul_neg_of_neg_of_pos h' hb2]
    have hL : 0 ≤ a1 * a2 + b1 * b2 := by positivity
    refine le_of_sq_le (mul_nonneg hR0 c.le) hL ?_
    rw [mul_pow, hR]
    nlinarith [mul_le_mul_of_nonneg_left hru hba, mul_nonneg ha10 (mul_nonneg c.le (mul_nonneg hr hb2.le))]

/-- A convex quadratic `a t² − 2 d t + C` with `C < 0`, nonnegative at `r > 0`, stays nonnegative beyond `r`. -/
theorem quad_push {a d C r R : ℝ} (ha : 0 ≤ a) (hC : C < 0) (hr : 0 < r) (hrR : r ≤ R)
    (h : 0 ≤ a * r ^ 2 - 2 * d * r + C) : 0 ≤ a * R ^ 2 - 2 * d * R + C := by
  have key : 0 ≤ r * (a * R ^ 2 - 2 * d * R + C) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hrR) (show 0 ≤ a * r * R - C by nlinarith [mul_nonneg ha (mul_nonneg hr.le
      (hr.le.trans hrR))]), mul_le_mul_of_nonneg_left h (hr.le.trans hrR)]
  exact (mul_nonneg_iff_of_pos_left hr).1 key

/-- **§5, `a ≥ 2` is impossible** (the plane argument, the half-integer end `Y` at `−1/2` from mark `0`). `U` is the
mark before `0`, `V` the mark after `2`, `z0` the real foot at mark `0` with `w = w₀`. The foot `z0` is not in the cap
of `Y → U` (`μ w > 1/2`), so it lies in the wedge at `Y`; rotating it onto the side and pushing it out to distance
`w/2` keeps it `μ w` from `U` (convexity in the radius), and dividing by `w` (convexity in `1/w`) gives `|U| ≥ μ`, so
`U_x ≤ −q`. Then `V_x − U_x ≥ 2h − 4 + q > 2 ≥ |V − U|`. -/
theorem core_two {Y Z e U V z0 : ℂ} {h q w : ℝ} (he : ‖e‖ = 1) (hZ : Z = Y + (h : ℂ) * e)
    (hh : 141 / 50 < h) (hq : 5 / 8 < q) (hw : 1 ≤ w)
    (hU : ‖U - Y‖ ≤ 1 / 2) (hV : ‖V - Z‖ ≤ 7 / 2 - h) (hUV : ‖V - U‖ ≤ 2)
    (hz : ‖z0 - Y‖ ≤ 1 / 2 * w) (harm : q * w ^ 2 ≤ ‖U - z0‖ ^ 2)
    (hcz : 0 ≤ cross e (z0 - Y)) (hcu : 0 ≤ cross e (U - Y)) (hray : cross e (U - Y) = 0 → dot (U - Y) e ≤ 0)
    (hcap : cross (z0 - Y) (U - Y) < 0 → ‖z0 - U‖ + ‖z0 - Y‖ ≤ 1 / 2) : False := by
  have hw2 : 1 ≤ w ^ 2 := by nlinarith
  have hqw : q ≤ q * w ^ 2 := by nlinarith
  -- `z0` is not in the cap
  have hnc : 0 ≤ cross (z0 - Y) (U - Y) := by
    by_contra hc; push Not at hc
    have h1 := hcap hc
    have h2 : ‖U - z0‖ ≤ 1 / 2 := by rw [norm_sub_rev]; linarith [norm_nonneg (z0 - Y)]
    nlinarith [norm_nonneg (U - z0)]
  -- the rotation
  set r := z0 - Y with hrdef
  set u := U - Y with hudef
  set d := dot u e with hd
  have hrot := wedge_dot he hcz hnc hcu hray
  have hsplit : ‖U - z0‖ ^ 2 = ‖u‖ ^ 2 + ‖r‖ ^ 2 - 2 * dot r u := by
    rw [show U - z0 = u - r by simp only [hrdef, hudef]; ring, norm_sub_sq_dot]
    simp only [dot]; ring
  have hN : ‖u‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg u]
  set R := ‖r‖ with hRdef
  have hR0 : 0 ≤ R := norm_nonneg _
  have h1 : 0 ≤ 1 * R ^ 2 - 2 * d * R + (‖u‖ ^ 2 - q * w ^ 2) := by nlinarith
  have hC : ‖u‖ ^ 2 - q * w ^ 2 < 0 := by linarith
  have hRpos : 0 < R := by
    rcases hR0.lt_or_eq with c | c
    · exact c
    · rw [← c] at h1; linarith
  -- push the foot out to `w/2`
  have h2 := quad_push zero_le_one hC hRpos hz h1
  -- divide by `w²`: the quadratic in `t = 1/w`, at `t = 1`
  have hw0 : 0 < w := by linarith
  have h3 : 0 ≤ ‖u‖ ^ 2 * (1 / w) ^ 2 - 2 * (d / 2) * (1 / w) + (1 / 4 - q) := by
    have e1 : ‖u‖ ^ 2 * (1 / w) ^ 2 - 2 * (d / 2) * (1 / w) + (1 / 4 - q) =
        (1 * (1 / 2 * w) ^ 2 - 2 * d * (1 / 2 * w) + (‖u‖ ^ 2 - q * w ^ 2)) / w ^ 2 := by
      field_simp; ring
    rw [e1]; positivity
  have h4 := quad_push (sq_nonneg ‖u‖) (by linarith) (by positivity) ((div_le_one hw0).2 hw) h3
  have hUx : d ≤ 1 / 2 - q := by nlinarith
  -- the two ends
  have hVx := (abs_dot_le he (V - Z)).1
  have hUV' := (abs_dot_le he (V - U)).2
  have hED : dot (V - U) e = dot (V - Z) e + h - d := by
    rw [show V - U = (V - Z) + (h : ℂ) * e - u by rw [hZ]; simp only [hudef]; ring, dot_sub_left, dot_add_left,
      dot_real_mul_left, dot_self_unit he, mul_one]
  linarith

/-- `core_two` read from the far end of the side: the conjugate configuration, traversed backwards. -/
theorem core_two_mir {Y Z e U V z0 : ℂ} {h q w : ℝ} (he : ‖e‖ = 1) (hZ : Z = Y + (h : ℂ) * e)
    (hh : 141 / 50 < h) (hq : 5 / 8 < q) (hw : 1 ≤ w)
    (hU : ‖U - Z‖ ≤ 1 / 2) (hV : ‖V - Y‖ ≤ 7 / 2 - h) (hUV : ‖V - U‖ ≤ 2)
    (hz : ‖z0 - Z‖ ≤ 1 / 2 * w) (harm : q * w ^ 2 ≤ ‖U - z0‖ ^ 2)
    (hcz : 0 ≤ cross e (z0 - Z)) (hcu : 0 ≤ cross e (U - Z)) (hray : cross e (U - Z) = 0 → 0 ≤ dot (U - Z) e)
    (hcap : cross (U - Z) (z0 - Z) < 0 → ‖z0 - U‖ + ‖z0 - Z‖ ≤ 1 / 2) : False := by
  refine core_two (Y := conj Z) (Z := conj Y) (e := -conj e) (U := conj U) (V := conj V) (z0 := conj z0)
    (h := h) (q := q) (w := w) ?_ ?_ hh hq hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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

end Two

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

/-- The corner is `< 2.912` (`corner_lt`). -/
theorem plane_lt : h < 364 / 125 :=
  corner_lt hb hρ hstep he hYZ hZM hside hh hq hcont hHq hHn hne hdist

/-- **`a ≥ 2`, the half-integer end near** (`core_two`): `A = 2`, `s = 1/2`. -/
theorem plane_two (hs : s = 1 / 2) (hh1 : 141 / 50 < h) : False := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hlt := plane_lt hb hρ hstep he hYZ hZM hside hh hiY hs0 hs1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY
    hHZ harmY harmZ hedge
  have hiZ := plane_iZ hb hρ hstep he hYZ hZM hside hh hiY hs0 hs1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ
    hHY hHZ harmY harmZ hedge
  have hZ := side_Z hYZ hside hh
  have hq0 : 0 < q := by linarith
  subst hs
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
  refine core_two (Y := b iY) (Z := b iZ) (e := e) (U := b (ρ * 5)) (V := b (ρ * 9)) (z0 := z (n 6))
    (h := h) (q := q) (w := w) he hZ hh1 hq hw1 ?_ ?_ ?_ ?_ ?_ (left_side hρ hYZ hside (hcont 6))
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
    have hs6 : ((ρ * 6 : ℕ) : ℝ) - iY = ρ * (1 / 2) := by rw [hiY]; push_cast; ring
    rw [hs6, mul_div_cancel_left₀ _ hρ'.ne'] at h6
    exact arm_one hHY hwH (by linarith) (by norm_num) h6
  · exact arm_two hd56 (harmN 5 6) hwH
  · intro hc
    by_contra hpos; push Not at hpos
    have hU : ‖b (ρ * 5) - b iY‖ < h := by
      rw [norm_sub_rev]; refine (arc_le hstep p1.le).trans_lt ?_
      rw [hiY]; push_cast; field_simp; nlinarith
    exact absurd (ray_fwd hb hρ he hYZ hside hh p1 (by omega) hU hc) (not_le.2 hpos)
  · intro hc
    have := cap_strict hb p1 (by omega) (hcont 6) (by rw [orient_end]; exact hc)
    rw [arc_eq hstep p1.le] at this
    rw [norm_sub_rev (z (n 6)) (b iY)] at this ⊢
    refine this.trans_eq ?_
    rw [hiY]; push_cast; field_simp; ring

/-- **`a ≥ 2`, the half-integer end far** (`core_two_mir`): `B = 2`, `h − s = ℓ + 1/2` with `ℓ = 2`. -/
theorem plane_two_mir {ℓ : ℕ} (hr : h - s = ℓ + 1 / 2) (hh1 : 141 / 50 < h) : False := by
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
  have aU : (((ρ * 9 : ℕ) : ℝ) - iZ) / ρ = 1 / 2 :=
    div_rho hρ' (by push_cast; rw [hiZ]; linear_combination (-(ρ : ℝ)) * hr)
  have aV : ((iY : ℝ) - ((ρ * 5 : ℕ) : ℝ)) / ρ = 1 - s := div_rho hρ' (by push_cast; rw [hiY]; ring)
  obtain ⟨w, hw1, hwH, -⟩ := exists_root hq0 (hHq 8) (hHn 8)
  refine core_two_mir (Y := b iY) (Z := b iZ) (e := e) (U := b (ρ * 9)) (V := b (ρ * 5)) (z0 := z (n 8))
    (h := h) (q := q) (w := w) he hZ hh1 hq hw1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (arc_le hstep p4.le).trans_eq aU
  · rw [norm_sub_rev]; have := arc_le hstep p1.le; rw [aV] at this; linarith
  · have := arc_le (b := b) hstep (show ρ * 9 ≤ ρ * 11 by omega)
    rw [show ρ * 11 = ρ * 5 + 6 * ρ by ring, hb.periodic] at this
    refine this.trans_eq ?_
    push_cast; field_simp; ring
  · have h8 := harmZ 8
    rw [hzZ, side_sub_Z he hYZ hside hh p2 p3] at h8
    have c : (((ρ * 8 : ℕ) : ℝ) - iY) / ρ = 2 + s := div_rho hρ' (by push_cast; rw [hiY]; ring)
    rw [c, show h - (2 + s) = 1 / 2 by linarith] at h8
    exact arm_one hHZ hwH (by linarith) (by norm_num) h8
  · exact arm_two (hdist 9 8 (hne 9 8 (by norm_num))) (harmN 9 8) hwH
  · rw [cross_Z hZ]; exact left_side hρ hYZ hside (hcont 8)
  · rw [cross_Z hZ]; exact left_side hρ hYZ hside (hb.contains_vertex _)
  · intro hc
    refine ray_bwd hb hρ he hYZ hside hh p4 (by omega) ?_ hc
    refine (arc_le hstep p4.le).trans_lt ?_
    rw [aU]; linarith
  · intro hc
    have := cap_strict hb p4 (by omega) (hcont 8) hc
    rw [arc_eq hstep p4.le, aU] at this
    rw [norm_sub_rev (z (n 8)) (b iZ)] at this ⊢
    linarith

/-- **§5, `a = 1` with `h ≥ 13/5`, unit end near** (`core67`): `A = 1`, `s = 0`, `n_6 = Y`. -/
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
    have := cap_strict hb p1 (by omega) (hcont 7) (by rw [orient_end]; exact hc)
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
    have := cap_strict hb p4 (by omega) (hcont 8) hc
    rw [arc_eq hstep p4.le, aE] at this
    rw [norm_sub_rev (z (n 8)) (b iZ)] at this ⊢
    linarith

/-- **§5, `a = 1` with `h ≥ 13/5`, unit end far** (`core67_mir`): `B = 1`, `h − s = ℓ = 2`, `n_8 = Z`. -/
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
    have := cap_strict hb p4 (by omega) (hcont 7) hc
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
    have := cap_strict hb p1 (by omega) (hcont 6) (by rw [orient_end]; exact hc)
    rw [arc_eq hstep p1.le, aE] at this
    rw [norm_sub_rev (z (n 6)) (b iY)] at this ⊢
    linarith

end Plane

section Arith

/-- **§5, the arithmetic for `a ≥ 2`.** Nonnegative defect gives `h(3 − h) ≤ 1/a² + 1/b² ≤ 1/2`, so with
`13/5 ≤ h < 2.912` the corner is `h > 2.82`, and then `1/a² + 1/b² ≥ h(3 − h) > .256 > 2/9` forces the least side to
be `2`. -/
theorem two_arith {A B C : ℤ} (hA : 2 ≤ A) (hB : 2 ≤ B) (hd : 0 ≤ defect A B C) (h13 : 13 * A * B ≤ 5 * C)
    (hlt : 125 * C < 364 * A * B) : (A = 2 ∨ B = 2) ∧ 141 * A * B < 50 * C := by
  rw [defect_nonneg_iff (by omega) (by omega)] at hd
  have hAq : (2 : ℚ) ≤ A := by exact_mod_cast hA
  have hBq : (2 : ℚ) ≤ B := by exact_mod_cast hB
  have hAB : (0 : ℚ) < A * B := by positivity
  set h : ℚ := (C : ℚ) / (A * B) with hhdef
  have h1 : 13 / 5 ≤ h := by
    rw [hhdef, le_div_iff₀ hAB]
    have : ((13 * A * B : ℤ) : ℚ) ≤ ((5 * C : ℤ) : ℚ) := by exact_mod_cast h13
    push_cast at this; linarith
  have h2 : h < 364 / 125 := by
    rw [hhdef, div_lt_iff₀ hAB]
    have : ((125 * C : ℤ) : ℚ) < ((364 * A * B : ℤ) : ℚ) := by exact_mod_cast hlt
    push_cast at this; linarith
  have hiA : 1 / (A : ℚ) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hiB : 1 / (B : ℚ) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hbig : 141 / 50 < h := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (show (0 : ℚ) ≤ h - 9 / 50 by linarith)]
  refine ⟨?_, ?_⟩
  · by_contra hc; push Not at hc
    have hA3 : (3 : ℚ) ≤ A := by exact_mod_cast (show (3 : ℤ) ≤ A by omega)
    have hB3 : (3 : ℚ) ≤ B := by exact_mod_cast (show (3 : ℤ) ≤ B by omega)
    have hiA' : 1 / (A : ℚ) ^ 2 ≤ 1 / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hiB' : 1 / (B : ℚ) ^ 2 ≤ 1 / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith [mul_pos (sub_pos.2 h2) (show (0 : ℚ) < h - 11 / 125 by linarith)]
  · have : (141 : ℚ) * A * B < 50 * C := by
      rw [hhdef, lt_div_iff₀ hAB] at hbig; linarith
    exact_mod_cast this

end Arith

section Halves

variable {N : Net} {R : RivinWitness N}

/-- A near side of length 2: the near end is a half-integer, `s = 1/2`. -/
theorem half_near (F : TFace R) {Y₀ : Z2} (hXY : det2 F.pts.1 Y₀ = 1) (h0 : 0 ≤ fanB F Y₀ 0)
    (h1 : fanB F Y₀ 0 < 1) (hA : tlam R F.t F.i = 2) : fanB F Y₀ 0 = 1 / 2 := by
  obtain ⟨a, c⟩ := num_bounds F h0 h1
  have hn : det2 Y₀ F.pts.2.1 ≠ 0 := fun hn => by
    have := natAbs_eq_one_of_dvd hXY F.primitive.2.1 (by rw [hn]; exact dvd_zero _)
    rw [TFace.det_A F] at this; omega
  rw [fanB_zero, hA]
  rw [hA] at c
  have : det2 Y₀ F.pts.2.1 = 1 := by omega
  rw [this]; norm_num

/-- A far side of length 2: `s' = 1/2`. -/
theorem half_far (F : TFace R) {Y₀ : Z2} (hXY : det2 F.pts.1 Y₀ = 1) (hB : tlam R F.t (F.i + 2) = 2) :
    ((det2 Y₀ F.pts.2.2 % tlam R F.t (F.i + 2) : ℤ) : ℝ) / tlam R F.t (F.i + 2) = 1 / 2 := by
  have hpos : 0 < tlam R F.t (F.i + 2) := by omega
  have a := Int.emod_nonneg (det2 Y₀ F.pts.2.2) hpos.ne'
  have c := Int.emod_lt_of_pos (det2 Y₀ F.pts.2.2) hpos
  have hn : det2 Y₀ F.pts.2.2 % tlam R F.t (F.i + 2) ≠ 0 := fun hn => by
    have hd : det2 F.pts.1 F.pts.2.2 ∣ det2 Y₀ F.pts.2.2 := by
      rw [det2_comm F.pts.2.2 F.pts.1, TFace.det_B F, neg_dvd]; exact Int.dvd_of_emod_eq_zero hn
    have := natAbs_eq_one_of_dvd hXY F.primitive.2.2 hd
    rw [det2_comm F.pts.2.2 F.pts.1, TFace.det_B F] at this; omega
  rw [hB] at a c hn ⊢
  have : det2 Y₀ F.pts.2.2 % 2 = 1 := by omega
  rw [this]; norm_num

end Halves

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

/-- **§5, no long corner.** With `q` the least `−⟨u, v⟩` and `5/8 < q < 1`, no triangle of `T` has a corner
`h = c/(ab) ≥ 13/5` of nonnegative defect: in the chart at its vertex the corner is a side of `Q` (5.1 gives degree
6), `h < 2.912` (`corner_lt`), `a ≥ 2` is impossible (`plane_two`, `plane_two_mir`), and so is `a = 1`
(`plane_ufwd`, `plane_umir`). -/
theorem no_long_corner (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 5 / 8 < q)
    (hq1 : q < 1) :
    ¬ ∃ t ∈ R.T, ∃ i < 3, 0 ≤ defect (tlam R t i) (tlam R t (i + 2)) (tlam R t (i + 1)) ∧
      tlam R t i ≤ tlam R t (i + 1) ∧ tlam R t (i + 2) ≤ tlam R t (i + 1) ∧
      13 * tlam R t i * tlam R t (i + 2) ≤ 5 * tlam R t (i + 1) := by
  rintro ⟨t, htT, i, -, hdef, -, -, h13⟩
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
  obtain ⟨g, hd, -, hstep, -, hcon, harm⟩ := cusp_from_H hN hP (lemma_3_1 hP) hF F Y₀ hx hXY h0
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
  have hH := lemma_3_1 hP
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
  have h364 : 125 * tlam R t (i + 1) < 364 * tlam R t i * tlam R t (i + 2) := by
    have : (tlam R t (i + 1) : ℝ) < 364 / 125 * ((tlam R t i : ℝ) * tlam R t (i + 2)) := by
      rw [← div_lt_iff₀ (mul_pos hAr hBr), hhdef]; exact hlt
    have : ((125 * tlam R t (i + 1) : ℤ) : ℝ) < ((364 * tlam R t i * tlam R t (i + 2) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  obtain ⟨h22, h141⟩ := two_arith hA2 hB2 hdef h13 h364
  have hh141 : 141 / 50 < h := by
    rw [← hhdef, lt_div_iff₀ (mul_pos hAr hBr)]
    have : ((141 * tlam R t i * tlam R t (i + 2) : ℤ) : ℝ) < ((50 * tlam R t (i + 1) : ℤ) : ℝ) := by
      exact_mod_cast h141
    push_cast at this; linarith
  rcases h22 with hA | hB
  · have hs := half_near F hXY (by rw [hsdef]; exact h0) (by rw [hsdef]; exact h1) hA
    rw [hsdef] at hs
    exact plane_two (z := z) (H := H) (n := n) (yv := F.labs.2.1) (zv := F.labs.2.2) hb hρ hstep he hYZ hZM
      hside hh hiY6 h0 h1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY hHZ harmY harmZ hedge hs hh141
  · have hs' := half_far F hXY hB
    have hr : h - s = ((det2 Y₀ F.pts.2.2 / tlam R F.t (F.i + 2) : ℤ) : ℝ) +
        ((det2 Y₀ F.pts.2.2 % tlam R F.t (F.i + 2) : ℤ) : ℝ) / tlam R F.t (F.i + 2) :=
      (by linarith : h - s = -fanB F Y₀ 1).trans (far_split F (Y₀ := Y₀))
    rw [hs'] at hr
    generalize det2 Y₀ F.pts.2.2 / tlam R F.t (F.i + 2) = ℓz at hr
    have hℓ0 : 0 ≤ ℓz := by
      have : (-1 : ℝ) < ℓz := by linarith
      have : (-1 : ℤ) < ℓz := by exact_mod_cast this
      omega
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, (ℓ : ℤ) = ℓz := ⟨_, Int.toNat_of_nonneg hℓ0⟩
    have hr' : h - s = ℓ + 1 / 2 := by rw [hr, ← hℓ, Int.cast_natCast]
    exact plane_two_mir (z := z) (H := H) (n := n) (yv := F.labs.2.1) (zv := F.labs.2.2) hb hρ hstep he hYZ hZM
      hside hh hiY6 h0 h1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY hHZ harmY harmZ hedge hr' hh141

end NoAnchor

section Conclusion

variable {N : Net} (R : RivinWitness N)

/-- **(5.2)** The zero sum: all corners of all triangles sum to `3 · #T`, so `∑_T (σ − 3) = 0`. -/
theorem eq_5_2 (hN : N.ClosedOriented) (hE : N.eulerB = true) : (R.T.map (sigma R)).sum = 3 * R.T.length :=
  sum_sigma R hN hE

/-- **Key idea 6.** Some triangle has `F > 0`, or every triangle is Markov (`F = 0`), by (5.2). -/
theorem key_idea_6 (hN : N.ClosedOriented) (hE : N.eulerB = true) :
    (∃ t ∈ R.T, 0 < defectT R t) ∨ ∀ t ∈ R.T, defectT R t = 0 :=
  exists_nonneg R hN hE

/-- **§5, Arithmetic.** With the corner's sides `A, B` and the opposite side `C ≥ A, B`: a triangle with `F ≥ 0`
other than `(1,1,1), (1,1,2), (1,2,5)` has `h = C/(AB) ≥ 13/5`. (A triangle with `F > 0` is none of the three,
whose `F` is `0`.) -/
theorem arithmetic {A B C : ℤ} (hA : 0 < A) (hB : 0 < B) (hAC : A ≤ C) (hBC : B ≤ C) (hd : 0 ≤ defect A B C)
    (hs : ¬ Small A B C) : 13 * A * B ≤ 5 * C :=
  long_corner' hA hB hAC hBC hd hs

variable {R}

/-- **§5, conclusion.** When `5/8 < q < 1`, every triangle of `T` is `(1,1,1)`, `(1,1,2)` or `(1,2,5)`: a triangle
with `F > 0` has `h ≥ 13/5` (`arithmetic`), so by Key idea 6 all are Markov, and each one beyond the three has
`h ≥ 13/5`; no triangle with `F ≥ 0` has `h ≥ 13/5` (`no_long_corner`). -/
theorem lemma_5_small (hN : N.ClosedOriented) (hE : N.eulerB = true) (hP : PolyhedronFaces R.T R.vec)
    (hL : ∀ v, N.linkCycleB v = true) (hM : N.maxDeg ≤ 6) {q : ℝ}
    (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 5 / 8 < q) (hq1 : q < 1) :
    ∀ t ∈ R.T, SmallT R t := by
  by_contra hnot
  apply no_long_corner hN hP hL hM hmin hq hq1
  obtain ⟨t, ht, hd, hs⟩ : ∃ t ∈ R.T, 0 ≤ defectT R t ∧ ¬ SmallT R t := by
    rcases key_idea_6 R hN hE with ⟨t, ht, hp⟩ | hall
    · exact ⟨t, ht, hp.le, fun h => by have := h.2.2.2.2; simp only [defectT] at hp; omega⟩
    · push Not at hnot
      obtain ⟨t, ht, hs⟩ := hnot
      exact ⟨t, ht, (hall t ht).ge, hs⟩
  have e3 : tlam R t 3 = tlam R t 0 := tlam_add_three R t 0
  have e4 : tlam R t 4 = tlam R t 1 := tlam_add_three R t 1
  have p0 := tlam_pos R ht 0
  have p1 := tlam_pos R ht 1
  have p2 := tlam_pos R ht 2
  simp only [defectT] at hd
  simp only [SmallT] at hs
  -- the corner opposite the largest side `tlam (i+1)`, with `(A, B, C) = (tlam i, tlam (i+2), tlam (i+1))`
  have key : ∀ A B C : ℤ, 0 < A → 0 < B → A ≤ C → B ≤ C → 0 ≤ defect A B C → ¬ Small A B C →
      0 ≤ defect A B C ∧ A ≤ C ∧ B ≤ C ∧ 13 * A * B ≤ 5 * C :=
    fun A B C hA hB hAC hBC hd hs => ⟨hd, hAC, hBC, arithmetic hA hB hAC hBC hd hs⟩
  rcases le_total (tlam R t 0) (tlam R t 1) with h01 | h01 <;>
    rcases le_total (tlam R t 1) (tlam R t 2) with h12 | h12 <;>
    rcases le_total (tlam R t 0) (tlam R t 2) with h02 | h02
  all_goals first
    | (refine ⟨t, ht, 0, by norm_num, key _ _ _ p0 p2 (by omega) (by omega) ?_ ?_⟩
       · rwa [show defect (tlam R t 0) (tlam R t 2) (tlam R t 1) = defect (tlam R t 0) (tlam R t 1) (tlam R t 2) by
           simp only [defect]; ring]
       · rwa [show Small (tlam R t 0) (tlam R t 2) (tlam R t 1) ↔ Small (tlam R t 0) (tlam R t 1) (tlam R t 2) by
           rw [← small_rot, small_swap, small_rot]])
    | (refine ⟨t, ht, 1, by norm_num, ?_⟩
       norm_num only [e3]
       refine key _ _ _ p1 p0 (by omega) (by omega) ?_ ?_
       · rwa [show defect (tlam R t 1) (tlam R t 0) (tlam R t 2) = defect (tlam R t 0) (tlam R t 1) (tlam R t 2) by
           simp only [defect]; ring]
       · rwa [small_swap])
    | (refine ⟨t, ht, 2, by norm_num, ?_⟩
       norm_num only [e3, e4]
       refine key _ _ _ p2 p1 (by omega) (by omega) ?_ ?_
       · rwa [show defect (tlam R t 2) (tlam R t 1) (tlam R t 0) = defect (tlam R t 0) (tlam R t 1) (tlam R t 2) by
           simp only [defect]; ring]
       · rwa [show Small (tlam R t 2) (tlam R t 1) (tlam R t 0) ↔ Small (tlam R t 0) (tlam R t 1) (tlam R t 2) by
           rw [small_swap, small_rot]])

end Conclusion

end

end IdealPrime.Informal
