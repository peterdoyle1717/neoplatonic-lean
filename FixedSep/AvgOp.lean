import FixedSep.LatLift

/-!
# E1b part 2, packet 6: the averaged operator

The rest of step 3 of `notes/e1-trial/PLAN.md` §3 (nw113 (9)–(12); `E1B2-PLAN.md` §1, §2 (b) and §3 item 6). For a
function `u` on the lattice `L = ℤ²`, the edge from `z` to `z + ustep j` has the weight `latW u z j`, the sum of the
cotangents of the two angles opposite it, and `latLap w u z = Σ_j w z j (u z − u (z + ustep j))` is the operator of
the weights `w`, positive as in nw113 (9). Along the segment `p ↦ p • v`, the angle sum at `z` has the derivative
`Σ_j latW (p • v) z j (v (z + ustep j) − v z)` where the faces at `z` are strict (`hasDerivAt_latExcess_smul`,
nw113 (10)), and it is `2π` at `p = 0` (`latExcess_zero_smul`); so the averaged weights
`avgW v z j = ∫₀¹ latW (p • v) z j dp` give `latLap (avgW v) v = −latExcess v` (`latLap_avgW`, nw113 (12)).

For `d = 4, 5` and `v` with packet 5's margins (`IsLatMargin d v`), every `p • v`, `0 ≤ p ≤ 1`, has them too
(`isLatMargin_smul`). The law of cosines at the corner `i` reads `arccos ((e^{u} + e^{−u} − e^{t})/2)` for the
differences `u`, `t` of the row there (`potAngle_eq_arccos`), and along the segment `u`, `t` scale by `p`: at a corner
of least value `|u| ≤ t` and the angle is nondecreasing in `p`, at a corner of largest value `t ≤ 0` and it is
nonincreasing (`potAngle_smul_mono`, `potAngle_smul_anti`); the third angle lies between these two
(`potAngle_smul_mem`). An angle above `(π − lo)/2`, `lo = 2π/3 − 2π/d`, is the largest of its face, so at a corner of
least value, so at most its value at `p = 1` (`potAngle_smul_le_or`); this keeps the gap. With
`cot α + cot β = sin (α + β)/(sin α sin β)`, the weights along the segment and their averages lie in
`[sin (gapOf d), 2 cot lo]` (`latW_mem`, `avgW_mem`) and are the same from either end of the edge (`latW_symm`,
`avgW_symm`): nw113 (11), with `E1B2-PLAN.md` §2 (b)'s constants. For the lifts of part 1's finite rows, `latLap` of
the averaged weights is `0` on the punctured disk and `2π − 12π/d` at `0`; for its limit rows, `0` off `0` and
`2π − 12π/d` at `0` (`−π` at `d = 4`).

Departures from `E1B2-PLAN.md` §3 item 6, in the proof only: the faces along the segment are strict because the
margins hold there (every angle in `[lo, 2π/d] ⊂ (0, π)`), not by the decrease of `e^{−pα} + e^{−pβ}`; the angles of
a face are ordered by its values with `TriPot.potAngle_le_potAngle`, not by `(b − a)((a + b)² − c²) ≥ 0`; and the gap
along the segment has one argument at both `d` (`(π − lo)/2 + 2π/d ≤ π − gapOf d`), not `2π/d + 2π/d = π − gapOf d`
at `d = 5`. Not here: the logarithmic bound (packet 7).

The math desk's note 1 on E1c's plan (its `e` is E1c's error, not an energy here): E1c's departures from fixed-base §4
make the cones' share of `e` `O(K^{−1/4} log³K)`, not the proof's `K^{−1/2} log³K`, so the Lean proof gives `e → 0`,
not the proof's rate.

* `potAngle_eq_arccos`, `exp_sum_anti`, `exp_sum_mono`, `potAngle_smul_mono`, `potAngle_smul_anti`,
  `potAngle_smul_mem`, `potAngle_smul_le_or`, `rowAngle_smul_add`, `rowAngle_smul_mem`, `rowAngle_smul_le_or`: the
  angles along a segment;
* `margin_consts`, `isLatMargin_smul`, `sin_pos_of_isLatMargin`: the margins along a segment;
* `latW`, `cot_le_cot_of_le`, `cot_add_cot_eq_sin_div`, `sin_le_sin_of_mem`, `cot_add_cot_mem`, `latW_mem`,
  `latW_symm`: the weights;
* `continuous_rowAngle_smul`, `continuousOn_latW`, `hasDerivAt_triAngle_smul`, `hasDerivAt_rowAngle_smul`,
  `hasDerivAt_latExcess_smul`, `rowAngle_zero_fun`, `latExcess_zero_smul`: the derivative along a segment;
* `latLap`, `avgW`, `latLap_avgW`, `avgW_mem`, `avgW_symm`: the averaged operator;
* `latLap_eq_zero_of_isMarginRow`, `latLap_zero_of_isMarginRow`, `latLap_eq_zero_of_isLimitRow`,
  `latLap_zero_of_isLimitRow`: part 1's rows.
-/

set_option autoImplicit false

namespace FixedSep.AvgOp

noncomputable section

open FixedSep Seam LatLift Fin.NatCast
open scoped Real

/-! ## The angles along a segment -/

/-- The law of cosines at corner `i`, divided through by the two adjacent sides. -/
theorem potAngle_eq_arccos (y : Fin 3 → ℝ) (i : Fin 3) :
    TriPot.potAngle y i = Real.arccos ((Real.exp (y (i + 2) - y (i + 1)) + Real.exp (y (i + 1) - y (i + 2)) -
      Real.exp ((y (i + 1) - y i) + (y (i + 2) - y i))) / 2) := by
  rw [TriPot.potAngle, triAngle]
  congr 1
  have h0 := Real.exp_pos (y i)
  have h1 := Real.exp_pos (y (i + 1))
  have h2 := Real.exp_pos (y (i + 2))
  simp only [Real.exp_add, Real.exp_sub]
  field_simp

/-- `e^{pu} + e^{−pu} − e^{pt}` is nonincreasing in `p ≥ 0` when `|u| ≤ t`. -/
theorem exp_sum_anti {u t p p' : ℝ} (hut : |u| ≤ t) (hp : 0 ≤ p) (hpp : p ≤ p') :
    Real.exp (p' * u) + Real.exp (-(p' * u)) - Real.exp (p' * t) ≤
      Real.exp (p * u) + Real.exp (-(p * u)) - Real.exp (p * t) := by
  have key : ∀ w : ℝ, 0 ≤ w → w ≤ t → Real.exp (p' * w) + Real.exp (-(p' * w)) - Real.exp (p' * t) ≤
      Real.exp (p * w) + Real.exp (-(p * w)) - Real.exp (p * t) := by
    intro w hw hwt
    have hq : 0 ≤ p' - p := sub_nonneg.2 hpp
    have e1 : Real.exp (p' * w) = Real.exp (p * w) * Real.exp ((p' - p) * w) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (p' * t) = Real.exp (p * t) * Real.exp ((p' - p) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h1 : Real.exp (p * w) ≤ Real.exp (p * t) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hwt hp)
    have h2 : Real.exp ((p' - p) * w) ≤ Real.exp ((p' - p) * t) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hwt hq)
    have h3 : 1 ≤ Real.exp ((p' - p) * w) := Real.one_le_exp (mul_nonneg hq hw)
    have h4 : Real.exp (-(p' * w)) ≤ Real.exp (-(p * w)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hpp hw))
    have h5 : Real.exp (p * w) * (Real.exp ((p' - p) * w) - 1) ≤
        Real.exp (p * t) * (Real.exp ((p' - p) * t) - 1) :=
      mul_le_mul h1 (by linarith) (by linarith) (Real.exp_pos _).le
    rw [e1, e2]
    linarith
  rcases le_or_gt 0 u with hu | hu
  · exact key u hu (by rwa [abs_of_nonneg hu] at hut)
  · have h := key (-u) (by linarith) (by rwa [abs_of_neg hu] at hut)
    simp only [mul_neg, neg_neg] at h
    linarith

/-- `e^{pu} + e^{−pu} − e^{pt}` is nondecreasing in `p ≥ 0` when `t ≤ 0`. -/
theorem exp_sum_mono {u t p p' : ℝ} (ht : t ≤ 0) (hp : 0 ≤ p) (hpp : p ≤ p') :
    Real.exp (p * u) + Real.exp (-(p * u)) - Real.exp (p * t) ≤
      Real.exp (p' * u) + Real.exp (-(p' * u)) - Real.exp (p' * t) := by
  have h1 : Real.cosh (p * u) ≤ Real.cosh (p' * u) := by
    rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg (hp.trans hpp)]
    exact mul_le_mul_of_nonneg_right hpp (abs_nonneg u)
  have h2 : Real.exp (p' * t) ≤ Real.exp (p * t) := Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hpp ht)
  rw [Real.cosh_eq, Real.cosh_eq] at h1
  linarith

/-- Along the segment `p ↦ p • x`, the angle at a corner of least value is nondecreasing. -/
theorem potAngle_smul_mono {x : Fin 3 → ℝ} {m : Fin 3} (hm : ∀ l, x m ≤ x l) {p p' : ℝ} (hp : 0 ≤ p)
    (hpp : p ≤ p') : TriPot.potAngle (p • x) m ≤ TriPot.potAngle (p' • x) m := by
  rw [potAngle_eq_arccos, potAngle_eq_arccos]
  refine Real.antitone_arccos ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have hut : |x (m + 2) - x (m + 1)| ≤ (x (m + 1) - x m) + (x (m + 2) - x m) := by
    rw [abs_le]
    constructor <;> linarith [hm (m + 1), hm (m + 2)]
  have h := exp_sum_anti hut hp hpp
  simp only [mul_sub, mul_add, neg_sub] at h
  linarith

/-- Along the segment `p ↦ p • x`, the angle at a corner of largest value is nonincreasing. -/
theorem potAngle_smul_anti {x : Fin 3 → ℝ} {M : Fin 3} (hM : ∀ l, x l ≤ x M) {p p' : ℝ} (hp : 0 ≤ p)
    (hpp : p ≤ p') : TriPot.potAngle (p' • x) M ≤ TriPot.potAngle (p • x) M := by
  rw [potAngle_eq_arccos, potAngle_eq_arccos]
  refine Real.antitone_arccos ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have ht : (x (M + 1) - x M) + (x (M + 2) - x M) ≤ 0 := by linarith [hM (M + 1), hM (M + 2)]
  have h := exp_sum_mono (u := x (M + 2) - x (M + 1)) ht hp hpp
  simp only [mul_sub, mul_add, neg_sub] at h
  linarith

/-- Angles in `[lo, hi]` at `p = 1` stay there along the segment: the largest angle is at a corner of least value,
the smallest at a corner of largest value. -/
theorem potAngle_smul_mem {x : Fin 3 → ℝ} {lo hi : ℝ} (hlo : ∀ i, lo ≤ TriPot.potAngle x i)
    (hhi : ∀ i, TriPot.potAngle x i ≤ hi) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin 3) :
    lo ≤ TriPot.potAngle (p • x) i ∧ TriPot.potAngle (p • x) i ≤ hi := by
  obtain ⟨m, hm⟩ := Finite.exists_min x
  obtain ⟨M, hM⟩ := Finite.exists_max x
  have hpx : ∀ a b : Fin 3, x a ≤ x b → (p • x) a ≤ (p • x) b := fun a b h => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left h hp0
  constructor
  · calc lo ≤ TriPot.potAngle x M := hlo M
      _ = TriPot.potAngle ((1 : ℝ) • x) M := by rw [one_smul]
      _ ≤ TriPot.potAngle (p • x) M := potAngle_smul_anti hM hp0 hp1
      _ ≤ TriPot.potAngle (p • x) i := TriPot.potAngle_le_potAngle _ (hpx i M (hM i))
  · calc TriPot.potAngle (p • x) i ≤ TriPot.potAngle (p • x) m := TriPot.potAngle_le_potAngle _ (hpx m i (hm i))
      _ ≤ TriPot.potAngle ((1 : ℝ) • x) m := potAngle_smul_mono hm hp0 hp1
      _ = TriPot.potAngle x m := by rw [one_smul]
      _ ≤ hi := hhi m

/-- An angle along the segment is at most `(π − lo)/2` or at most its value at `p = 1`: above `(π − lo)/2` it is the
largest of its face, so at a corner of least value. -/
theorem potAngle_smul_le_or {x : Fin 3 → ℝ} {lo p : ℝ} (hlo : ∀ i, lo ≤ TriPot.potAngle (p • x) i)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : Fin 3) :
    TriPot.potAngle (p • x) c ≤ (π - lo) / 2 ∨ TriPot.potAngle (p • x) c ≤ TriPot.potAngle x c := by
  by_cases hc : TriPot.potAngle (p • x) c ≤ (π - lo) / 2
  · exact Or.inl hc
  right
  push Not at hc
  have hmin : ∀ l, x c ≤ x l := by
    intro l
    by_contra hl
    push Not at hl
    have h1 : TriPot.potAngle (p • x) c ≤ TriPot.potAngle (p • x) l := by
      refine TriPot.potAngle_le_potAngle _ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hl.le hp0
    have hs := TriPot.sum_potAngle (p • x)
    rw [sum_fin3_rot _ c] at hs
    rcases TriPot.fin3_cases c l with rfl | rfl | rfl
    · exact lt_irrefl _ hl
    · linarith [hlo (c + 2)]
    · linarith [hlo (c + 1)]
  calc TriPot.potAngle (p • x) c ≤ TriPot.potAngle ((1 : ℝ) • x) c := potAngle_smul_mono hmin hp0 hp1
    _ = TriPot.potAngle x c := by rw [one_smul]

theorem rowAngle_smul_add (v : ℤ × ℤ → ℝ) (p : ℝ) (F : LatFace) (c i : Fin 3) :
    rowAngle (p • v) F (c + i) = TriPot.potAngle (p • fun l => v (corner F (c + l))) i :=
  rowAngle_add_corner _ F c i

theorem rowAngle_smul_mem {v : ℤ × ℤ → ℝ} {F : LatFace} {c : Fin 3} {lo hi : ℝ}
    (hlo : ∀ i, lo ≤ rowAngle v F (c + i)) (hhi : ∀ i, rowAngle v F (c + i) ≤ hi) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (i : Fin 3) : lo ≤ rowAngle (p • v) F (c + i) ∧ rowAngle (p • v) F (c + i) ≤ hi := by
  rw [rowAngle_smul_add]
  refine potAngle_smul_mem (fun j => ?_) (fun j => ?_) hp0 hp1 i
  · have h := hlo j
    rwa [rowAngle_add_corner] at h
  · have h := hhi j
    rwa [rowAngle_add_corner] at h

theorem rowAngle_smul_le_or {v : ℤ × ℤ → ℝ} {F : LatFace} {c : Fin 3} {lo p : ℝ}
    (hlo : ∀ i, lo ≤ rowAngle (p • v) F (c + i)) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin 3) :
    rowAngle (p • v) F (c + i) ≤ (π - lo) / 2 ∨ rowAngle (p • v) F (c + i) ≤ rowAngle v F (c + i) := by
  rw [rowAngle_smul_add, rowAngle_add_corner]
  refine potAngle_smul_le_or (fun j => ?_) hp0 hp1 i
  have h := hlo j
  rwa [rowAngle_smul_add] at h

/-! ## The margins along a segment -/

/-- The constants at `d = 4, 5`: `lo = 2π/3 − 2π/d > 0`, `hi = 2π/d < π`, `0 < g ≤ π/2`, `g ≤ lo` and
`(π − lo)/2 + hi ≤ π − g`, `g = gapOf d`. -/
theorem margin_consts {d : ℕ} (hd : d = 4 ∨ d = 5) :
    0 < 2 * π / 3 - 2 * π / d ∧ 2 * π / d < π ∧ 0 < FinMargin.gapOf d ∧ FinMargin.gapOf d ≤ π / 2 ∧
      FinMargin.gapOf d ≤ 2 * π / 3 - 2 * π / d ∧
      (π - (2 * π / 3 - 2 * π / d)) / 2 + 2 * π / d ≤ π - FinMargin.gapOf d := by
  have hπ := Real.pi_pos
  rcases hd with rfl | rfl
  · have hg : FinMargin.gapOf 4 = π / 12 := by rw [FinMargin.gapOf, if_pos rfl]
    rw [hg]
    push_cast
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · have hg : FinMargin.gapOf 5 = π / 5 := by rw [FinMargin.gapOf, if_neg (by decide : (5 : ℕ) ≠ 4)]
    rw [hg]
    push_cast
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The margins hold along the segment `p ↦ p • v`, `0 ≤ p ≤ 1`. -/
theorem isLatMargin_smul {d : ℕ} (hd : d = 4 ∨ d = 5) {v : ℤ × ℤ → ℝ} (h : IsLatMargin d v) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsLatMargin d (p • v) := by
  obtain ⟨-, -, -, -, hgl, hgap⟩ := margin_consts hd
  have hmem : ∀ z k i, 2 * π / 3 - 2 * π / d ≤ rowAngle (p • v) (sector z k).1 ((sector z k).2 + i) ∧
      rowAngle (p • v) (sector z k).1 ((sector z k).2 + i) ≤ 2 * π / d := fun z k i =>
    rowAngle_smul_mem (h.angle_ge z k) (h.angle_le z k) hp0 hp1 i
  refine ⟨fun z k i => (hmem z k i).1, fun z k i => (hmem z k i).2, fun z j => ?_⟩
  have h1 := rowAngle_smul_le_or (fun i => (hmem z j i).1) hp0 hp1 2
  have h2 := rowAngle_smul_le_or (fun i => (hmem z (j + 5) i).1) hp0 hp1 1
  have h3 := (hmem z j 2).2
  have h4 := (hmem z (j + 5) 1).2
  have h5 := h.gap z j
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

theorem sin_pos_of_isLatMargin {d : ℕ} (hd : d = 4 ∨ d = 5) {v : ℤ × ℤ → ℝ} (h : IsLatMargin d v)
    (z : ℤ × ℤ) (k : Fin 6) (i : Fin 3) : 0 < Real.sin (rowAngle v (sector z k).1 ((sector z k).2 + i)) := by
  obtain ⟨hlo, hhi, -⟩ := margin_consts hd
  exact Real.sin_pos_of_pos_of_lt_pi (hlo.trans_le (h.angle_ge z k i)) ((h.angle_le z k i).trans_lt hhi)

/-! ## The weights -/

/-- The weight of the edge from `z` to `z + ustep j`: the cotangents of the two angles opposite it, at corner `2` of
face `j` and corner `1` of face `j + 5` (nw113 (10)). -/
def latW (u : ℤ × ℤ → ℝ) (z : ℤ × ℤ) (j : Fin 6) : ℝ :=
  Real.cot (rowAngle u (sector z j).1 ((sector z j).2 + 2)) +
    Real.cot (rowAngle u (sector z (j + 5)).1 ((sector z (j + 5)).2 + 1))

theorem cot_le_cot_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) : Real.cot b ≤ Real.cot a := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (hab.trans_lt hb)
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hab) hb
  have h := cot_sub_cot hsb.ne' hsa.ne'
  have hn : Real.sin (a - b) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  have hq : Real.sin (a - b) / (Real.sin b * Real.sin a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hn (mul_pos hsb hsa).le
  linarith

theorem cot_add_cot_eq_sin_div {a b : ℝ} (ha : Real.sin a ≠ 0) (hb : Real.sin b ≠ 0) :
    Real.cot a + Real.cot b = Real.sin (a + b) / (Real.sin a * Real.sin b) := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_add]
  field_simp
  ring

theorem sin_le_sin_of_mem {g s : ℝ} (hg : 0 ≤ g) (hgs : g ≤ s) (hs : s ≤ π - g) : Real.sin g ≤ Real.sin s := by
  have hπ := Real.pi_pos
  rcases le_total s (π / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hgs
  · rw [← Real.sin_pi_sub s]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- Two angles at least `lo > 0` summing to at most `π − g`, `0 < g ≤ lo`: their cotangents sum to between `sin g`
and `2 cot lo`. -/
theorem cot_add_cot_mem {a b lo g : ℝ} (hlo : 0 < lo) (hg : 0 < g) (hgl : g ≤ lo) (ha : lo ≤ a) (hb : lo ≤ b)
    (hab : a + b ≤ π - g) :
    Real.sin g ≤ Real.cot a + Real.cot b ∧ Real.cot a + Real.cot b ≤ 2 * Real.cot lo := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨?_, ?_⟩
  · rw [cot_add_cot_eq_sin_div hsa.ne' hsb.ne']
    have h1 : Real.sin g ≤ Real.sin (a + b) := sin_le_sin_of_mem hg.le (by linarith) hab
    have hsg : 0 < Real.sin g := Real.sin_pos_of_pos_of_lt_pi hg (by linarith)
    have h2 : Real.sin a * Real.sin b ≤ 1 := by
      nlinarith [Real.sin_le_one a, Real.sin_le_one b]
    exact h1.trans (le_div_self (hsg.le.trans h1) (mul_pos hsa hsb) h2)
  · have h1 := cot_le_cot_of_le hlo ha (by linarith)
    have h2 := cot_le_cot_of_le hlo hb (by linarith)
    linarith

/-- The weight bounds of nw113 (11), with constants (`E1B2-PLAN.md` §2 (b)). -/
theorem latW_mem {d : ℕ} (hd : d = 4 ∨ d = 5) {u : ℤ × ℤ → ℝ} (h : IsLatMargin d u) (z : ℤ × ℤ) (j : Fin 6) :
    Real.sin (FinMargin.gapOf d) ≤ latW u z j ∧ latW u z j ≤ 2 * Real.cot (2 * π / 3 - 2 * π / d) := by
  obtain ⟨hlo, -, hg, -, hgl, -⟩ := margin_consts hd
  unfold latW
  exact cot_add_cot_mem hlo hg hgl (h.angle_ge z j 2) (h.angle_ge z (j + 5) 1) (h.gap z j)

/-- The weight of an edge is the same from either end. -/
theorem latW_symm (u : ℤ × ℤ → ℝ) (z : ℤ × ℤ) (j : Fin 6) : latW u (z + ustep j) (j + 3) = latW u z j := by
  obtain ⟨a, b⟩ := z
  fin_cases j <;> simp [latW, sector, ustep] <;> ring_nf

/-! ## The derivative along a segment -/

theorem continuous_rowAngle_smul (v : ℤ × ℤ → ℝ) (F : LatFace) (c : Fin 3) :
    Continuous fun p : ℝ => rowAngle (p • v) F c := by
  simp only [rowAngle, triAngle, Pi.smul_apply, smul_eq_mul]
  refine Real.continuous_arccos.comp (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_)
  positivity

theorem continuousOn_latW {d : ℕ} (hd : d = 4 ∨ d = 5) {v : ℤ × ℤ → ℝ} (h : IsLatMargin d v) (z : ℤ × ℤ)
    (j : Fin 6) : ContinuousOn (fun p : ℝ => latW (p • v) z j) (Set.Icc 0 1) := by
  have hcot : ∀ (k : Fin 6) (i : Fin 3), ContinuousOn
      (fun p : ℝ => Real.cot (rowAngle (p • v) (sector z k).1 ((sector z k).2 + i))) (Set.Icc 0 1) := by
    intro k i
    have hr := continuous_rowAngle_smul v (sector z k).1 ((sector z k).2 + i)
    simp only [Real.cot_eq_cos_div_sin]
    refine ContinuousOn.div (Real.continuous_cos.comp hr).continuousOn (Real.continuous_sin.comp hr).continuousOn
      fun p hp => ?_
    exact (sin_pos_of_isLatMargin hd (isLatMargin_smul hd h hp.1 hp.2) z k i).ne'
  exact (hcot j 2).add (hcot (j + 5) 1)

/-- The derivative of an angle of the sides `e^{t (v₁ + v₂)}`, `e^{t (v₂ + v₀)}`, `e^{t (v₀ + v₁)}` in `t`
(`hasDerivAt_triAngle`). -/
theorem hasDerivAt_triAngle_smul (v0 v1 v2 : ℝ) {p : ℝ}
    (hs : TriStrict (Real.exp (p * v1 + p * v2)) (Real.exp (p * v2 + p * v0)) (Real.exp (p * v0 + p * v1))) :
    HasDerivAt
      (fun t : ℝ => triAngle (Real.exp (t * v1 + t * v2)) (Real.exp (t * v2 + t * v0)) (Real.exp (t * v0 + t * v1)))
      (Real.cot (triAngle (Real.exp (p * v0 + p * v1)) (Real.exp (p * v1 + p * v2)) (Real.exp (p * v2 + p * v0))) *
          (v1 - v0) +
        Real.cot (triAngle (Real.exp (p * v2 + p * v0)) (Real.exp (p * v0 + p * v1)) (Real.exp (p * v1 + p * v2))) *
          (v2 - v0)) p := by
  rw [cot_triAngle hs.rot.rot, cot_triAngle hs.rot]
  refine (hasDerivAt_triAngle (a := fun t => Real.exp (t * v1 + t * v2)) (b := fun t => Real.exp (t * v2 + t * v0))
    (c := fun t => Real.exp (t * v0 + t * v1)) (s := p) hs
    ((hasDerivAt_mul_const v1).add (hasDerivAt_mul_const v2)).exp
    ((hasDerivAt_mul_const v2).add (hasDerivAt_mul_const v0)).exp
    ((hasDerivAt_mul_const v0).add (hasDerivAt_mul_const v1)).exp).congr_deriv ?_
  ring

/-- The derivative of an angle along the segment `t ↦ t • v` at a strict face: the cotangents of the other two angles
times the differences of `v` along the two sides at the corner. -/
theorem hasDerivAt_rowAngle_smul (v : ℤ × ℤ → ℝ) (F : LatFace) (c : Fin 3) {p : ℝ}
    (hs : 0 < Real.sin (rowAngle (p • v) F c)) :
    HasDerivAt (fun t : ℝ => rowAngle (t • v) F c)
      (Real.cot (rowAngle (p • v) F (c + 2)) * (v (corner F (c + 1)) - v (corner F c)) +
        Real.cot (rowAngle (p • v) F (c + 1)) * (v (corner F (c + 2)) - v (corner F c))) p := by
  simp only [rowAngle, fin3_add_two_add_one, fin3_add_two_add_two, fin3_add_one_add_one, fin3_add_one_add_two,
    Pi.smul_apply, smul_eq_mul] at hs ⊢
  exact hasDerivAt_triAngle_smul _ _ _ (triStrict_of_sin_pos (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _) hs)

/-- The derivative of the angle sum at `z` along the segment, the six faces collected by edges (nw113 (10)). -/
theorem hasDerivAt_latExcess_smul (v : ℤ × ℤ → ℝ) (z : ℤ × ℤ) {p : ℝ}
    (hs : ∀ k, 0 < Real.sin (rowAngle (p • v) (sector z k).1 (sector z k).2)) :
    HasDerivAt (fun t : ℝ => latExcess (t • v) z) (∑ j, latW (p • v) z j * (v (z + ustep j) - v z)) p := by
  have hfun : (fun t : ℝ => latExcess (t • v) z) =
      fun t => ∑ k, rowAngle (t • v) (sector z k).1 (sector z k).2 - 2 * π := by
    funext t
    rw [latExcess, starSum_eq_sum_sector]
  have hd : ∀ k ∈ (Finset.univ : Finset (Fin 6)), HasDerivAt
      (fun t : ℝ => rowAngle (t • v) (sector z k).1 (sector z k).2)
      (Real.cot (rowAngle (p • v) (sector z k).1 ((sector z k).2 + 2)) * (v (z + ustep k) - v z) +
        Real.cot (rowAngle (p • v) (sector z k).1 ((sector z k).2 + 1)) * (v (z + ustep (k + 1)) - v z)) p := by
    intro k _
    obtain ⟨h0, h1, h2⟩ := corner_sector z k
    have h := hasDerivAt_rowAngle_smul v (sector z k).1 (sector z k).2 (hs k)
    rwa [h0, h1, h2] at h
  rw [hfun]
  refine ((HasDerivAt.fun_sum hd).sub_const (2 * π)).congr_deriv ?_
  simp only [latW, Fin.sum_univ_six, show (0 : Fin 6) + 1 = 1 from rfl, show (1 : Fin 6) + 1 = 2 from rfl,
    show (2 : Fin 6) + 1 = 3 from rfl, show (3 : Fin 6) + 1 = 4 from rfl, show (4 : Fin 6) + 1 = 5 from rfl,
    show (5 : Fin 6) + 1 = 0 from rfl, show (0 : Fin 6) + 5 = 5 from rfl, show (1 : Fin 6) + 5 = 0 from rfl,
    show (2 : Fin 6) + 5 = 1 from rfl, show (3 : Fin 6) + 5 = 2 from rfl, show (4 : Fin 6) + 5 = 3 from rfl,
    show (5 : Fin 6) + 5 = 4 from rfl]
  ring

/-- At the zero row every angle is `π/3`. -/
theorem rowAngle_zero_fun (F : LatFace) (c : Fin 3) : rowAngle (0 : ℤ × ℤ → ℝ) F c = π / 3 := by
  have h := rowAngle_add_corner (0 : ℤ × ℤ → ℝ) F c 0
  rw [add_zero] at h
  rw [h]
  exact FinMargin.potAngle_eq_of_const (fun k l => rfl) 0

theorem latExcess_zero_smul (v : ℤ × ℤ → ℝ) (z : ℤ × ℤ) : latExcess ((0 : ℝ) • v) z = 0 := by
  rw [zero_smul, latExcess, starSum_eq_sum_sector]
  simp only [rowAngle_zero_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

/-! ## The averaged operator -/

/-- The operator of the weights `w`, positive (nw113 (9)): `Σ_j w z j (u z − u (z + ustep j))`. -/
def latLap (w : ℤ × ℤ → Fin 6 → ℝ) (u : ℤ × ℤ → ℝ) (z : ℤ × ℤ) : ℝ :=
  ∑ j, w z j * (u z - u (z + ustep j))

/-- The averaged weights `∫₀¹ latW (p • v) z j dp` (nw113 (12)). -/
def avgW (v : ℤ × ℤ → ℝ) (z : ℤ × ℤ) (j : Fin 6) : ℝ := ∫ p in (0 : ℝ)..1, latW (p • v) z j

/-- nw113 (12): the averaged operator applied to `v` is minus its excess. -/
theorem latLap_avgW {d : ℕ} (hd : d = 4 ∨ d = 5) {v : ℤ × ℤ → ℝ} (h : IsLatMargin d v) (z : ℤ × ℤ) :
    latLap (avgW v) v z = -latExcess v z := by
  have hderiv : ∀ p ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => latExcess (t • v) z)
      (∑ j, latW (p • v) z j * (v (z + ustep j) - v z)) p := by
    intro p hp
    rw [Set.uIcc_of_le zero_le_one] at hp
    refine hasDerivAt_latExcess_smul v z fun k => ?_
    have hk := sin_pos_of_isLatMargin hd (isLatMargin_smul hd h hp.1 hp.2) z k 0
    rwa [add_zero] at hk
  have hcont : ∀ j ∈ (Finset.univ : Finset (Fin 6)),
      ContinuousOn (fun p : ℝ => latW (p • v) z j * (v (z + ustep j) - v z)) (Set.Icc 0 1) :=
    fun j _ => (continuousOn_latW hd h z j).mul continuousOn_const
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin 6)),
      IntervalIntegrable (fun p : ℝ => latW (p • v) z j * (v (z + ustep j) - v z)) MeasureTheory.volume 0 1 :=
    fun j hj => (hcont j hj).intervalIntegrable_of_Icc zero_le_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_finset_sum _ hcont).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_finset_sum hint, one_smul, latExcess_zero_smul, sub_zero] at hFTC
  simp only [intervalIntegral.integral_mul_const] at hFTC
  have hsum : ∑ j, avgW v z j * (v (z + ustep j) - v z) = latExcess v z := by
    simp only [avgW]
    exact hFTC
  rw [latLap, ← hsum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The averaged weights have the bounds of the weights (nw113 (11)). -/
theorem avgW_mem {d : ℕ} (hd : d = 4 ∨ d = 5) {v : ℤ × ℤ → ℝ} (h : IsLatMargin d v) (z : ℤ × ℤ) (j : Fin 6) :
    Real.sin (FinMargin.gapOf d) ≤ avgW v z j ∧ avgW v z j ≤ 2 * Real.cot (2 * π / 3 - 2 * π / d) := by
  have hint : IntervalIntegrable (fun p : ℝ => latW (p • v) z j) MeasureTheory.volume 0 1 :=
    (continuousOn_latW hd h z j).intervalIntegrable_of_Icc zero_le_one
  have hmem : ∀ p ∈ Set.Icc (0 : ℝ) 1, Real.sin (FinMargin.gapOf d) ≤ latW (p • v) z j ∧
      latW (p • v) z j ≤ 2 * Real.cot (2 * π / 3 - 2 * π / d) := fun p hp =>
    latW_mem hd (isLatMargin_smul hd h hp.1 hp.2) z j
  constructor
  · have h1 := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint
      fun p hp => (hmem p hp).1
    simpa [avgW] using h1
  · have h1 := intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
      fun p hp => (hmem p hp).2
    simpa [avgW] using h1

/-- The averaged weight of an edge is the same from either end. -/
theorem avgW_symm (v : ℤ × ℤ → ℝ) (z : ℤ × ℤ) (j : Fin 6) : avgW v (z + ustep j) (j + 3) = avgW v z j := by
  simp only [avgW, latW_symm]

/-! ## Part 1's rows -/

theorem latLap_eq_zero_of_isMarginRow {d R : ℕ} (hd : d = 4 ∨ d = 5) {x : CornerRow.ConeLabel → ℝ}
    (h : FinMargin.IsMarginRow d R x) {z : ℤ × ℤ} (hz : z ≠ 0) (hR : (latPos z).1 + (latPos z).2 < R) :
    latLap (avgW (latLift (rowPos x))) (latLift (rowPos x)) z = 0 := by
  rw [latLap_avgW hd (isLatMargin_of_isMarginRow h), latExcess_eq_zero_of_isMarginRow h hz hR, neg_zero]

theorem latLap_zero_of_isMarginRow {d R : ℕ} (hd : d = 4 ∨ d = 5) {x : CornerRow.ConeLabel → ℝ}
    (h : FinMargin.IsMarginRow d R x) :
    latLap (avgW (latLift (rowPos x))) (latLift (rowPos x)) 0 = 2 * π - 12 * π / d := by
  rw [latLap_avgW hd (isLatMargin_of_isMarginRow h), latExcess_zero_of_isMarginRow h, neg_sub]

theorem latLap_eq_zero_of_isLimitRow {d : ℕ} (hd : d = 4 ∨ d = 5) {Q : CornerRow.ConeLabel → ℝ}
    (h : FinLimit.IsLimitRow d Q) {z : ℤ × ℤ} (hz : z ≠ 0) :
    latLap (avgW (latLift (rowPos Q))) (latLift (rowPos Q)) z = 0 := by
  rw [latLap_avgW hd (isLatMargin_of_isLimitRow h), latExcess_eq_zero_of_isLimitRow h hz, neg_zero]

theorem latLap_zero_of_isLimitRow {d : ℕ} (hd : d = 4 ∨ d = 5) {Q : CornerRow.ConeLabel → ℝ}
    (h : FinLimit.IsLimitRow d Q) :
    latLap (avgW (latLift (rowPos Q))) (latLift (rowPos Q)) 0 = 2 * π - 12 * π / d := by
  rw [latLap_avgW hd (isLatMargin_of_isLimitRow h), latExcess_zero_of_isLimitRow h, neg_sub]

end

end FixedSep.AvgOp
