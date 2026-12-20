import FixedSep.AvgOp

/-!
# E1b part 3, packet 10: the translated operator

The translated operator of step 5 (nw113's lines 278–289 of the frozen copy), as `notes/e1-trial/E1B3-PLAN.md` §2
sets it out: for a function `q` on the lattice and a step `e`, the difference `transDiff q e y = q (y + e) − q y`
(nw113's `d_e`) and the weights `transW q e y j = ∫₀¹ latW (q + t • transDiff q e) y j dt` (nw113's `A_e`), the same
from either end of an edge (`transW_symm`). Along the segment `t ↦ u + t • v` the angle sum at `z` has the derivative
`Σ_j latW (u + t • v) z j (v (z + ustep j) − v z)` where the faces at `z` are strict (`hasDerivAt_latExcess_line`,
packet 6's `hasDerivAt_latExcess_smul` from `u` instead of `0`), and the angle sum of a translate is the translated
angle sum (`latExcess_comp_add`). The segment from `q` to `q (· + e)` is `q + t • transDiff q e`, so where its faces
at `y` stay strict, `latLap (transW q e) (transDiff q e) y = latExcess q y − latExcess q (y + e)` (`latLap_transW`).

The faces stay strict, and the weights bounded, where they are near-equilateral (`IsNearEq q y`: at each face at `y`,
the values of `q` at the other two corners differ from `q y` and from each other by at most `0.09`). At a corner,
`cos A = (b/c + c/b)/2 − a²/(2bc)` (packet 6's `potAngle_eq_arccos`), in `[1/3, 7/10]` when the corner values differ
by at most `0.09`, by `1 + x ≤ eˣ ≤ 1/(1 − x)`; so the angle lies in `[π/4, 5π/12]` (`potAngle_mem_of_near`,
`rowAngle_mem_of_nearEq`) and each weight in `[2 cot(5π/12), 2]` (`latW_mem_of_nearEq`). Near-equilateral faces at
`y` and at `y + e` give near-equilateral faces at `y` all along the segment, whose values are averages of the two ends
(`nearEq_line`); then `latLap_transW` holds and `transW q e y j` lies in `[2 cot(5π/12), 2]` (`transW_mem`). For part
1's limit rows, `latExcess` of the lift is `0` off `0` (packet 5's `latExcess_eq_zero_of_isLimitRow`), so
`latLap (transW q̃ e) (transDiff q̃ e) y = 0` for `y ∉ {0, −e}` with near-equilateral faces at `y` and at `y + e`
(`latLap_transW_eq_zero_of_isLimitRow`). That the faces are near-equilateral far from `0` is packet 11's, from (19).

Departure from the math desk's note 2 on the plan, in the proof only: the same formula for `cos A`, with the cruder
bounds `1 + x ≤ eˣ ≤ 1/(1 − x)`, so `cos A ∈ [1/3, 7/10]` rather than `[0.401, 0.587]`; both lie inside
`[cos(5π/12), cos(π/4)] = [0.259, 0.707]`.

The math desk's note 1 on E1c's plan (its `e` is E1c's error, not the step `e` here): E1c's departures from
fixed-base §4 make the cones' share of `e` `O(K^{−1/4} log³K)`, not the proof's `K^{−1/2} log³K`, so the Lean proof
gives `e → 0`, not the proof's rate.

* `hasDerivAt_triAngle_line`, `hasDerivAt_rowAngle_line`, `hasDerivAt_latExcess_line`, `continuous_rowAngle_line`,
  `continuousOn_latW_line`: the derivative along a segment;
* `rowAngle_comp_add`, `latExcess_comp_add`: translates;
* `IsNearEq`, `arccos_mem_of_mem`, `potAngle_mem_of_near`, `rowAngle_mem_of_nearEq`, `sin_pos_of_nearEq`,
  `cot_five_pi_div_twelve_pos`, `latW_mem_of_nearEq`: the near-equilateral bound;
* `abs_line_sub_le`, `transDiff`, `transW`, `transW_symm`, `add_transDiff`, `nearEq_line`, `latLap_transW`,
  `transW_mem`, `latLap_transW_eq_zero_of_isLimitRow`: the translated operator.
-/

set_option autoImplicit false

namespace FixedSep.LatTranslate

noncomputable section

open FixedSep Seam LatLift AvgOp Fin.NatCast
open scoped Real

/-! ## The derivative along a segment -/

/-- The derivative of an angle of the sides `e^{(a₁ + t v₁) + (a₂ + t v₂)}`, … in `t` (`hasDerivAt_triAngle`). -/
theorem hasDerivAt_triAngle_line (a0 a1 a2 v0 v1 v2 : ℝ) {p : ℝ}
    (hs : TriStrict (Real.exp ((a1 + p * v1) + (a2 + p * v2))) (Real.exp ((a2 + p * v2) + (a0 + p * v0)))
      (Real.exp ((a0 + p * v0) + (a1 + p * v1)))) :
    HasDerivAt
      (fun t : ℝ => triAngle (Real.exp ((a1 + t * v1) + (a2 + t * v2))) (Real.exp ((a2 + t * v2) + (a0 + t * v0)))
        (Real.exp ((a0 + t * v0) + (a1 + t * v1))))
      (Real.cot (triAngle (Real.exp ((a0 + p * v0) + (a1 + p * v1))) (Real.exp ((a1 + p * v1) + (a2 + p * v2)))
          (Real.exp ((a2 + p * v2) + (a0 + p * v0)))) * (v1 - v0) +
        Real.cot (triAngle (Real.exp ((a2 + p * v2) + (a0 + p * v0))) (Real.exp ((a0 + p * v0) + (a1 + p * v1)))
          (Real.exp ((a1 + p * v1) + (a2 + p * v2)))) * (v2 - v0)) p := by
  rw [cot_triAngle hs.rot.rot, cot_triAngle hs.rot]
  refine (hasDerivAt_triAngle (a := fun t => Real.exp ((a1 + t * v1) + (a2 + t * v2)))
    (b := fun t => Real.exp ((a2 + t * v2) + (a0 + t * v0))) (c := fun t => Real.exp ((a0 + t * v0) + (a1 + t * v1)))
    (s := p) hs
    (((hasDerivAt_mul_const v1).const_add a1).add ((hasDerivAt_mul_const v2).const_add a2)).exp
    (((hasDerivAt_mul_const v2).const_add a2).add ((hasDerivAt_mul_const v0).const_add a0)).exp
    (((hasDerivAt_mul_const v0).const_add a0).add ((hasDerivAt_mul_const v1).const_add a1)).exp).congr_deriv ?_
  ring

/-- The derivative of an angle along the segment `t ↦ u + t • v` at a strict face: the cotangents of the other two
angles times the differences of `v` along the two sides at the corner. -/
theorem hasDerivAt_rowAngle_line (u v : ℤ × ℤ → ℝ) (F : LatFace) (c : Fin 3) {p : ℝ}
    (hs : 0 < Real.sin (rowAngle (u + p • v) F c)) :
    HasDerivAt (fun t : ℝ => rowAngle (u + t • v) F c)
      (Real.cot (rowAngle (u + p • v) F (c + 2)) * (v (corner F (c + 1)) - v (corner F c)) +
        Real.cot (rowAngle (u + p • v) F (c + 1)) * (v (corner F (c + 2)) - v (corner F c))) p := by
  simp only [rowAngle, fin3_add_two_add_one, fin3_add_two_add_two, fin3_add_one_add_one, fin3_add_one_add_two,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
  exact hasDerivAt_triAngle_line _ _ _ _ _ _
    (triStrict_of_sin_pos (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _) hs)

/-- The derivative of the angle sum at `z` along the segment `t ↦ u + t • v`, the six faces collected by edges. -/
theorem hasDerivAt_latExcess_line (u v : ℤ × ℤ → ℝ) (z : ℤ × ℤ) {p : ℝ}
    (hs : ∀ k, 0 < Real.sin (rowAngle (u + p • v) (sector z k).1 (sector z k).2)) :
    HasDerivAt (fun t : ℝ => latExcess (u + t • v) z) (∑ j, latW (u + p • v) z j * (v (z + ustep j) - v z)) p := by
  have hfun : (fun t : ℝ => latExcess (u + t • v) z) =
      fun t => ∑ k, rowAngle (u + t • v) (sector z k).1 (sector z k).2 - 2 * π := by
    funext t
    rw [latExcess, starSum_eq_sum_sector]
  have hd : ∀ k ∈ (Finset.univ : Finset (Fin 6)), HasDerivAt
      (fun t : ℝ => rowAngle (u + t • v) (sector z k).1 (sector z k).2)
      (Real.cot (rowAngle (u + p • v) (sector z k).1 ((sector z k).2 + 2)) * (v (z + ustep k) - v z) +
        Real.cot (rowAngle (u + p • v) (sector z k).1 ((sector z k).2 + 1)) * (v (z + ustep (k + 1)) - v z)) p := by
    intro k _
    obtain ⟨h0, h1, h2⟩ := corner_sector z k
    have h := hasDerivAt_rowAngle_line u v (sector z k).1 (sector z k).2 (hs k)
    rwa [h0, h1, h2] at h
  rw [hfun]
  refine ((HasDerivAt.fun_sum hd).sub_const (2 * π)).congr_deriv ?_
  simp only [latW, Fin.sum_univ_six, show (0 : Fin 6) + 1 = 1 from rfl, show (1 : Fin 6) + 1 = 2 from rfl,
    show (2 : Fin 6) + 1 = 3 from rfl, show (3 : Fin 6) + 1 = 4 from rfl, show (4 : Fin 6) + 1 = 5 from rfl,
    show (5 : Fin 6) + 1 = 0 from rfl, show (0 : Fin 6) + 5 = 5 from rfl, show (1 : Fin 6) + 5 = 0 from rfl,
    show (2 : Fin 6) + 5 = 1 from rfl, show (3 : Fin 6) + 5 = 2 from rfl, show (4 : Fin 6) + 5 = 3 from rfl,
    show (5 : Fin 6) + 5 = 4 from rfl]
  ring

theorem continuous_rowAngle_line (u v : ℤ × ℤ → ℝ) (F : LatFace) (c : Fin 3) :
    Continuous fun p : ℝ => rowAngle (u + p • v) F c := by
  simp only [rowAngle, triAngle, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Real.continuous_arccos.comp (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_)
  positivity

theorem continuousOn_latW_line {u v : ℤ × ℤ → ℝ} {z : ℤ × ℤ}
    (h : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ (k : Fin 6) (i : Fin 3),
      0 < Real.sin (rowAngle (u + p • v) (sector z k).1 ((sector z k).2 + i))) (j : Fin 6) :
    ContinuousOn (fun p : ℝ => latW (u + p • v) z j) (Set.Icc 0 1) := by
  have hcot : ∀ (k : Fin 6) (i : Fin 3), ContinuousOn
      (fun p : ℝ => Real.cot (rowAngle (u + p • v) (sector z k).1 ((sector z k).2 + i))) (Set.Icc 0 1) := by
    intro k i
    have hr := continuous_rowAngle_line u v (sector z k).1 ((sector z k).2 + i)
    simp only [Real.cot_eq_cos_div_sin]
    exact ContinuousOn.div (Real.continuous_cos.comp hr).continuousOn (Real.continuous_sin.comp hr).continuousOn
      fun p hp => (h p hp k i).ne'
  exact (hcot j 2).add (hcot (j + 5) 1)

/-! ## Translates -/

theorem rowAngle_comp_add (q : ℤ × ℤ → ℝ) (e : ℤ × ℤ) (F : LatFace) (c : Fin 3) :
    rowAngle (fun y => q (y + e)) F c = rowAngle q (transFace F e) c := by
  simp only [rowAngle, corner_transFace]

/-- The angle sum of a translate is the translated angle sum. -/
theorem latExcess_comp_add (q : ℤ × ℤ → ℝ) (e z : ℤ × ℤ) :
    latExcess (fun y => q (y + e)) z = latExcess q (z + e) := by
  rw [latExcess, latExcess, starSum_eq_sum_sector, starSum_eq_sum_sector]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : (sector (z + e) k).2 = (sector z k).2 := by fin_cases k <;> simp [sector]
  rw [rowAngle_comp_add q e, LatBand.sector_add_fst, h2]

/-! ## The near-equilateral bound -/

/-- The faces at `z` are near-equilateral for `u`: at each, the values at the other two corners differ from `u z` and
from each other by at most `0.09`. -/
def IsNearEq (u : ℤ × ℤ → ℝ) (z : ℤ × ℤ) : Prop :=
  ∀ k : Fin 6, |u (z + ustep k) - u z| ≤ 9 / 100 ∧ |u (z + ustep k) - u (z + ustep (k + 1))| ≤ 9 / 100

theorem arccos_mem_of_mem {X : ℝ} (hlo : 1 / 3 ≤ X) (hhi : X ≤ 7 / 10) :
    π / 4 ≤ Real.arccos X ∧ Real.arccos X ≤ 5 * π / 12 := by
  have hc5 : Real.cos (5 * π / 12) ≤ 1 / 3 := by
    rw [show 5 * π / 12 = π / 2 - π / 12 by ring, Real.cos_pi_div_two_sub]
    have := Real.sin_lt (show 0 < π / 12 by positivity)
    linarith [Real.pi_le_four]
  have hs2 : (7 : ℝ) / 10 ≤ √2 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  constructor
  · calc π / 4 = Real.arccos (Real.cos (π / 4)) :=
          (Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])).symm
      _ ≤ Real.arccos X := Real.arccos_le_arccos (by rw [Real.cos_pi_div_four]; linarith)
  · calc Real.arccos X ≤ Real.arccos (Real.cos (5 * π / 12)) := Real.arccos_le_arccos (by linarith)
      _ = 5 * π / 12 := Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

/-- A corner whose values differ by at most `0.09` has its angle in `[π/4, 5π/12]`: `cos A ∈ [1/3, 7/10]`. -/
theorem potAngle_mem_of_near {y : Fin 3 → ℝ} (h : ∀ i i', |y i - y i'| ≤ 9 / 100) (i : Fin 3) :
    π / 4 ≤ TriPot.potAngle y i ∧ TriPot.potAngle y i ≤ 5 * π / 12 := by
  have ha := abs_le.1 (h (i + 2) (i + 1))
  have hb1 := abs_le.1 (h (i + 1) i)
  have hb2 := abs_le.1 (h (i + 2) i)
  have hE9 : Real.exp (9 / 100) ≤ 100 / 91 :=
    (Real.exp_bound_div_one_sub_of_interval (x := 9 / 100) (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have hE18 : Real.exp (18 / 100) ≤ 100 / 82 :=
    (Real.exp_bound_div_one_sub_of_interval (x := 18 / 100) (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have e1 := Real.add_one_le_exp (y (i + 2) - y (i + 1))
  have e2 := Real.add_one_le_exp (y (i + 1) - y (i + 2))
  have e3 := Real.add_one_le_exp ((y (i + 1) - y i) + (y (i + 2) - y i))
  have e4 : Real.exp (y (i + 2) - y (i + 1)) ≤ 100 / 91 := (Real.exp_le_exp.2 (by linarith)).trans hE9
  have e5 : Real.exp (y (i + 1) - y (i + 2)) ≤ 100 / 91 := (Real.exp_le_exp.2 (by linarith)).trans hE9
  have e6 : Real.exp ((y (i + 1) - y i) + (y (i + 2) - y i)) ≤ 100 / 82 :=
    (Real.exp_le_exp.2 (by linarith)).trans hE18
  rw [potAngle_eq_arccos]
  exact arccos_mem_of_mem (by linarith) (by linarith)

theorem rowAngle_mem_of_nearEq {u : ℤ × ℤ → ℝ} {z : ℤ × ℤ} (h : IsNearEq u z) (k : Fin 6) (i : Fin 3) :
    π / 4 ≤ rowAngle u (sector z k).1 ((sector z k).2 + i) ∧
      rowAngle u (sector z k).1 ((sector z k).2 + i) ≤ 5 * π / 12 := by
  rw [rowAngle_add_corner]
  obtain ⟨h0, h1, h2⟩ := corner_sector z k
  have hg : ∀ l : Fin 3, u (corner (sector z k).1 ((sector z k).2 + l)) = u z ∨
      u (corner (sector z k).1 ((sector z k).2 + l)) = u (z + ustep k) ∨
      u (corner (sector z k).1 ((sector z k).2 + l)) = u (z + ustep (k + 1)) := by
    intro l
    fin_cases l <;> simp [h0, h1, h2]
  have hk := h k
  have hk1 := h (k + 1)
  refine potAngle_mem_of_near (fun l l' => ?_) i
  rcases hg l with hl | hl | hl <;> rcases hg l' with hl' | hl' | hl' <;> simp only [hl, hl'] <;>
    first
    | exact hk.1
    | exact hk.2
    | exact hk1.1
    | (rw [abs_sub_comm]; exact hk.1)
    | (rw [abs_sub_comm]; exact hk.2)
    | (rw [abs_sub_comm]; exact hk1.1)
    | (rw [sub_self, abs_zero]; norm_num)

theorem sin_pos_of_nearEq {u : ℤ × ℤ → ℝ} {z : ℤ × ℤ} (h : IsNearEq u z) (k : Fin 6) (i : Fin 3) :
    0 < Real.sin (rowAngle u (sector z k).1 ((sector z k).2 + i)) := by
  obtain ⟨h1, h2⟩ := rowAngle_mem_of_nearEq h k i
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem cot_five_pi_div_twelve_pos : 0 < Real.cot (5 * π / 12) := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))

/-- The weights at near-equilateral faces lie in `[2 cot(5π/12), 2]`. -/
theorem latW_mem_of_nearEq {u : ℤ × ℤ → ℝ} {z : ℤ × ℤ} (h : IsNearEq u z) (j : Fin 6) :
    2 * Real.cot (5 * π / 12) ≤ latW u z j ∧ latW u z j ≤ 2 := by
  have hc : Real.cot (π / 4) = 1 := by
    have h2 : √2 / 2 ≠ 0 := by positivity
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self h2
  obtain ⟨a1, a2⟩ := rowAngle_mem_of_nearEq h j 2
  obtain ⟨b1, b2⟩ := rowAngle_mem_of_nearEq h (j + 5) 1
  have c1 := cot_le_cot_of_le (by positivity) a1 (by linarith [Real.pi_pos])
  have c2 := cot_le_cot_of_le (by linarith [Real.pi_pos]) a2 (by linarith [Real.pi_pos])
  have c3 := cot_le_cot_of_le (by positivity) b1 (by linarith [Real.pi_pos])
  have c4 := cot_le_cot_of_le (by linarith [Real.pi_pos]) b2 (by linarith [Real.pi_pos])
  unfold latW
  constructor <;> linarith

/-! ## The translated operator -/

theorem abs_line_sub_le {a a' b b' t : ℝ} (ha : |a' - a| ≤ 9 / 100) (hb : |b' - b| ≤ 9 / 100) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : |((1 - t) * a' + t * b') - ((1 - t) * a + t * b)| ≤ 9 / 100 := by
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have p1 : 0 ≤ (1 - t) * (9 / 100 - (a' - a)) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ t * (9 / 100 - (b' - b)) := mul_nonneg ht0 (by linarith)
  have p3 : 0 ≤ (1 - t) * (a' - a + 9 / 100) := mul_nonneg (by linarith) (by linarith)
  have p4 : 0 ≤ t * (b' - b + 9 / 100) := mul_nonneg ht0 (by linarith)
  rw [abs_le]
  constructor <;> nlinarith

/-- nw113's `d_e`: the difference of `q` and its translate by `e`. -/
def transDiff (q : ℤ × ℤ → ℝ) (e y : ℤ × ℤ) : ℝ := q (y + e) - q y

/-- nw113's `A_e`: the weights averaged along the segment from `q` to its translate by `e`. -/
def transW (q : ℤ × ℤ → ℝ) (e y : ℤ × ℤ) (j : Fin 6) : ℝ :=
  ∫ t in (0 : ℝ)..1, latW (q + t • transDiff q e) y j

/-- The translated weight of an edge is the same from either end. -/
theorem transW_symm (q : ℤ × ℤ → ℝ) (e y : ℤ × ℤ) (j : Fin 6) :
    transW q e (y + ustep j) (j + 3) = transW q e y j := by
  simp only [transW, latW_symm]

theorem add_transDiff (q : ℤ × ℤ → ℝ) (e : ℤ × ℤ) : q + transDiff q e = fun y => q (y + e) := by
  funext y
  simp only [Pi.add_apply, transDiff]
  ring

/-- Near-equilateral faces at `z` and at `z + e` give near-equilateral faces at `z` along the segment. -/
theorem nearEq_line {q : ℤ × ℤ → ℝ} {e z : ℤ × ℤ} (h0 : IsNearEq q z) (h1 : IsNearEq q (z + e)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : IsNearEq (q + t • transDiff q e) z := by
  have hv : ∀ y, (q + t • transDiff q e) y = (1 - t) * q y + t * q (y + e) := by
    intro y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, transDiff]
    ring
  intro k
  simp only [hv]
  rw [add_right_comm z (ustep k) e, add_right_comm z (ustep (k + 1)) e]
  exact ⟨abs_line_sub_le (h0 k).1 (h1 k).1 ht0 ht1, abs_line_sub_le (h0 k).2 (h1 k).2 ht0 ht1⟩

/-- nw113's subtraction and integration of (10): where the faces at `y` and at `y + e` are near-equilateral,
`L_{A_e} d_e (y) = latExcess q y − latExcess q (y + e)`. -/
theorem latLap_transW {q : ℤ × ℤ → ℝ} {e y : ℤ × ℤ} (h0 : IsNearEq q y) (h1 : IsNearEq q (y + e)) :
    latLap (transW q e) (transDiff q e) y = latExcess q y - latExcess q (y + e) := by
  have hs : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ (k : Fin 6) (i : Fin 3),
      0 < Real.sin (rowAngle (q + p • transDiff q e) (sector y k).1 ((sector y k).2 + i)) :=
    fun p hp k i => sin_pos_of_nearEq (nearEq_line h0 h1 hp.1 hp.2) k i
  have hderiv : ∀ p ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => latExcess (q + t • transDiff q e) y)
      (∑ j, latW (q + p • transDiff q e) y j * (transDiff q e (y + ustep j) - transDiff q e y)) p := by
    intro p hp
    rw [Set.uIcc_of_le zero_le_one] at hp
    refine hasDerivAt_latExcess_line q (transDiff q e) y fun k => ?_
    have hk := hs p hp k 0
    rwa [add_zero] at hk
  have hcont : ∀ j ∈ (Finset.univ : Finset (Fin 6)), ContinuousOn
      (fun p : ℝ => latW (q + p • transDiff q e) y j * (transDiff q e (y + ustep j) - transDiff q e y))
      (Set.Icc 0 1) :=
    fun j _ => (continuousOn_latW_line hs j).mul continuousOn_const
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin 6)), IntervalIntegrable
      (fun p : ℝ => latW (q + p • transDiff q e) y j * (transDiff q e (y + ustep j) - transDiff q e y))
      MeasureTheory.volume 0 1 :=
    fun j hj => (hcont j hj).intervalIntegrable_of_Icc zero_le_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_finset_sum _ hcont).intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_finset_sum hint, one_smul, zero_smul, add_zero, add_transDiff,
    latExcess_comp_add q e y] at hFTC
  simp only [intervalIntegral.integral_mul_const] at hFTC
  have hsum : ∑ j, transW q e y j * (transDiff q e (y + ustep j) - transDiff q e y) =
      latExcess q (y + e) - latExcess q y := by
    simp only [transW]
    exact hFTC
  rw [latLap, show latExcess q y - latExcess q (y + e) = -(latExcess q (y + e) - latExcess q y) by ring, ← hsum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The translated weights at near-equilateral faces lie in `[2 cot(5π/12), 2]`. -/
theorem transW_mem {q : ℤ × ℤ → ℝ} {e y : ℤ × ℤ} (h0 : IsNearEq q y) (h1 : IsNearEq q (y + e)) (j : Fin 6) :
    2 * Real.cot (5 * π / 12) ≤ transW q e y j ∧ transW q e y j ≤ 2 := by
  have hs : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ (k : Fin 6) (i : Fin 3),
      0 < Real.sin (rowAngle (q + p • transDiff q e) (sector y k).1 ((sector y k).2 + i)) :=
    fun p hp k i => sin_pos_of_nearEq (nearEq_line h0 h1 hp.1 hp.2) k i
  have hint : IntervalIntegrable (fun p : ℝ => latW (q + p • transDiff q e) y j) MeasureTheory.volume 0 1 :=
    (continuousOn_latW_line hs j).intervalIntegrable_of_Icc zero_le_one
  have hmem : ∀ p ∈ Set.Icc (0 : ℝ) 1, 2 * Real.cot (5 * π / 12) ≤ latW (q + p • transDiff q e) y j ∧
      latW (q + p • transDiff q e) y j ≤ 2 := fun p hp => latW_mem_of_nearEq (nearEq_line h0 h1 hp.1 hp.2) j
  constructor
  · have h := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint fun p hp => (hmem p hp).1
    simpa [transW] using h
  · have h := intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const fun p hp => (hmem p hp).2
    simpa [transW] using h

/-- For part 1's limit rows: `L_{A_e} d_e = 0` off `0` and `−e` where the faces at `y` and at `y + e` are
near-equilateral (packet 5's `latExcess_eq_zero_of_isLimitRow` at both points). -/
theorem latLap_transW_eq_zero_of_isLimitRow {d : ℕ} {Q : CornerRow.ConeLabel → ℝ} (h : FinLimit.IsLimitRow d Q)
    {e y : ℤ × ℤ} (hy : y ≠ 0) (hye : y + e ≠ 0) (h0 : IsNearEq (latLift (rowPos Q)) y)
    (h1 : IsNearEq (latLift (rowPos Q)) (y + e)) :
    latLap (transW (latLift (rowPos Q)) e) (transDiff (latLift (rowPos Q)) e) y = 0 := by
  rw [latLap_transW h0 h1, latExcess_eq_zero_of_isLimitRow h hy, latExcess_eq_zero_of_isLimitRow h hye, sub_zero]

end

end FixedSep.LatTranslate
