import FixedSep.LatHolder
import FixedSep.LatTranslate

/-!
# E1b part 3, packet 11: the tail

The tail of step 5 (nw113's (19)–(21), lines 271–300 of the frozen copy), as `notes/e1-trial/E1B3-PLAN.md` §1–2
sets it out, for a row `Q` with `FinLimit.IsLimitRow d Q`, `d ∈ {4, 5}`, and nw113's (16) as the hypothesis
`Q P ≤ K (10 + 8 log(1 + P.2.1 + P.2.2))` at the labels with `1 ≤ P.2.1`, the form of part 1's bound
(`LogBound.exists_isLimitRow_le`). On the lattice, `q̃ = latLift (rowPos Q)` then lies between `0` and
`K (10 + 8 log(1 + N(z)))` at every `z`, `0` included (`latLift_mem_log`), `N = latNorm`. The weights are packet 6's
`w̄ = avgW q̃`, in `[λ, Λ] = [sin g, 2 cot(2π/3 − 2π/d)]`, and packet 9's exponent `γ = log(1/θ)/log 16` with
`θ = 1800κ/(1 + 1800κ)`, `κ = Λ/λ`, is positive (`holderExp_pos`).

(19), `|q̃(z + e_j) − q̃(z)| ≤ (1105 √κ 64^γ + 18) K log(2 + N(z))/N(z)^γ` for `z ≠ 0` (`abs_sub_le_rpow`): packet 9's
(17) on `D(z, ⌊N(z)/2⌋)`, which misses `0`, for `q̃` less the midpoint of (16)'s bounds there
(`abs_sub_le_rpow_of_two_le`, `N(z) ≥ 2`); at `N(z) = 1`, (16) at both ends. Hence from some `r ≥ 1` on, the same for
every row with (16)'s bound for `K`, the faces at a point are near-equilateral (`exists_nearEq`, packet 10's
`IsNearEq`), and where `N(y) ≥ r + 1` the translated weights `A_e`, `e = e_i`, lie in `[2 cot(5π/12), 2]` with
`L_{A_e} d_e (y) = 0` (`transW_mem_of_le`, by packet 10's `transW_mem` and `latLap_transW_eq_zero_of_isLimitRow`).

(20), `E_z(⌊N(z)/4⌋) ≤ 202800 Λ K² log²(2 + N(z))` for `N(z) ≥ 4` (`discEnergy_le_log_sq`): packet 8's (C) from
`⌊N(z)/4⌋` to `⌊N(z)/2⌋` about the midpoint of (16)'s bounds there.

(21): for each `K` a constant `C`, the same for every row with (16)'s bound for `K`, with
`|q̃(z + e_j) − q̃(z)| ≤ C log(2 + N(z))/(1 + N(z))` at every `z` (`exists_abs_sub_le_log_div`). Where
`N(z) ≥ max(32, 2r + 2)` (`abs_sub_le_log_div_of_le`), packet 9's (18) for `d_e` and `A_e` on `D(z, ⌊N(z)/16⌋)`, whose
faces are near-equilateral, and (20) for the sum of `d_e²` over `D(z, 2⌊N(z)/16⌋)` (`mul_sum_sq_le_discEnergy`);
nearer `0`, (16) at both ends.

Departures from the plan's proofs, in the proofs only: (19) from `N(z) ≥ 2` on, with `N ≤ 2N(z)` on the disc rather
than `3N(z)/2`; (20) about the midpoint of (16)'s bounds rather than `0`.

The math desk's note 1 on E1c's plan (its `e` and `K` are E1c's, not the step `e` and (16)'s constant here): E1c's
departures from fixed-base §4 make the cones' share of `e` `O(K^{−1/4} log³K)`, not the proof's `K^{−1/2} log³K`, so
the Lean proof gives `e → 0`, not the proof's rate.

* `latNorm_center_le`, `latNorm_le_center`, `ne_zero_of_latNorm_pos`, `one_le_latNorm`, `one_le_log_two_add`,
  `two_thirds_le_log_two_add`, `five_add_four_log_le`, `sin_gapOf_pos`, `cot_margin_pos`, `holderExp_pos`,
  `exists_log_div_rpow_le`: preliminaries;
* `nonneg_of_le_log`, `latLift_mem_log`: (16) on the lattice;
* `abs_sub_le_rpow_of_two_le`, `abs_sub_le_rpow`: (19);
* `exists_nearEq`, `transW_mem_of_le`: near-equilateral faces and `A_e`'s bounds far out;
* `discEnergy_le_log_sq`: (20);
* `mul_sum_sq_le_discEnergy`, `abs_sub_le_log_div_of_le`, `exists_abs_sub_le_log_div`: (21).
-/

set_option autoImplicit false

namespace FixedSep.LatTail

noncomputable section

open FixedSep Seam LatLift AvgOp LatGreen LatDisc LatHolder LatTranslate Fin.NatCast
open Filter Topology
open scoped Real

/-! ### Preliminaries -/

/-- The norm at the centre `z` of a disc through `y`. -/
theorem latNorm_center_le (y z : ℤ × ℤ) : latNorm z ≤ latNorm y + latNorm (y - z) := by
  have h := latNorm_add_le y (-(y - z))
  rwa [latNorm_neg, show y + -(y - z) = z by abel] at h

/-- The norm at a point `y` of a disc about `z`. -/
theorem latNorm_le_center (y z : ℤ × ℤ) : latNorm y ≤ latNorm z + latNorm (y - z) := by
  have h := latNorm_add_le z (y - z)
  rwa [show z + (y - z) = y by abel] at h

theorem ne_zero_of_latNorm_pos {y : ℤ × ℤ} (h : 0 < latNorm y) : y ≠ 0 := by
  rintro rfl
  rw [latNorm_zero] at h
  exact lt_irrefl 0 h

theorem one_le_latNorm {z : ℤ × ℤ} (hz : z ≠ 0) : 1 ≤ latNorm z :=
  show 1 ≤ (latPos z).1 + (latPos z).2 from (one_le_latPos_fst hz).trans (Nat.le_add_right _ _)

theorem one_le_log_two_add {n : ℝ} (hn : 1 ≤ n) : 1 ≤ Real.log (2 + n) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.exp_one_lt_d9
  norm_num at h
  linarith

theorem two_thirds_le_log_two_add {n : ℝ} (hn : 0 ≤ n) : 2 / 3 ≤ Real.log (2 + n) := by
  have h := Real.log_two_gt_d9
  norm_num at h
  have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ 2 + n)
  linarith

/-- The bound `(16)` gives on a disc about `z`, in nw113's form. -/
theorem five_add_four_log_le {n : ℝ} (hn : 1 ≤ n) : 5 + 4 * Real.log (1 + 2 * n) ≤ 13 * Real.log (2 + n) := by
  have h1 := one_le_log_two_add hn
  have h2 : Real.log (1 + 2 * n) ≤ 2 * Real.log (2 + n) := by
    calc Real.log (1 + 2 * n) ≤ Real.log ((2 + n) ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log (2 + n) := by rw [Real.log_pow]; norm_num
  linarith

theorem sin_gapOf_pos {d : ℕ} (hd : d = 4 ∨ d = 5) : 0 < Real.sin (FinMargin.gapOf d) := by
  obtain ⟨-, -, hg0, hg2, -⟩ := margin_consts hd
  exact Real.sin_pos_of_pos_of_lt_pi hg0 (hg2.trans_lt (by linarith [Real.pi_pos]))

theorem cot_margin_pos {d : ℕ} (hd : d = 4 ∨ d = 5) : 0 < Real.cot (2 * π / 3 - 2 * π / d) := by
  obtain ⟨h0, -, -, -, -⟩ := margin_consts hd
  have h1 : 2 * π / 3 - 2 * π / d < π / 2 := by
    rcases hd with rfl | rfl <;> norm_num <;> linarith [Real.pi_pos]
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩)
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]))

/-- Packet 9's Hölder exponent is positive. -/
theorem holderExp_pos {lam Λ θ γ : ℝ} (hlam : 0 < lam) (hΛ : 0 < Λ)
    (hθ : θ = 1800 * (Λ / lam) / (1 + 1800 * (Λ / lam))) (hγ : γ = Real.log (1 / θ) / Real.log 16) : 0 < γ := by
  have hk : 0 < 1800 * (Λ / lam) := by positivity
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  rw [hγ]
  exact div_pos (Real.log_pos ((one_lt_div hθ0).2 hθ1)) (Real.log_pos (by norm_num))

/-- For `γ > 0`, `C log(2 + n)/n^γ` is at most `ε > 0` from some `n` on. -/
theorem exists_log_div_rpow_le (C : ℝ) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ r : ℕ, ∀ n : ℕ, r ≤ n → C * Real.log (2 + n) / (n : ℝ) ^ γ ≤ ε := by
  have ht := (isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero
  have hε' : 0 < ε / (2 * |C| + 1) := by positivity
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 _ hε')
  refine ⟨⌈a⌉₊ + 2, fun n hn => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hna : a ≤ n := (Nat.le_ceil a).trans (by exact_mod_cast (by omega : ⌈a⌉₊ ≤ n))
  have hlt := ha n hna
  have hpow : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos (by linarith) γ
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlog2 : Real.log (2 + n) ≤ 2 * Real.log n := by
    calc Real.log (2 + n) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
  have hlog2' : 0 ≤ Real.log (2 + n) := Real.log_nonneg (by linarith)
  rw [div_lt_iff₀ hpow] at hlt
  rw [div_le_iff₀ hpow]
  calc C * Real.log (2 + n) ≤ |C| * (2 * Real.log n) :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) hlog2').trans (mul_le_mul_of_nonneg_left hlog2 (abs_nonneg C))
    _ ≤ |C| * (2 * (ε / (2 * |C| + 1) * (n : ℝ) ^ γ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlt.le (by norm_num)) (abs_nonneg C)
    _ = 2 * |C| / (2 * |C| + 1) * (ε * (n : ℝ) ^ γ) := by ring
    _ ≤ ε * (n : ℝ) ^ γ := by
        apply mul_le_of_le_one_left (by positivity)
        rw [div_le_one (by positivity)]
        linarith

/-! ### nw113 (16) on the lattice -/

/-- (16)'s constant is not negative when a limit row has the bound. -/
theorem nonneg_of_le_log {d : ℕ} {Q : CornerRow.ConeLabel → ℝ} (h : FinLimit.IsLimitRow d Q) {K : ℝ}
    (hK : ∀ P : CornerRow.ConeLabel, 1 ≤ P.2.1 → Q P ≤ K * (10 + 8 * Real.log (1 + P.2.1 + P.2.2))) : 0 ≤ K := by
  have h1 : 0 ≤ K * (10 + 8 * Real.log (1 + ((1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ))) :=
    (h.nonneg (0, 1, 0)).trans (hK (0, 1, 0) le_rfl)
  have h2 : 0 ≤ Real.log (1 + ((1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) := Real.log_nonneg (by norm_num)
  have h3 : 0 < 10 + 8 * Real.log (1 + ((1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) := by linarith
  by_contra hneg
  push Not at hneg
  nlinarith [mul_pos (neg_pos.2 hneg) h3]

/-- nw113 (16) on the lattice: with (16)'s bound at the labels, the lift lies between `0` and
`K (10 + 8 log(1 + N(z)))` at every point, `0` included. -/
theorem latLift_mem_log {d : ℕ} {Q : CornerRow.ConeLabel → ℝ} (h : FinLimit.IsLimitRow d Q) {K : ℝ}
    (hK : ∀ P : CornerRow.ConeLabel, 1 ≤ P.2.1 → Q P ≤ K * (10 + 8 * Real.log (1 + P.2.1 + P.2.2))) (z : ℤ × ℤ) :
    0 ≤ latLift (rowPos Q) z ∧ latLift (rowPos Q) z ≤ K * (10 + 8 * Real.log (1 + latNorm z)) := by
  refine ⟨h.nonneg _, ?_⟩
  by_cases hz : z = 0
  · subst hz
    have hK0 := nonneg_of_le_log h hK
    have e : latLift (rowPos Q) 0 = 0 := by
      simp only [latLift, rowPos, latPos_zero]
      exact h.apex
    rw [e, latNorm_zero, Nat.cast_zero, add_zero, Real.log_one, mul_zero, add_zero]
    exact mul_nonneg hK0 (by norm_num)
  · have e1 : latLift (rowPos Q) z = Q (0, latPos z) := rfl
    have e2 : ((latNorm z : ℕ) : ℝ) = ((latPos z).1 : ℝ) + ((latPos z).2 : ℝ) := by
      simp only [latNorm, Nat.cast_add]
    rw [e1, e2, ← add_assoc]
    exact hK (0, latPos z) (one_le_latPos_fst hz)

/-! ### nw113 (19) -/

/-- nw113 (19) from `N(z) ≥ 2` on, with its constant: packet 9's (17) on `D(z, ⌊N(z)/2⌋)`, which misses `0`, for
the lift less the midpoint of (16)'s bounds there. -/
theorem abs_sub_le_rpow_of_two_le {d : ℕ} (hd : d = 4 ∨ d = 5) {Q : CornerRow.ConeLabel → ℝ}
    (h : FinLimit.IsLimitRow d Q) {K : ℝ}
    (hK : ∀ P : CornerRow.ConeLabel, 1 ≤ P.2.1 → Q P ≤ K * (10 + 8 * Real.log (1 + P.2.1 + P.2.2)))
    {lam Λ θ γ : ℝ} (hlam : lam = Real.sin (FinMargin.gapOf d)) (hΛ : Λ = 2 * Real.cot (2 * π / 3 - 2 * π / d))
    (hθ : θ = 1800 * (Λ / lam) / (1 + 1800 * (Λ / lam))) (hγ : γ = Real.log (1 / θ) / Real.log 16)
    {z : ℤ × ℤ} (hz : 2 ≤ latNorm z) (j : Fin 6) :
    |latLift (rowPos Q) (z + ustep j) - latLift (rowPos Q) z| ≤
      85 * Real.sqrt (Λ / lam) * 64 ^ γ * (K * (5 + 4 * Real.log (1 + 2 * latNorm z))) / (latNorm z : ℝ) ^ γ := by
  have hK0 := nonneg_of_le_log h hK
  have hlam0 : 0 < lam := hlam ▸ sin_gapOf_pos hd
  have hΛ0 : 0 < Λ := hΛ ▸ mul_pos two_pos (cot_margin_pos hd)
  have hγ0 : 0 < γ := holderExp_pos hlam0 hΛ0 hθ hγ
  have hw : ∀ y j, lam ≤ avgW (latLift (rowPos Q)) y j ∧ avgW (latLift (rowPos Q)) y j ≤ Λ := fun y j => by
    rw [hlam, hΛ]
    exact avgW_mem hd (isLatMargin_of_isLimitRow h) y j
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = K * (5 + 4 * Real.log (1 + 2 * (latNorm z : ℝ))) := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ latNorm z := by exact_mod_cast (by omega : 1 ≤ latNorm z)
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg hK0 (by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + 2 * latNorm z); linarith)
  have key := abs_sub_le_holder_rpow (u := fun y => latLift (rowPos Q) y - M) (x := z) (R := latNorm z / 2)
    (M := M) hlam0 hθ hγ (avgW_symm _) (fun y _ j => hw y j) ?hu ?hM (y := z + ustep j) ?hy
  case hu =>
    intro y hy
    rw [latLap_sub_const]
    refine latLap_eq_zero_of_isLimitRow hd h (ne_zero_of_latNorm_pos ?_)
    have := latNorm_center_le y z
    omega
  case hM =>
    intro y hy
    have hyN : latNorm y ≤ 2 * latNorm z := by
      have := latNorm_le_center y z
      omega
    obtain ⟨h0, h1⟩ := latLift_mem_log h hK y
    have hlog : Real.log (1 + (latNorm y : ℝ)) ≤ Real.log (1 + 2 * (latNorm z : ℝ)) :=
      Real.log_le_log (by positivity) (by have : (latNorm y : ℝ) ≤ 2 * latNorm z := (by exact_mod_cast hyN); linarith)
    have h2 : latLift (rowPos Q) y ≤ 2 * M := by
      rw [hM]
      nlinarith [mul_le_mul_of_nonneg_left hlog hK0]
    rw [abs_le]
    constructor <;> linarith
  case hy =>
    rw [add_sub_cancel_left, latNorm_ustep]
    omega
  simp only [sub_sub_sub_cancel_right, add_sub_cancel_left, latNorm_ustep, Nat.cast_one] at key
  have hR : (latNorm z : ℝ) ≤ 4 * ((latNorm z / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : latNorm z ≤ 4 * (latNorm z / 2))
  have hRpos : (0 : ℝ) < ((latNorm z / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < latNorm z / 2)
  have hNpos : (0 : ℝ) < latNorm z := by linarith
  have h1 : (1 / ((latNorm z / 2 : ℕ) : ℝ)) ^ γ ≤ (4 / (latNorm z : ℝ)) ^ γ := by
    apply Real.rpow_le_rpow (by positivity) _ hγ0.le
    rw [div_le_div_iff₀ hRpos hNpos]
    linarith
  have h2 : (16 : ℝ) ^ γ * (4 / (latNorm z : ℝ)) ^ γ = 64 ^ γ / (latNorm z : ℝ) ^ γ := by
    rw [Real.div_rpow (by norm_num) hNpos.le, ← mul_div_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [← hM]
  calc |latLift (rowPos Q) (z + ustep j) - latLift (rowPos Q) z|
      ≤ 85 * Real.sqrt (Λ / lam) * 16 ^ γ * (1 / ((latNorm z / 2 : ℕ) : ℝ)) ^ γ * M := key
    _ ≤ 85 * Real.sqrt (Λ / lam) * 16 ^ γ * (4 / (latNorm z : ℝ)) ^ γ * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hM0
    _ = 85 * Real.sqrt (Λ / lam) * ((16 : ℝ) ^ γ * (4 / (latNorm z : ℝ)) ^ γ) * M := by ring
    _ = 85 * Real.sqrt (Λ / lam) * 64 ^ γ * M / (latNorm z : ℝ) ^ γ := by rw [h2]; ring

/-- **nw113 (19)** at every point other than `0`, the points with `N(z) = 1` in the constant. -/
theorem abs_sub_le_rpow {d : ℕ} (hd : d = 4 ∨ d = 5) {Q : CornerRow.ConeLabel → ℝ} (h : FinLimit.IsLimitRow d Q)
    {K : ℝ} (hK : ∀ P : CornerRow.ConeLabel, 1 ≤ P.2.1 → Q P ≤ K * (10 + 8 * Real.log (1 + P.2.1 + P.2.2)))
    {lam Λ θ γ : ℝ} (hlam : lam = Real.sin (FinMargin.gapOf d)) (hΛ : Λ = 2 * Real.cot (2 * π / 3 - 2 * π / d))
    (hθ : θ = 1800 * (Λ / lam) / (1 + 1800 * (Λ / lam))) (hγ : γ = Real.log (1 / θ) / Real.log 16)
    {z : ℤ × ℤ} (hz : z ≠ 0) (j : Fin 6) :
    |latLift (rowPos Q) (z + ustep j) - latLift (rowPos Q) z| ≤
      (1105 * Real.sqrt (Λ / lam) * 64 ^ γ + 18) * K * Real.log (2 + latNorm z) / (latNorm z : ℝ) ^ γ := by
  have hK0 := nonneg_of_le_log h hK
  have hN1 := one_le_latNorm hz
  have hN1r : (1 : ℝ) ≤ latNorm z := by exact_mod_cast hN1
  have hpow : 0 < (latNorm z : ℝ) ^ γ := Real.rpow_pos_of_pos (by linarith) γ
  have hL := one_le_log_two_add hN1r
  have hA : 0 ≤ 85 * Real.sqrt (Λ / lam) * 64 ^ γ := by positivity
  rcases Nat.lt_or_ge (latNorm z) 2 with h2 | h2
  · have hN : latNorm z = 1 := by omega
    have hze : latNorm (z + ustep j) ≤ 2 := by
      have := latNorm_add_ustep_le z j
      omega
    obtain ⟨a0, a1⟩ := latLift_mem_log h hK (z + ustep j)
    obtain ⟨b0, b1⟩ := latLift_mem_log h hK z
    have e3 : Real.log (2 + (latNorm z : ℝ)) = Real.log 3 := by rw [hN]; norm_num
    have hl1 : Real.log (1 + (latNorm (z + ustep j) : ℝ)) ≤ Real.log 3 :=
      Real.log_le_log (by positivity)
        (by have : (latNorm (z + ustep j) : ℝ) ≤ 2 := (by exact_mod_cast hze); linarith)
    have hl2 : Real.log (1 + (latNorm z : ℝ)) ≤ Real.log 3 :=
      Real.log_le_log (by positivity) (by rw [hN]; norm_num)
    have hm1 := mul_le_mul_of_nonneg_left hl1 hK0
    have hm2 := mul_le_mul_of_nonneg_left hl2 hK0
    rw [e3] at hL ⊢
    rw [hN, Nat.cast_one, Real.one_rpow, div_one]
    have hD : |latLift (rowPos Q) (z + ustep j) - latLift (rowPos Q) z| ≤ 18 * K * Real.log 3 := by
      rw [abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hL hK0]
    nlinarith [mul_nonneg (mul_nonneg hA hK0) (by linarith : (0 : ℝ) ≤ Real.log 3)]
  · have key := abs_sub_le_rpow_of_two_le hd h hK hlam hΛ hθ hγ h2 j
    have hB := mul_le_mul_of_nonneg_left (five_add_four_log_le hN1r) hK0
    have hC := mul_le_mul_of_nonneg_left hB hA
    refine key.trans (div_le_div_of_nonneg_right ?_ hpow.le)
    nlinarith [mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ Real.log (2 + latNorm z))]

/-! ### Near-equilateral faces far out, and `A_e`'s bounds there -/

/-- From some `r ≥ 1` on, the same for every limit row with (16)'s bound for the given `K`, the faces of the lift at
a point are near-equilateral: (19) brings single-edge differences under `0.09`. -/
theorem exists_nearEq {d : ℕ} (hd : d = 4 ∨ d = 5) (K : ℝ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ Q : CornerRow.ConeLabel → ℝ, FinLimit.IsLimitRow d Q →
      (∀ P : CornerRow.ConeLabel, 1 ≤ P.2.1 → Q P ≤ K * (10 + 8 * Real.log (1 + P.2.1 + P.2.2))) →
      ∀ y : ℤ × ℤ, r ≤ latNorm y → IsNearEq (latLift (rowPos Q)) y := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = Real.sin (FinMargin.gapOf d) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 2 * Real.cot (2 * π / 3 - 2 * π / d) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1800 * (Λ / lam) / (1 + 1800 * (Λ / lam)) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = Real.log (1 / θ) / Real.log 16 := ⟨_, rfl⟩
  have hγ0 : 0 < γ :=
    holderExp_pos (hlam ▸ sin_gapOf_pos hd) (hΛ ▸ mul_pos two_pos (cot_margin_pos hd)) hθ hγ
  obtain ⟨r₀, hr₀⟩ := exists_log_div_rpow_le ((1105 * Real.sqrt (Λ / lam) * 64 ^ γ + 18) * K) hγ0
    (by norm_num : (0 : ℝ) < 9 / 100)
  refine ⟨r₀ + 2, by omega, fun Q h hK y hy k => ?_⟩
  have h19 : ∀ z : ℤ × ℤ, r₀ ≤ latNorm z → 0 < latNorm z → ∀ j,
      |latLift (rowPos Q) (z + ustep j) - latLift (rowPos Q) z| ≤ 9 / 100 := fun z hz hz0 j =>
    (abs_sub_le_rpow hd h hK hlam hΛ hθ hγ (ne_zero_of_latNorm_pos hz0) j).trans (hr₀ _ hz)
  refine ⟨h19 y (by omega) (by omega) k, ?_⟩
  have hyk := latNorm_le_add_ustep y k
  rw [ustep_succ, ← add_assoc, abs_sub_comm]
  exact h19 (y + ustep k) (by omega) (by omega) (k + 2)

/-- **`A_e`'s bounds far out**: where the faces are near-equilateral from `r ≥ 1` on, at a point with
`N(y) ≥ r + 1` and for `e = e_i`, the translated weights lie in `[2 cot(5π/12), 2]` and the translated difference
is harmonic for them. -/
theorem transW_mem_of_le {d : ℕ} {Q : CornerRow.ConeLabel → ℝ} (h : FinLimit.IsLimitRow d Q) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : ∀ y, r ≤ latNorm y → IsNearEq (latLift (rowPos Q)) y) {y : ℤ × ℤ} (hy : r + 1 ≤ latNorm y) (i : Fin 6) :
    (∀ j, 2 * Real.cot (5 * π / 12) ≤ transW (latLift (rowPos Q)) (ustep i) y j ∧
      transW (latLift (rowPos Q)) (ustep i) y j ≤ 2) ∧
      latLap (transW (latLift (rowPos Q)) (ustep i)) (transDiff (latLift (rowPos Q)) (ustep i)) y = 0 := by
  have hyi := latNorm_le_add_ustep y i
  have h0 := hr y (by omega)
  have h1 := hr (y + ustep i) (by omega)
  exact ⟨fun j => transW_mem h0 h1 j, latLap_transW_eq_zero_of_isLimitRow h (ne_zero_of_latNorm_pos (by omega))
    (ne_zero_of_latNorm_pos (by omega)) h0 h1⟩

/-! ### nw113 (20) -/

/-- **nw113 (20)** from `N(z) ≥ 4` on, with its constant: (C) from `⌊N(z)/4⌋` to `⌊N(z)/2⌋`, about the midpoint of
(16)'s bounds there, the disc missing `0`. -/
theorem discEnergy_le_log_sq {d : ℕ} (hd : d = 4 ∨ d = 5) {Q : CornerRow.ConeLabel → ℝ} (h : FinLimit.IsLimitRow d Q)
    {K : ℝ} (hK : ∀ P : CornerRow.ConeLabel, 1 ≤ P.2.1 → Q P ≤ K * (10 + 8 * Real.log (1 + P.2.1 + P.2.2)))
    {Λ : ℝ} (hΛ : Λ = 2 * Real.cot (2 * π / 3 - 2 * π / d)) {z : ℤ × ℤ} (hz : 4 ≤ latNorm z) :
    discEnergy (avgW (latLift (rowPos Q))) (latLift (rowPos Q)) z (latNorm z / 4) ≤
      202800 * Λ * K ^ 2 * Real.log (2 + latNorm z) ^ 2 := by
  have hK0 := nonneg_of_le_log h hK
  have hΛ0 : 0 < Λ := hΛ ▸ mul_pos two_pos (cot_margin_pos hd)
  have hw : ∀ y j, 0 ≤ avgW (latLift (rowPos Q)) y j ∧ avgW (latLift (rowPos Q)) y j ≤ Λ := fun y j => by
    have := avgW_mem hd (isLatMargin_of_isLimitRow h) y j
    rw [hΛ]
    exact ⟨(sin_gapOf_pos hd).le.trans this.1, this.2⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = K * (5 + 4 * Real.log (1 + 2 * (latNorm z : ℝ))) := ⟨_, rfl⟩
  have hN1r : (1 : ℝ) ≤ latNorm z := by exact_mod_cast (by omega : 1 ≤ latNorm z)
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg hK0 (by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + 2 * latNorm z); linarith)
  have hρ : latNorm z / 4 < latNorm z / 2 := by omega
  have key := discEnergy_le (x := z) hρ (avgW_symm _) (fun y _ j => hw y j)
    (fun y hy => latLap_eq_zero_of_isLimitRow hd h (ne_zero_of_latNorm_pos
      (by have := latNorm_center_le y z; omega))) M
  have hsum : ∑ y ∈ latLayer z (latNorm z / 4) (latNorm z / 2), (latLift (rowPos Q) y - M) ^ 2 ≤
      2 * (latNorm z : ℝ) ^ 2 * M ^ 2 := by
    calc ∑ y ∈ latLayer z (latNorm z / 4) (latNorm z / 2), (latLift (rowPos Q) y - M) ^ 2
        ≤ ∑ _y ∈ latLayer z (latNorm z / 4) (latNorm z / 2), M ^ 2 := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hyz := (mem_latLayer.1 hy).2
          have hyN : latNorm y ≤ 2 * latNorm z := by
            have := latNorm_le_center y z
            omega
          obtain ⟨h0, h1⟩ := latLift_mem_log h hK y
          have hlog : Real.log (1 + (latNorm y : ℝ)) ≤ Real.log (1 + 2 * (latNorm z : ℝ)) :=
            Real.log_le_log (by positivity)
              (by have : (latNorm y : ℝ) ≤ 2 * latNorm z := (by exact_mod_cast hyN); linarith)
          have h2 : latLift (rowPos Q) y ≤ 2 * M := by
            rw [hM]
            nlinarith [mul_le_mul_of_nonneg_left hlog hK0]
          nlinarith
      _ = ((latLayer z (latNorm z / 4) (latNorm z / 2)).card : ℝ) * M ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (latNorm z : ℝ) ^ 2 * M ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg M)
          have hc : (latLayer z (latNorm z / 4) (latNorm z / 2)).card ≤ (2 * (latNorm z / 2) + 1) ^ 2 :=
            (Finset.card_filter_le _ _).trans (card_latBall_le z (latNorm z / 2))
          have hc' : ((latLayer z (latNorm z / 4) (latNorm z / 2)).card : ℝ) ≤
              ((2 * (latNorm z / 2) + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hc
          have h2N : ((2 * (latNorm z / 2) + 1 : ℕ) : ℝ) ≤ latNorm z + 1 := by
            exact_mod_cast (by omega : 2 * (latNorm z / 2) + 1 ≤ latNorm z + 1)
          have h0 : (0 : ℝ) ≤ ((2 * (latNorm z / 2) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hN4 : (4 : ℝ) ≤ latNorm z := by exact_mod_cast hz
          have hsq := mul_le_mul h2N h2N h0 (by linarith)
          nlinarith [mul_nonneg (sub_nonneg.2 hN4) (by linarith : (0 : ℝ) ≤ latNorm z + 2)]
  have hgap : (latNorm z : ℝ) ≤ 5 * (((latNorm z / 2 : ℕ) : ℝ) - ((latNorm z / 4 : ℕ) : ℝ)) := by
    have h5 : (latNorm z : ℝ) + 5 * ((latNorm z / 4 : ℕ) : ℝ) ≤ 5 * ((latNorm z / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : latNorm z + 5 * (latNorm z / 4) ≤ 5 * (latNorm z / 2))
    linarith
  have hgap0 := radii_sub_pos hρ
  have hfac : 24 * Λ / (((latNorm z / 2 : ℕ) : ℝ) - ((latNorm z / 4 : ℕ) : ℝ)) ^ 2 ≤
      600 * Λ / (latNorm z : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (latNorm z : ℝ) ^ 2 ≤ 25 * (((latNorm z / 2 : ℕ) : ℝ) - ((latNorm z / 4 : ℕ) : ℝ)) ^ 2 := by
      nlinarith
    nlinarith
  have hMb : M ≤ 13 * K * Real.log (2 + latNorm z) := by
    rw [hM]
    nlinarith [mul_le_mul_of_nonneg_left (five_add_four_log_le hN1r) hK0]
  calc discEnergy (avgW (latLift (rowPos Q))) (latLift (rowPos Q)) z (latNorm z / 4)
      ≤ 24 * Λ / (((latNorm z / 2 : ℕ) : ℝ) - ((latNorm z / 4 : ℕ) : ℝ)) ^ 2 *
          ∑ y ∈ latLayer z (latNorm z / 4) (latNorm z / 2), (latLift (rowPos Q) y - M) ^ 2 := key
    _ ≤ 600 * Λ / (latNorm z : ℝ) ^ 2 * (2 * (latNorm z : ℝ) ^ 2 * M ^ 2) :=
        mul_le_mul hfac hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = 1200 * Λ * M ^ 2 := by field_simp; ring
    _ ≤ 1200 * Λ * (13 * K * Real.log (2 + latNorm z)) ^ 2 := by gcongr
    _ = 202800 * Λ * K ^ 2 * Real.log (2 + latNorm z) ^ 2 := by ring

/-! ### nw113 (21) -/

/-- The squared differences along one direction over `D(x, r)`, times the weights' lower bound, are at most the
energy over `D(x, ρ)`, `ρ ≥ r + 1`. -/
theorem mul_sum_sq_le_discEnergy {w : ℤ × ℤ → Fin 6 → ℝ} (u : ℤ × ℤ → ℝ) {x : ℤ × ℤ} {r ρ : ℕ} (hrρ : r + 1 ≤ ρ)
    {lam : ℝ} (hlam : 0 < lam) (hw : ∀ y, latNorm (y - x) ≤ ρ → ∀ j, lam ≤ w y j) (j : Fin 6) :
    lam * ∑ y ∈ latBall x r, (u (y + ustep j) - u y) ^ 2 ≤ discEnergy w u x ρ := by
  rw [Finset.mul_sum, discEnergy]
  have hnn : ∀ y ∈ latBall x ρ, 0 ≤ ∑ j : Fin 6,
      if latNorm (y + ustep j - x) ≤ ρ then w y j * (u y - u (y + ustep j)) ^ 2 else 0 := by
    intro y hy
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · exact mul_nonneg (hlam.le.trans (hw y (mem_latBall.1 hy) j)) (sq_nonneg _)
    · exact le_rfl
  have hsub : latBall x r ⊆ latBall x ρ := fun y hy => mem_latBall.2 ((mem_latBall.1 hy).trans (by omega))
  refine (Finset.sum_le_sum fun y hy => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y hy _ => hnn y hy)
  have hyr := mem_latBall.1 hy
  have hyρ : latNorm (y - x) ≤ ρ := by omega
  have hj : latNorm (y + ustep j - x) ≤ ρ := by
    have := (latNorm_sub_add_ustep x y j).1
    omega
  refine le_trans ?_ (Finset.single_le_sum (f := fun j' : Fin 6 =>
    if latNorm (y + ustep j' - x) ≤ ρ then w y j' * (u y - u (y + ustep j')) ^ 2 else 0)
    (fun j' _ => ?_) (Finset.mem_univ j))
  · simp only [if_pos hj]
    have e : (u (y + ustep j) - u y) ^ 2 = (u y - u (y + ustep j)) ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (hw y hyρ j) (sq_nonneg _)
  · simp only
    split_ifs
    · exact mul_nonneg (hlam.le.trans (hw y hyρ j')) (sq_nonneg _)
    · exact le_rfl

/-- nw113 (21) far out, with its constant: packet 9's (18) for `d_e` and `A_e`, `e = e_j`, on `D(z, ⌊N(z)/16⌋)`,
where the faces are near-equilateral, and (20) for the sum of `d_e²`. -/
theorem abs_sub_le_log_div_of_le {d : ℕ} (hd : d = 4 ∨ d = 5) {Q : CornerRow.ConeLabel → ℝ}
    (h : FinLimit.IsLimitRow d Q) {K : ℝ}
    (hK : ∀ P : CornerRow.ConeLabel, 1 ≤ P.2.1 → Q P ≤ K * (10 + 8 * Real.log (1 + P.2.1 + P.2.2)))
    {lam Λ : ℝ} (hlam : lam = Real.sin (FinMargin.gapOf d)) (hΛ : Λ = 2 * Real.cot (2 * π / 3 - 2 * π / d))
    {r : ℕ} (hr1 : 1 ≤ r) (hr : ∀ y, r ≤ latNorm y → IsNearEq (latLift (rowPos Q)) y) {z : ℤ × ℤ}
    (hz : 32 ≤ latNorm z) (hzr : 2 * r + 2 ≤ latNorm z) (j : Fin 6) :
    |latLift (rowPos Q) (z + ustep j) - latLift (rowPos Q) z| ≤
      32 * Real.sqrt ((4 / 3 + 20736 * (2 / (2 * Real.cot (5 * π / 12)))) * (202800 * (Λ / lam))) * K *
        Real.log (2 + latNorm z) / latNorm z := by
  have hK0 := nonneg_of_le_log h hK
  have hlam0 : 0 < lam := hlam ▸ sin_gapOf_pos hd
  have hΛ0 : 0 < Λ := hΛ ▸ mul_pos two_pos (cot_margin_pos hd)
  have hwl : ∀ y j, lam ≤ avgW (latLift (rowPos Q)) y j := fun y j => by
    rw [hlam]
    exact (avgW_mem hd (isLatMargin_of_isLimitRow h) y j).1
  have hfar : ∀ y, latNorm (y - z) ≤ 2 * (latNorm z / 16) → r + 1 ≤ latNorm y := fun y hy => by
    have := latNorm_center_le y z
    omega
  have key := abs_le_meanValue (w := transW (latLift (rowPos Q)) (ustep j))
    (u := transDiff (latLift (rowPos Q)) (ustep j)) (x := z) (R := latNorm z / 16) (by omega)
    (mul_pos two_pos cot_five_pi_div_twelve_pos) (transW_symm _ _)
    (fun y hy j' => (transW_mem_of_le h hr1 hr (hfar y hy) j).1 j')
    (fun y hy => (transW_mem_of_le h hr1 hr (hfar y hy.le) j).2) (y := z)
    (by rw [sub_self, latNorm_zero]; exact Nat.zero_le _)
  have hsum : lam * ∑ y ∈ latBall z (2 * (latNorm z / 16)), transDiff (latLift (rowPos Q)) (ustep j) y ^ 2 ≤
      202800 * Λ * K ^ 2 * Real.log (2 + latNorm z) ^ 2 :=
    (mul_sum_sq_le_discEnergy (latLift (rowPos Q)) (by omega : 2 * (latNorm z / 16) + 1 ≤ latNorm z / 4) hlam0
      (fun y _ j' => hwl y j') j).trans (discEnergy_le_log_sq hd h hK hΛ (by omega))
  have hR : (latNorm z : ℝ) ≤ 32 * ((latNorm z / 16 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : latNorm z ≤ 32 * (latNorm z / 16))
  have hRpos : (0 : ℝ) < ((latNorm z / 16 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < latNorm z / 16)
  have hNpos : (0 : ℝ) < latNorm z := by exact_mod_cast (by omega : 0 < latNorm z)
  have hA : 0 ≤ 4 / 3 + 20736 * (2 / (2 * Real.cot (5 * π / 12))) := by
    have := cot_five_pi_div_twelve_pos
    positivity
  have hS0 : 0 ≤ ∑ y ∈ latBall z (2 * (latNorm z / 16)), transDiff (latLift (rowPos Q)) (ustep j) y ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL : 0 ≤ Real.log (2 + latNorm z) := Real.log_nonneg (by linarith)
  have hS : ∑ y ∈ latBall z (2 * (latNorm z / 16)), transDiff (latLift (rowPos Q)) (ustep j) y ^ 2 ≤
      202800 * Λ * K ^ 2 * Real.log (2 + latNorm z) ^ 2 / lam := by
    rw [le_div_iff₀ hlam0]
    linarith
  have hR2 : (4 / 3 + 20736 * (2 / (2 * Real.cot (5 * π / 12)))) / ((latNorm z / 16 : ℕ) : ℝ) ^ 2 ≤
      1024 * (4 / 3 + 20736 * (2 / (2 * Real.cot (5 * π / 12)))) / (latNorm z : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (latNorm z : ℝ) ^ 2 ≤ 1024 * ((latNorm z / 16 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hX : (4 / 3 + 20736 * (2 / (2 * Real.cot (5 * π / 12)))) / ((latNorm z / 16 : ℕ) : ℝ) ^ 2 *
      ∑ y ∈ latBall z (2 * (latNorm z / 16)), transDiff (latLift (rowPos Q)) (ustep j) y ^ 2 ≤
      (32 * Real.sqrt ((4 / 3 + 20736 * (2 / (2 * Real.cot (5 * π / 12)))) * (202800 * (Λ / lam))) * K *
        Real.log (2 + latNorm z) / latNorm z) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc (4 / 3 + 20736 * (2 / (2 * Real.cot (5 * π / 12)))) / ((latNorm z / 16 : ℕ) : ℝ) ^ 2 *
          ∑ y ∈ latBall z (2 * (latNorm z / 16)), transDiff (latLift (rowPos Q)) (ustep j) y ^ 2
        ≤ 1024 * (4 / 3 + 20736 * (2 / (2 * Real.cot (5 * π / 12)))) / (latNorm z : ℝ) ^ 2 *
          (202800 * Λ * K ^ 2 * Real.log (2 + latNorm z) ^ 2 / lam) :=
          mul_le_mul hR2 hS hS0 (by positivity)
      _ = 32 ^ 2 * ((4 / 3 + 20736 * (2 / (2 * Real.cot (5 * π / 12)))) * (202800 * (Λ / lam))) * K ^ 2 *
          Real.log (2 + latNorm z) ^ 2 / (latNorm z : ℝ) ^ 2 := by
          field_simp
          ring
  have hnn : 0 ≤ 32 * Real.sqrt ((4 / 3 + 20736 * (2 / (2 * Real.cot (5 * π / 12)))) * (202800 * (Λ / lam))) * K *
      Real.log (2 + latNorm z) / latNorm z :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hK0) hL) hNpos.le
  calc |latLift (rowPos Q) (z + ustep j) - latLift (rowPos Q) z|
      = |transDiff (latLift (rowPos Q)) (ustep j) z| := rfl
    _ ≤ _ := key
    _ ≤ _ := Real.sqrt_le_sqrt hX
    _ = _ := Real.sqrt_sq hnn

/-- **nw113 (21)** at every point: for each `K` a constant `C`, the same for every limit row with (16)'s bound for
`K`, the points nearer `0` than (21)'s far-out form reaches in `C`. -/
theorem exists_abs_sub_le_log_div {d : ℕ} (hd : d = 4 ∨ d = 5) (K : ℝ) :
    ∃ C : ℝ, ∀ Q : CornerRow.ConeLabel → ℝ, FinLimit.IsLimitRow d Q →
      (∀ P : CornerRow.ConeLabel, 1 ≤ P.2.1 → Q P ≤ K * (10 + 8 * Real.log (1 + P.2.1 + P.2.2))) →
      ∀ (z : ℤ × ℤ) (j : Fin 6), |latLift (rowPos Q) (z + ustep j) - latLift (rowPos Q) z| ≤
        C * Real.log (2 + latNorm z) / (1 + latNorm z) := by
  obtain ⟨r, hr1, hr⟩ := exists_nearEq hd K
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = Real.sin (FinMargin.gapOf d) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 2 * Real.cot (2 * π / 3 - 2 * π / d) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 32 * Real.sqrt ((4 / 3 + 20736 * (2 / (2 * Real.cot (5 * π / 12)))) *
      (202800 * (Λ / lam))) * K := ⟨_, rfl⟩
  refine ⟨2 * B + 23 * K * (1 + (max 32 (2 * r + 2) : ℕ)), fun Q h hK z j => ?_⟩
  have hK0 := nonneg_of_le_log h hK
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hK0
  have hL : 0 ≤ Real.log (2 + latNorm z) := Real.log_nonneg (by have := (latNorm z).cast_nonneg (α := ℝ); linarith)
  have hN0 : (0 : ℝ) ≤ latNorm z := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < 1 + latNorm z := by linarith
  have hr2 : (0 : ℝ) ≤ 23 * K * (1 + ((max 32 (2 * r + 2) : ℕ) : ℝ)) := by positivity
  rw [le_div_iff₀ hpos]
  rcases le_or_gt (max 32 (2 * r + 2)) (latNorm z) with hz | hz
  · have key := abs_sub_le_log_div_of_le hd h hK hlam hΛ hr1 (hr Q h hK) (le_of_max_le_left hz)
      (le_of_max_le_right hz) j
    rw [← hB] at key
    have hNpos : (0 : ℝ) < latNorm z := by
      have : (32 : ℝ) ≤ latNorm z := by exact_mod_cast le_of_max_le_left hz
      linarith
    rw [le_div_iff₀ hNpos] at key
    have h1 : (1 : ℝ) + latNorm z ≤ 2 * latNorm z := by
      have : (1 : ℝ) ≤ latNorm z := by linarith [show (32 : ℝ) ≤ latNorm z by exact_mod_cast le_of_max_le_left hz]
      linarith
    nlinarith [mul_nonneg hB0 hL, mul_nonneg hr2 hL, abs_nonneg (latLift (rowPos Q) (z + ustep j) -
      latLift (rowPos Q) z)]
  · have hze := latNorm_add_ustep_le z j
    obtain ⟨a0, a1⟩ := latLift_mem_log h hK (z + ustep j)
    obtain ⟨b0, b1⟩ := latLift_mem_log h hK z
    have hl1 : Real.log (1 + (latNorm (z + ustep j) : ℝ)) ≤ Real.log (2 + latNorm z) :=
      Real.log_le_log (by positivity)
        (by have : (latNorm (z + ustep j) : ℝ) ≤ latNorm z + 1 := (by exact_mod_cast hze); linarith)
    have hl2 : Real.log (1 + (latNorm z : ℝ)) ≤ Real.log (2 + latNorm z) :=
      Real.log_le_log (by positivity) (by linarith)
    have hm1 := mul_le_mul_of_nonneg_left hl1 hK0
    have hm2 := mul_le_mul_of_nonneg_left hl2 hK0
    have hL23 := two_thirds_le_log_two_add hN0
    have hD : |latLift (rowPos Q) (z + ustep j) - latLift (rowPos Q) z| ≤ 23 * K * Real.log (2 + latNorm z) := by
      rw [abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hL23 hK0]
    have hzr : (1 : ℝ) + latNorm z ≤ 1 + ((max 32 (2 * r + 2) : ℕ) : ℝ) := by
      have : (latNorm z : ℝ) ≤ ((max 32 (2 * r + 2) : ℕ) : ℝ) := by exact_mod_cast hz.le
      linarith
    nlinarith [mul_nonneg hB0 hL, mul_le_mul_of_nonneg_left hzr (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 23)
      hK0) hL), abs_nonneg (latLift (rowPos Q) (z + ustep j) - latLift (rowPos Q) z)]

end

end FixedSep.LatTail
