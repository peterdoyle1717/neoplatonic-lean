import FixedSep.LatExpand

/-!
# E1b part 4, packet 18: the correction

Step 7's (30)–(33), as `notes/e1-trial/E1B4-PLAN.md` §1 states them and §2 proves them, for a kernel `g` as in
packet 16 and a current `J` on directed edges with (28)'s antisymmetry `J(y + e_j, j + 3) = −J(y, j)` and (29)'s
bound `|J(y, j)| ≤ K log²(2 + N(y))/(1 + N(y))²`. The correction is
`v(x) = ½ Σ_{y, j} J(y, j) [H(x − y) − H(x − y − e_j)]`, `H = −g/π`.

The route. `H(z) − H(z − e_j) = D_{j+3} g(z)/π`, so by (27) a term of `v` is at most
`K C₁ log²(2 + N(y))/(π (1 + N(y))² (1 + N(x − y)))`, and its difference along `e_f` is at most the same with
`C₂` and `(1 + N(x − y))²`. The convolution bound `exists_tsum_le` sums these over `y`, splitting at
`N(y) ≤ 2N(x)`, `2N(x − y) < N(x)` and `N(y) > 2N(x)`, with shells of `6t` points: (30), (32) and (33). `L₀` applies
termwise, `L₀H(· − y) = δ_y`, and antisymmetry turns `½ Σ_j (J(x, j) − J(x − e_j, j))` into `div J(x)`: (31).
-/

set_option autoImplicit false

namespace FixedSep.LatCorrect

noncomputable section

open FixedSep Seam LatDev LatChart LatLift AvgOp LatGreen LatDisc LatDefect LatExpand Fin.NatCast
open scoped Real

/-! ## Sums by shells -/

/-- `log(2 + t) ≥ 1/2` for `t ≥ 0`. -/
theorem half_le_log_two_add {t : ℝ} (ht : 0 ≤ t) : 1 / 2 ≤ Real.log (2 + t) := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  have h2 : Real.log 2 ≤ Real.log (2 + t) := Real.log_le_log (by norm_num) (by linarith)
  norm_num at h
  linarith

/-- `log u ≤ 2 log(2 + t)` for `0 < u ≤ 2(2 + t)`. -/
theorem log_le_two_mul_log {u t : ℝ} (ht : 0 ≤ t) (hu : 0 < u) (h : u ≤ 2 * (2 + t)) :
    Real.log u ≤ 2 * Real.log (2 + t) := by
  have h1 : Real.log u ≤ Real.log (2 * (2 + t)) := Real.log_le_log hu h
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  have h2 : Real.log 2 ≤ Real.log (2 + t) := Real.log_le_log (by norm_num) (by linarith)
  linarith

/-- `Σ_{t=1}^n 1/(1 + t) ≤ log(1 + n)`. -/
theorem sum_Icc_inv_le_log (n : ℕ) : ∑ t ∈ Finset.Icc 1 n, 1 / (1 + (t : ℝ)) ≤ Real.log (1 + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have h1 : (0 : ℝ) < 1 + n := by positivity
    have h2 : (0 : ℝ) < 1 + (n + 1) := by positivity
    have h := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
    rw [Real.log_div h2.ne' h1.ne', inv_div] at h
    have e : 1 - (1 + (n : ℝ)) / (1 + (n + 1)) = 1 / (1 + ((n : ℝ) + 1)) := by
      field_simp
      ring
    linarith

/-- One step of the tail: with `G(u) = (log² u + 2 log u + 3)/u`, `log² a/(a(a + 1)) ≤ G(a) − G(a + 1)` for
`a ≥ 1`. -/
theorem log_sq_div_le_sub {a : ℝ} (ha : 1 ≤ a) :
    Real.log a ^ 2 / (a * (a + 1)) ≤ (Real.log a ^ 2 + 2 * Real.log a + 3) / a -
      (Real.log (a + 1) ^ 2 + 2 * Real.log (a + 1) + 3) / (a + 1) := by
  have ha0 : 0 < a := by linarith
  have hA : 0 ≤ Real.log a := Real.log_nonneg ha
  have hd : Real.log (a + 1) - Real.log a ≤ 1 / a := by
    rw [← Real.log_div (by positivity) ha0.ne']
    have h := Real.log_le_sub_one_of_pos (show 0 < (a + 1) / a by positivity)
    have e : (a + 1) / a - 1 = 1 / a := by field_simp; ring
    linarith
  have hd0 : 0 ≤ Real.log (a + 1) - Real.log a := sub_nonneg.2 (Real.log_le_log ha0 (by linarith))
  have hd1 : a * (Real.log (a + 1) - Real.log a) ≤ 1 := by
    calc a * (Real.log (a + 1) - Real.log a) ≤ a * (1 / a) := mul_le_mul_of_nonneg_left hd ha0.le
      _ = 1 := by field_simp
  have hd2 : Real.log (a + 1) - Real.log a ≤ 1 := hd.trans (by rw [div_le_one ha0]; exact ha)
  have key : 0 ≤ 2 * Real.log a + 3 -
      a * (Real.log (a + 1) - Real.log a) * (Real.log (a + 1) + Real.log a + 2) := by
    have h1 : 0 ≤ Real.log (a + 1) + Real.log a + 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hd1 h1]
  have e : (Real.log a ^ 2 + 2 * Real.log a + 3) / a - (Real.log (a + 1) ^ 2 + 2 * Real.log (a + 1) + 3) / (a + 1) -
      Real.log a ^ 2 / (a * (a + 1)) = (2 * Real.log a + 3 -
        a * (Real.log (a + 1) - Real.log a) * (Real.log (a + 1) + Real.log a + 2)) / (a * (a + 1)) := by
    field_simp
    ring
  have h0 := div_nonneg key (by positivity : (0 : ℝ) ≤ a * (a + 1))
  linarith

/-- The tail `Σ_{s < t ≤ n} log²(2 + t)/(1 + t)² ≤ 144 log²(2 + s)/(1 + s)`, by telescoping `G`. -/
theorem sum_Ioc_log_sq_le (s n : ℕ) :
    ∑ t ∈ Finset.Ioc s n, Real.log (2 + t) ^ 2 / (1 + (t : ℝ)) ^ 2 ≤ 144 * Real.log (2 + s) ^ 2 / (1 + s) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun u => (Real.log u ^ 2 + 2 * Real.log u + 3) / u := ⟨_, rfl⟩
  have hstep : ∀ t : ℕ, Real.log (2 + t) ^ 2 / (1 + (t : ℝ)) ^ 2 ≤ 6 * (G (2 + t) - G (2 + t + 1)) := by
    intro t
    have ht : (0 : ℝ) ≤ t := t.cast_nonneg
    have h := log_sq_div_le_sub (a := 2 + t) (by linarith)
    have e : 6 * (Real.log (2 + t) ^ 2 / ((2 + t) * (2 + t + 1))) =
        Real.log (2 + t) ^ 2 / ((2 + t) * (2 + t + 1) / 6) := by field_simp
    have h2 : Real.log (2 + t) ^ 2 / (1 + (t : ℝ)) ^ 2 ≤
        6 * (Real.log (2 + t) ^ 2 / ((2 + t) * (2 + t + 1))) := by
      rw [e]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    rw [hG]
    linarith
  have hG0 : ∀ u : ℝ, 1 ≤ u → 0 ≤ G u := fun u hu => by
    rw [hG]
    have := Real.log_nonneg hu
    positivity
  have htel : ∀ n, s ≤ n → ∑ t ∈ Finset.Ioc s n, Real.log (2 + t) ^ 2 / (1 + (t : ℝ)) ^ 2 ≤
      6 * (G (2 + s + 1) - G (2 + n + 1)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hsn ih =>
      rw [Finset.sum_Ioc_succ_top hsn]
      have h := hstep (n + 1)
      push_cast at h ⊢
      have e : (2 : ℝ) + (n + 1) = 2 + n + 1 := by ring
      rw [e] at h
      rw [e]
      linarith
  have hs : (0 : ℝ) ≤ s := s.cast_nonneg
  have hL := half_le_log_two_add hs
  have hM0 : 0 ≤ Real.log (2 + s + 1) := Real.log_nonneg (by linarith)
  have hM := log_le_two_mul_log hs (by positivity) (by linarith : (2 + s + 1 : ℝ) ≤ 2 * (2 + s))
  have hG3 : G (2 + s + 1) ≤ 24 * Real.log (2 + s) ^ 2 / (1 + s) := by
    rw [hG]
    dsimp only
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsum : Real.log (2 + s + 1) ^ 2 + 2 * Real.log (2 + s + 1) + 3 ≤ 24 * Real.log (2 + s) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * Real.log (2 + s) - Real.log (2 + s + 1))
        (by linarith : 0 ≤ 2 * Real.log (2 + s) + Real.log (2 + s + 1)),
        mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log (2 + s)) (by linarith : 0 ≤ 2 * Real.log (2 + s) - 1),
        mul_nonneg (by linarith : 0 ≤ 2 * Real.log (2 + s) - 1) (by linarith : 0 ≤ 2 * Real.log (2 + s) - 1)]
    nlinarith [mul_le_mul_of_nonneg_right hsum (by linarith : (0 : ℝ) ≤ 1 + s), sq_nonneg (Real.log (2 + s))]
  by_cases hsn : s ≤ n
  · have h1 := htel n hsn
    have h2 := hG0 (2 + n + 1) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    have h3 : 6 * G (2 + s + 1) ≤ 144 * Real.log (2 + s) ^ 2 / (1 + s) := by
      calc 6 * G (2 + s + 1) ≤ 6 * (24 * Real.log (2 + s) ^ 2 / (1 + s)) := by linarith
        _ = 144 * Real.log (2 + s) ^ 2 / (1 + s) := by ring
    linarith
  · rw [Finset.Ioc_eq_empty_of_le (by omega), Finset.sum_empty]
    positivity

/-- A sum over `[1, s]` of terms that vanish unless `P t`, where `P t` gives `t ≤ m`, is at most the sum over
`[1, m]`. -/
theorem sum_Icc_ite_le {P : ℕ → Prop} [DecidablePred P] {f : ℕ → ℝ} {m : ℕ} (hf : ∀ t, 0 ≤ f t)
    (hP : ∀ t, P t → t ≤ m) (s : ℕ) :
    ∑ t ∈ Finset.Icc 1 s, (if P t then f t else 0) ≤ ∑ t ∈ Finset.Icc 1 m, f t := by
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun t _ _ => hf t)
  rw [Finset.mem_filter, Finset.mem_Icc] at ht
  rw [Finset.mem_Icc]
  exact ⟨ht.1.1, hP t ht.2⟩

/-- A sum over `[1, s]` of terms that vanish unless `m < t` is at most the sum over `(m, s]`. -/
theorem sum_Icc_ite_lt_le {f : ℕ → ℝ} {m : ℕ} (hf : ∀ t, 0 ≤ f t) (s : ℕ) :
    ∑ t ∈ Finset.Icc 1 s, (if m < t then f t else 0) ≤ ∑ t ∈ Finset.Ioc m s, f t := by
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun t _ _ => hf t)
  rw [Finset.mem_filter, Finset.mem_Icc] at ht
  rw [Finset.mem_Ioc]
  exact ⟨ht.2, ht.1.2⟩

/-- The three regions, pointwise, for `r ≤ a + b` and `a ≤ r + b`, as for `a = N(y)`, `b = N(x − y)`,
`r = N(x)`: `a ≤ 2r` with `2b ≥ r`; `2b < r`, where `2a > r` and `b ≤ r`; `a > 2r`, where `2b > a` and `b > r`. -/
theorem le_regions {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) {r a b : ℕ} (t1 : r ≤ a + b) (t2 : a ≤ r + b) :
    Real.log (2 + a) ^ 2 / (1 + a) ^ 2 / (1 + b) ^ k ≤
      (if a ≤ 2 * r then 2 ^ k / (1 + r) ^ k * (Real.log (2 + a) ^ 2 / (1 + a) ^ 2) else 0) +
      (if 2 * b < r then 16 * Real.log (2 + r) ^ 2 / (1 + r) ^ k / (1 + b) ^ 2 else 0) +
      (if 2 * r < a then 2 / (1 + r) ^ (k - 1) * (Real.log (2 + a) ^ 2 / (1 + a) ^ 3) else 0) := by
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  have hb : (0 : ℝ) ≤ b := b.cast_nonneg
  by_cases h3 : 2 * r < a
  · rw [if_neg (show ¬a ≤ 2 * r by omega), if_neg (show ¬2 * b < r by omega), if_pos h3, zero_add, zero_add]
    have hbr : (r : ℝ) ≤ b := by exact_mod_cast (show r ≤ b by omega)
    have hba : (1 + (a : ℝ)) / 2 ≤ 1 + b := by
      have : (a : ℝ) ≤ 2 * b := by exact_mod_cast (show a ≤ 2 * b by omega)
      linarith
    have hpow : (1 + (r : ℝ)) ^ (k - 1) * ((1 + a) / 2) ≤ (1 + b) ^ k := by
      rw [show (1 + (b : ℝ)) ^ k = (1 + b) ^ (k - 1) * (1 + b) by rw [← pow_succ, Nat.sub_add_cancel hk1]]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) hba (by positivity) (by positivity)
    calc Real.log (2 + a) ^ 2 / (1 + a) ^ 2 / (1 + b) ^ k
        ≤ Real.log (2 + a) ^ 2 / (1 + a) ^ 2 / ((1 + r) ^ (k - 1) * ((1 + a) / 2)) := by gcongr
      _ = 2 / (1 + r) ^ (k - 1) * (Real.log (2 + a) ^ 2 / (1 + a) ^ 3) := by field_simp
  · have h3' : a ≤ 2 * r := not_lt.mp h3
    rw [if_pos h3', if_neg h3, add_zero]
    by_cases h2 : 2 * b < r
    · rw [if_pos h2]
      have hra : (1 + (r : ℝ)) / 2 ≤ 1 + a := by
        have : (r : ℝ) ≤ 2 * a := by exact_mod_cast (show r ≤ 2 * a by omega)
        linarith
      have hbr : (b : ℝ) ≤ r := by exact_mod_cast (show b ≤ r by omega)
      have hlog : Real.log (2 + a) ≤ 2 * Real.log (2 + r) := by
        refine log_le_two_mul_log hr0 (by positivity) ?_
        have : (a : ℝ) ≤ 2 * r := by exact_mod_cast h3'
        linarith
      have hlog0 : 0 ≤ Real.log (2 + (a : ℝ)) := Real.log_nonneg (by linarith)
      have hnum : Real.log (2 + (a : ℝ)) ^ 2 ≤ 4 * Real.log (2 + r) ^ 2 := by nlinarith
      have hfirst : Real.log (2 + a) ^ 2 / (1 + a) ^ 2 ≤ 16 * Real.log (2 + r) ^ 2 / (1 + r) ^ 2 := by
        calc Real.log (2 + a) ^ 2 / (1 + a) ^ 2 ≤ 4 * Real.log (2 + r) ^ 2 / ((1 + r) / 2) ^ 2 := by gcongr
          _ = 16 * Real.log (2 + r) ^ 2 / (1 + r) ^ 2 := by field_simp; ring
      have hkey : (1 + (r : ℝ)) ^ k * (1 + b) ^ 2 ≤ (1 + r) ^ 2 * (1 + b) ^ k := by
        have hp : (1 + (b : ℝ)) ^ (2 - k) ≤ (1 + r) ^ (2 - k) := pow_le_pow_left₀ (by positivity) (by linarith) _
        have e3 : (1 + (r : ℝ)) ^ 2 = (1 + r) ^ (2 - k) * (1 + r) ^ k := by rw [← pow_add, Nat.sub_add_cancel hk2]
        have e4 : (1 + (b : ℝ)) ^ 2 = (1 + b) ^ (2 - k) * (1 + b) ^ k := by rw [← pow_add, Nat.sub_add_cancel hk2]
        rw [e3, e4]
        have := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ (1 + r) ^ k * (1 + b) ^ k)
        linarith
      have hB : Real.log (2 + a) ^ 2 / (1 + a) ^ 2 / (1 + b) ^ k ≤
          16 * Real.log (2 + r) ^ 2 / (1 + r) ^ k / (1 + b) ^ 2 := by
        calc Real.log (2 + a) ^ 2 / (1 + a) ^ 2 / (1 + b) ^ k
            ≤ 16 * Real.log (2 + r) ^ 2 / (1 + r) ^ 2 / (1 + b) ^ k := by gcongr
          _ = 16 * Real.log (2 + r) ^ 2 / ((1 + r) ^ 2 * (1 + b) ^ k) := by rw [div_div]
          _ ≤ 16 * Real.log (2 + r) ^ 2 / ((1 + r) ^ k * (1 + b) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hkey
          _ = 16 * Real.log (2 + r) ^ 2 / (1 + r) ^ k / (1 + b) ^ 2 := by rw [div_div]
      have hA : 0 ≤ 2 ^ k / (1 + (r : ℝ)) ^ k * (Real.log (2 + a) ^ 2 / (1 + a) ^ 2) := by positivity
      linarith
    · rw [if_neg h2, add_zero]
      have hrb : (1 + (r : ℝ)) / 2 ≤ 1 + b := by
        have : (r : ℝ) ≤ 2 * b := by exact_mod_cast not_lt.mp h2
        linarith
      calc Real.log (2 + a) ^ 2 / (1 + a) ^ 2 / (1 + b) ^ k
          ≤ Real.log (2 + a) ^ 2 / (1 + a) ^ 2 / ((1 + r) / 2) ^ k := by gcongr
        _ = 2 ^ k / (1 + r) ^ k * (Real.log (2 + a) ^ 2 / (1 + a) ^ 2) := by rw [div_pow]; field_simp

/-- The shells of the first region: `Σ_{t=1}^s 6t p₁(t) ≤ 48 · 2^k log³(2 + r)/(1 + r)^k`. -/
theorem sum_shell_le_one (k r s : ℕ) :
    ∑ t ∈ Finset.Icc 1 s, 6 * (t : ℝ) * (if t ≤ 2 * r then 2 ^ k / (1 + r) ^ k * (Real.log (2 + t) ^ 2 / (1 + t) ^ 2)
      else 0) ≤ 2 ^ k * 48 * (Real.log (2 + r) ^ 3 / (1 + r) ^ k) := by
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hL2 := half_le_log_two_add hr0
  simp only [mul_ite, mul_zero]
  refine (sum_Icc_ite_le (m := 2 * r) (fun t => by positivity) (fun t h => h) s).trans ?_
  have hterm : ∀ t : ℕ, t ∈ Finset.Icc 1 (2 * r) →
      6 * (t : ℝ) * (2 ^ k / (1 + r) ^ k * (Real.log (2 + t) ^ 2 / (1 + t) ^ 2)) ≤
        2 ^ k / (1 + r) ^ k * (24 * Real.log (2 + r) ^ 2) * (1 / (1 + t)) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have htr : (t : ℝ) ≤ 2 * r := by exact_mod_cast ht.2
    have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
    have hlog : Real.log (2 + t) ≤ 2 * Real.log (2 + r) := log_le_two_mul_log hr0 (by positivity) (by linarith)
    have hlog0 : 0 ≤ Real.log (2 + (t : ℝ)) := Real.log_nonneg (by linarith)
    have hsq : Real.log (2 + (t : ℝ)) ^ 2 ≤ 4 * Real.log (2 + r) ^ 2 := by nlinarith
    have h6 : 6 * (t : ℝ) * (Real.log (2 + t) ^ 2 / (1 + t) ^ 2) ≤ 24 * Real.log (2 + r) ^ 2 * (1 / (1 + t)) := by
      have e1 : 6 * (t : ℝ) * (Real.log (2 + t) ^ 2 / (1 + t) ^ 2) = 6 * t * Real.log (2 + t) ^ 2 / (1 + t) ^ 2 := by
        ring
      have e2 : 24 * Real.log (2 + r) ^ 2 * (1 / (1 + (t : ℝ))) =
          24 * Real.log (2 + r) ^ 2 * (1 + t) / (1 + t) ^ 2 := by
        field_simp
      rw [e1, e2]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [mul_le_mul hsq (by linarith : (t : ℝ) ≤ 1 + t) ht0 (by positivity)]
    calc 6 * (t : ℝ) * (2 ^ k / (1 + r) ^ k * (Real.log (2 + t) ^ 2 / (1 + t) ^ 2))
        = 2 ^ k / (1 + r) ^ k * (6 * t * (Real.log (2 + t) ^ 2 / (1 + t) ^ 2)) := by ring
      _ ≤ 2 ^ k / (1 + r) ^ k * (24 * Real.log (2 + r) ^ 2 * (1 / (1 + t))) := by gcongr
      _ = 2 ^ k / (1 + r) ^ k * (24 * Real.log (2 + r) ^ 2) * (1 / (1 + t)) := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hlog : Real.log (1 + ((2 * r : ℕ) : ℝ)) ≤ 2 * Real.log (2 + r) := by
    push_cast; exact log_le_two_mul_log hr0 (by positivity) (by linarith)
  calc 2 ^ k / (1 + r) ^ k * (24 * Real.log (2 + r) ^ 2) * ∑ t ∈ Finset.Icc 1 (2 * r), 1 / (1 + (t : ℝ))
      ≤ 2 ^ k / (1 + r) ^ k * (24 * Real.log (2 + r) ^ 2) * (2 * Real.log (2 + r)) := by
        gcongr; exact (sum_Icc_inv_le_log (2 * r)).trans hlog
    _ = 2 ^ k * 48 * (Real.log (2 + r) ^ 3 / (1 + r) ^ k) := by ring

/-- The shells of the second region: `Σ_{t=1}^s 6t p₂(t) ≤ 96 log³(2 + r)/(1 + r)^k`. -/
theorem sum_shell_le_two (k r s : ℕ) :
    ∑ t ∈ Finset.Icc 1 s, 6 * (t : ℝ) * (if 2 * t < r then 16 * Real.log (2 + r) ^ 2 / (1 + r) ^ k / (1 + t) ^ 2
      else 0) ≤ 96 * (Real.log (2 + r) ^ 3 / (1 + r) ^ k) := by
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hL2 := half_le_log_two_add hr0
  simp only [mul_ite, mul_zero]
  refine (sum_Icc_ite_le (m := r) (fun t => by positivity) (fun t h => by omega) s).trans ?_
  have hterm : ∀ t : ℕ, t ∈ Finset.Icc 1 r →
      6 * (t : ℝ) * (16 * Real.log (2 + r) ^ 2 / (1 + r) ^ k / (1 + t) ^ 2) ≤
        96 * Real.log (2 + r) ^ 2 / (1 + r) ^ k * (1 / (1 + t)) := by
    intro t _
    have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
    have e1 : 6 * (t : ℝ) * (16 * Real.log (2 + r) ^ 2 / (1 + r) ^ k / (1 + t) ^ 2) =
        96 * Real.log (2 + r) ^ 2 / (1 + r) ^ k * (t / (1 + t) ^ 2) := by ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hlog : Real.log (1 + (r : ℝ)) ≤ Real.log (2 + r) := Real.log_le_log (by positivity) (by linarith)
  calc 96 * Real.log (2 + r) ^ 2 / (1 + r) ^ k * ∑ t ∈ Finset.Icc 1 r, 1 / (1 + (t : ℝ))
      ≤ 96 * Real.log (2 + r) ^ 2 / (1 + r) ^ k * Real.log (2 + r) := by
        gcongr; exact (sum_Icc_inv_le_log r).trans hlog
    _ = 96 * (Real.log (2 + r) ^ 3 / (1 + r) ^ k) := by ring

/-- The shells of the third region: `Σ_{t=1}^s 6t p₃(t) ≤ 13824 log³(2 + r)/(1 + r)^k`, by the tail. -/
theorem sum_shell_le_three {k : ℕ} (hk1 : 1 ≤ k) (r s : ℕ) :
    ∑ t ∈ Finset.Icc 1 s, 6 * (t : ℝ) * (if 2 * r < t then 2 / (1 + r) ^ (k - 1) * (Real.log (2 + t) ^ 2 / (1 + t) ^ 3)
      else 0) ≤ 13824 * (Real.log (2 + r) ^ 3 / (1 + r) ^ k) := by
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hL2 := half_le_log_two_add hr0
  simp only [mul_ite, mul_zero]
  refine (sum_Icc_ite_lt_le (fun t => by positivity) s).trans ?_
  have hterm : ∀ t : ℕ, t ∈ Finset.Ioc (2 * r) s →
      6 * (t : ℝ) * (2 / (1 + r) ^ (k - 1) * (Real.log (2 + t) ^ 2 / (1 + t) ^ 3)) ≤
        12 / (1 + r) ^ (k - 1) * (Real.log (2 + t) ^ 2 / (1 + t) ^ 2) := by
    intro t _
    have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
    have e1 : 6 * (t : ℝ) * (2 / (1 + r) ^ (k - 1) * (Real.log (2 + t) ^ 2 / (1 + t) ^ 3)) =
        12 / (1 + r) ^ (k - 1) * (Real.log (2 + t) ^ 2 * (t / (1 + t) ^ 3)) := by ring
    have e2 : 12 / (1 + (r : ℝ)) ^ (k - 1) * (Real.log (2 + t) ^ 2 / (1 + t) ^ 2) =
        12 / (1 + r) ^ (k - 1) * (Real.log (2 + t) ^ 2 * (1 / (1 + t) ^ 2)) := by ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by positivity : (0 : ℝ) < 1 + t) 2]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hT := sum_Ioc_log_sq_le (2 * r) s
  push_cast at hT
  have hlog : Real.log (2 + 2 * (r : ℝ)) ≤ 2 * Real.log (2 + r) := log_le_two_mul_log hr0 (by positivity) (by linarith)
  have hlog0 : 0 ≤ Real.log (2 + 2 * (r : ℝ)) := Real.log_nonneg (by linarith)
  have hsq : Real.log (2 + 2 * (r : ℝ)) ^ 2 ≤ 4 * Real.log (2 + r) ^ 2 := by nlinarith
  have hT' : 144 * Real.log (2 + 2 * (r : ℝ)) ^ 2 / (1 + 2 * r) ≤ 576 * Real.log (2 + r) ^ 2 / (1 + r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (Real.log (2 + (r : ℝ)))]
  have hk' : (1 + (r : ℝ)) ^ (k - 1) * (1 + r) = (1 + r) ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk1]
  have hL23 : Real.log (2 + (r : ℝ)) ^ 2 ≤ 2 * Real.log (2 + r) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (Real.log (2 + (r : ℝ)))) (by linarith : 0 ≤ 2 * Real.log (2 + (r : ℝ)) - 1)]
  calc 12 / (1 + (r : ℝ)) ^ (k - 1) * ∑ t ∈ Finset.Ioc (2 * r) s, Real.log (2 + t) ^ 2 / (1 + t) ^ 2
      ≤ 12 / (1 + (r : ℝ)) ^ (k - 1) * (576 * Real.log (2 + r) ^ 2 / (1 + r)) := by
        gcongr; exact hT.trans hT'
    _ = 6912 * (Real.log (2 + r) ^ 2 / (1 + r) ^ k) := by rw [← hk']; field_simp; ring
    _ ≤ 6912 * (2 * Real.log (2 + r) ^ 3 / (1 + r) ^ k) := by gcongr
    _ = 13824 * (Real.log (2 + r) ^ 3 / (1 + r) ^ k) := by ring

/-- `log² 2 ≤ 2 log³(2 + r)`: the value at `t = 0` of the first radial piece. -/
theorem log_two_sq_le (r : ℕ) : Real.log 2 ^ 2 ≤ 2 * Real.log (2 + (r : ℝ)) ^ 3 := by
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have h0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : Real.log 2 ≤ Real.log (2 + (r : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have h2 := half_le_log_two_add hr
  nlinarith [mul_le_mul h1 h1 h0 (by linarith), mul_nonneg (sq_nonneg (Real.log (2 + (r : ℝ))))
    (by linarith : (0 : ℝ) ≤ 2 * Real.log (2 + (r : ℝ)) - 1)]

theorem log_sq_div_le (r k : ℕ) :
    Real.log (2 + (r : ℝ)) ^ 2 / (1 + r) ^ k ≤ 2 * (Real.log (2 + r) ^ 3 / (1 + r) ^ k) := by
  have h := half_le_log_two_add (r.cast_nonneg : (0 : ℝ) ≤ r)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [mul_nonneg (sq_nonneg (Real.log (2 + (r : ℝ)))) (by linarith : (0 : ℝ) ≤ 2 * Real.log (2 + r) - 1)]

theorem log_cube_div_nonneg (r k : ℕ) : 0 ≤ Real.log (2 + (r : ℝ)) ^ 3 / (1 + r) ^ k :=
  div_nonneg (pow_nonneg (Real.log_nonneg (by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])) 3) (by positivity)

/-- The three pieces of `le_regions` at `r = N(x)`, `a = N(y)`, `b = N(x − y)`. -/
theorem kern_le_pieces {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (x y : ℤ × ℤ) :
    Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2 / (1 + latNorm (x - y)) ^ k ≤
      (if latNorm y ≤ 2 * latNorm x then
        2 ^ k / (1 + (latNorm x : ℝ)) ^ k * (Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2) else 0) +
      (if 2 * latNorm (x - y) < latNorm x then
        16 * Real.log (2 + (latNorm x : ℝ)) ^ 2 / (1 + latNorm x) ^ k / (1 + latNorm (x - y)) ^ 2 else 0) +
      (if 2 * latNorm x < latNorm y then
        2 / (1 + (latNorm x : ℝ)) ^ (k - 1) * (Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 3) else 0) := by
  have t1 := latNorm_add_le y (x - y)
  have t2 := latNorm_add_le x (y - x)
  rw [add_sub_cancel] at t1 t2
  rw [← neg_sub, latNorm_neg] at t2
  exact le_regions hk1 hk2 t1 t2

/-- The first piece summed: the region `N(y) ≤ 2N(x)`. -/
theorem tsum_piece_one_le (k : ℕ) (x : ℤ × ℤ) :
    Summable (fun y : ℤ × ℤ => if latNorm y ≤ 2 * latNorm x then
      2 ^ k / (1 + (latNorm x : ℝ)) ^ k * (Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2) else 0) ∧
    ∑' y : ℤ × ℤ, (if latNorm y ≤ 2 * latNorm x then
      2 ^ k / (1 + (latNorm x : ℝ)) ^ k * (Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2) else 0) ≤
      2 ^ k * 50 * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ k) := by
  have hg0 : ∀ y : ℤ × ℤ, 0 ≤ (if latNorm y ≤ 2 * latNorm x then
      2 ^ k / (1 + (latNorm x : ℝ)) ^ k * (Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2) else 0) :=
    fun y => by split_ifs <;> positivity
  obtain ⟨hs, ht⟩ := summable_of_abs_le (B := 2 ^ k * 48 * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ k))
    (h := fun t => if t ≤ 2 * latNorm x then
      2 ^ k / (1 + (latNorm x : ℝ)) ^ k * (Real.log (2 + t) ^ 2 / (1 + t) ^ 2) else 0)
    (fun y => (abs_of_nonneg (hg0 y)).le) (sum_shell_le_one k (latNorm x))
  refine ⟨hs, ((tsum_congr fun y => (abs_of_nonneg (hg0 y)).symm).trans_le ht).trans ?_⟩
  show (if (0 : ℕ) ≤ 2 * latNorm x then 2 ^ k / (1 + (latNorm x : ℝ)) ^ k *
      (Real.log (2 + ((0 : ℕ) : ℝ)) ^ 2 / (1 + ((0 : ℕ) : ℝ)) ^ 2) else 0) +
    2 ^ k * 48 * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ k) ≤
    2 ^ k * 50 * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ k)
  rw [if_pos (Nat.zero_le _), Nat.cast_zero, add_zero, add_zero, one_pow, div_one]
  have h := mul_le_mul_of_nonneg_left (log_two_sq_le (latNorm x))
    (by positivity : (0 : ℝ) ≤ 2 ^ k / (1 + (latNorm x : ℝ)) ^ k)
  calc 2 ^ k / (1 + (latNorm x : ℝ)) ^ k * Real.log 2 ^ 2 +
        2 ^ k * 48 * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ k)
      ≤ 2 ^ k / (1 + (latNorm x : ℝ)) ^ k * (2 * Real.log (2 + latNorm x) ^ 3) +
        2 ^ k * 48 * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ k) := by linarith
    _ = 2 ^ k * 50 * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ k) := by ring

/-- The second piece summed: the region `2N(x − y) < N(x)`, shifted to `z = x − y`. -/
theorem tsum_piece_two_le (k : ℕ) (x : ℤ × ℤ) :
    Summable (fun y : ℤ × ℤ => if 2 * latNorm (x - y) < latNorm x then
      16 * Real.log (2 + (latNorm x : ℝ)) ^ 2 / (1 + latNorm x) ^ k / (1 + latNorm (x - y)) ^ 2 else 0) ∧
    ∑' y : ℤ × ℤ, (if 2 * latNorm (x - y) < latNorm x then
      16 * Real.log (2 + (latNorm x : ℝ)) ^ 2 / (1 + latNorm x) ^ k / (1 + latNorm (x - y)) ^ 2 else 0) ≤
      128 * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ k) := by
  have hg0 : ∀ z : ℤ × ℤ, 0 ≤ (if 2 * latNorm z < latNorm x then
      16 * Real.log (2 + (latNorm x : ℝ)) ^ 2 / (1 + latNorm x) ^ k / (1 + latNorm z) ^ 2 else 0) :=
    fun z => by split_ifs <;> positivity
  obtain ⟨hs, ht⟩ := summable_of_abs_le (B := 96 * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ k))
    (h := fun t => if 2 * t < latNorm x then
      16 * Real.log (2 + (latNorm x : ℝ)) ^ 2 / (1 + latNorm x) ^ k / (1 + t) ^ 2 else 0)
    (fun z => (abs_of_nonneg (hg0 z)).le) (sum_shell_le_two k (latNorm x))
  have hs' := (Equiv.subLeft x).summable_iff.mpr hs
  have he := (Equiv.subLeft x).tsum_eq (fun z : ℤ × ℤ => if 2 * latNorm z < latNorm x then
      16 * Real.log (2 + (latNorm x : ℝ)) ^ 2 / (1 + latNorm x) ^ k / (1 + latNorm z) ^ 2 else 0)
  simp only [Function.comp_def, Equiv.subLeft_apply] at hs' he
  refine ⟨hs', ?_⟩
  rw [he]
  refine ((tsum_congr fun z => (abs_of_nonneg (hg0 z)).symm).trans_le ht).trans ?_
  show (if 2 * (0 : ℕ) < latNorm x then 16 * Real.log (2 + (latNorm x : ℝ)) ^ 2 / (1 + latNorm x) ^ k /
      (1 + ((0 : ℕ) : ℝ)) ^ 2 else 0) + 96 * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ k) ≤
    128 * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ k)
  have hq := log_sq_div_le (latNorm x) k
  have hq0 := log_cube_div_nonneg (latNorm x) k
  split_ifs
  · rw [Nat.cast_zero, add_zero, one_pow, div_one, mul_div_assoc]
    linarith
  · linarith

/-- The third piece summed: the region `2N(x) < N(y)`. -/
theorem tsum_piece_three_le {k : ℕ} (hk1 : 1 ≤ k) (x : ℤ × ℤ) :
    Summable (fun y : ℤ × ℤ => if 2 * latNorm x < latNorm y then
      2 / (1 + (latNorm x : ℝ)) ^ (k - 1) * (Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 3) else 0) ∧
    ∑' y : ℤ × ℤ, (if 2 * latNorm x < latNorm y then
      2 / (1 + (latNorm x : ℝ)) ^ (k - 1) * (Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 3) else 0) ≤
      13824 * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ k) := by
  have hg0 : ∀ y : ℤ × ℤ, 0 ≤ (if 2 * latNorm x < latNorm y then
      2 / (1 + (latNorm x : ℝ)) ^ (k - 1) * (Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 3) else 0) :=
    fun y => by split_ifs <;> positivity
  obtain ⟨hs, ht⟩ := summable_of_abs_le (B := 13824 * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ k))
    (h := fun t => if 2 * latNorm x < t then
      2 / (1 + (latNorm x : ℝ)) ^ (k - 1) * (Real.log (2 + t) ^ 2 / (1 + t) ^ 3) else 0)
    (fun y => (abs_of_nonneg (hg0 y)).le) (sum_shell_le_three hk1 (latNorm x))
  refine ⟨hs, ((tsum_congr fun y => (abs_of_nonneg (hg0 y)).symm).trans_le ht).trans ?_⟩
  show (if 2 * latNorm x < (0 : ℕ) then 2 / (1 + (latNorm x : ℝ)) ^ (k - 1) *
      (Real.log (2 + ((0 : ℕ) : ℝ)) ^ 2 / (1 + ((0 : ℕ) : ℝ)) ^ 3) else 0) +
    13824 * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ k) ≤
    13824 * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ k)
  rw [if_neg (Nat.not_lt_zero _), zero_add]

/-- The convolution bound behind (32) and (33): for `k = 1, 2`, `Σ_y log²(2 + N(y))/((1 + N(y))² (1 + N(x − y))^k)`
converges and is at most `C log³(2 + N(x))/(1 + N(x))^k`, by `kern_le_pieces` and the three piece sums. -/
theorem exists_tsum_le {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) : ∃ C, ∀ x : ℤ × ℤ,
    Summable (fun y => Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2 / (1 + latNorm (x - y)) ^ k) ∧
    ∑' y, Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2 / (1 + latNorm (x - y)) ^ k ≤
      C * Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ k := by
  refine ⟨2 ^ k * 14002, fun x => ?_⟩
  obtain ⟨hs₁, ht₁⟩ := tsum_piece_one_le k x
  obtain ⟨hs₂, ht₂⟩ := tsum_piece_two_le k x
  obtain ⟨hs₃, ht₃⟩ := tsum_piece_three_le hk1 x
  have hsum := (hs₁.add hs₂).add hs₃
  have hker := Summable.of_nonneg_of_le (fun y => by positivity) (kern_le_pieces hk1 hk2 x) hsum
  refine ⟨hker, ?_⟩
  have h := Summable.tsum_le_tsum (kern_le_pieces hk1 hk2 x) hker hsum
  rw [Summable.tsum_add (hs₁.add hs₂) hs₃, Summable.tsum_add hs₁ hs₂] at h
  have hQ0 := log_cube_div_nonneg (latNorm x) k
  have hQk : Real.log (2 + (latNorm x : ℝ)) ^ 3 / (1 + latNorm x) ^ k ≤
      2 ^ k * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ k) :=
    le_mul_of_one_le_left hQ0 (one_le_pow₀ (by norm_num))
  rw [mul_div_assoc]
  linarith

/-! ## The correction `v`: (30)–(33) -/

/-- The correction `v(x) = ½ Σ_{y, j} J(y, j) [H(x − y) − H(x − y − e_j)]`, `H = −g/π`. -/
def latV (g : ℤ × ℤ → ℝ) (J : ℤ × ℤ → Fin 6 → ℝ) (x : ℤ × ℤ) : ℝ :=
  (∑' y, ∑ j, J y j * (-g (x - y) / π - -g (x - y - ustep j) / π)) / 2

theorem ustep_add_three_eq_neg (j : Fin 6) : ustep (j + 3) = -ustep j :=
  (neg_eq_of_add_eq_zero_right (ustep_add_ustep_add_three j)).symm

/-- `H(z) − H(z − e_j) = D_{j+3} g(z)/π`, since `z − e_j = z + e_{j+3}`. -/
theorem neg_div_sub_eq_latD (g : ℤ × ℤ → ℝ) (z : ℤ × ℤ) (j : Fin 6) :
    -g z / π - -g (z - ustep j) / π = latD (j + 3) g z / π := by
  rw [latD, ustep_add_three_eq_neg, ← sub_eq_add_neg]
  ring

/-- `K ≥ 0` in (29)'s bound. -/
theorem nonneg_of_abs_le_log {J : ℤ × ℤ → Fin 6 → ℝ} {K : ℝ}
    (hJb : ∀ y j, |J y j| ≤ K * Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2) : 0 ≤ K := by
  have h := (abs_nonneg _).trans (hJb 0 0)
  rw [latNorm_zero, Nat.cast_zero, add_zero, add_zero, one_pow, div_one] at h
  have hP : 0 < Real.log 2 ^ 2 := pow_pos (Real.log_pos (by norm_num)) 2
  exact le_of_not_gt fun hK => absurd h (not_le.mpr (mul_neg_of_neg_of_pos hK hP))

/-- A term of `v` at distance `N(x − y)`: by (29) and `|D_e g| ≤ C₁/(1 + N)`. -/
theorem abs_term_le {g : ℤ × ℤ → ℝ} {J : ℤ × ℤ → Fin 6 → ℝ} {K C₁ : ℝ}
    (hJb : ∀ y j, |J y j| ≤ K * Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2)
    (hC : ∀ z e, |latD e g z| ≤ C₁ / (1 + latNorm z)) (x y : ℤ × ℤ) (j : Fin 6) :
    |J y j * (-g (x - y) / π - -g (x - y - ustep j) / π)| ≤
      K * C₁ / π * (Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2 / (1 + latNorm (x - y)) ^ 1) := by
  rw [neg_div_sub_eq_latD, abs_mul, abs_div, abs_of_pos Real.pi_pos]
  have h1 := hJb y j
  have h2 := div_le_div_of_nonneg_right (hC (x - y) (j + 3)) Real.pi_pos.le
  calc |J y j| * (|latD (j + 3) g (x - y)| / π)
      ≤ K * Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2 * (C₁ / (1 + latNorm (x - y)) / π) :=
        mul_le_mul h1 h2 (by positivity) ((abs_nonneg _).trans h1)
    _ = K * C₁ / π * (Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2 / (1 + latNorm (x - y)) ^ 1) := by ring

/-- The difference of a term of `v` along `e_f`: by (29) and `|D_f D_e g| ≤ C₂/(1 + N)²`. -/
theorem abs_term_sub_le {g : ℤ × ℤ → ℝ} {J : ℤ × ℤ → Fin 6 → ℝ} {K C₂ : ℝ}
    (hJb : ∀ y j, |J y j| ≤ K * Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2)
    (hC : ∀ z e f, |latD f (latD e g) z| ≤ C₂ / (1 + latNorm z) ^ 2) (x y : ℤ × ℤ) (f j : Fin 6) :
    |J y j * (-g (x + ustep f - y) / π - -g (x + ustep f - y - ustep j) / π) -
        J y j * (-g (x - y) / π - -g (x - y - ustep j) / π)| ≤
      K * C₂ / π * (Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2 / (1 + latNorm (x - y)) ^ 2) := by
  have e : latD (j + 3) g (x + ustep f - y) - latD (j + 3) g (x - y) = latD f (latD (j + 3) g) (x - y) := by
    rw [show x + ustep f - y = x - y + ustep f by abel]
    rfl
  rw [← mul_sub, neg_div_sub_eq_latD, neg_div_sub_eq_latD, ← sub_div, e, abs_mul, abs_div, abs_of_pos Real.pi_pos]
  have h1 := hJb y j
  have h2 := div_le_div_of_nonneg_right (hC (x - y) (j + 3) f) Real.pi_pos.le
  calc |J y j| * (|latD f (latD (j + 3) g) (x - y)| / π)
      ≤ K * Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2 * (C₂ / (1 + latNorm (x - y)) ^ 2 / π) :=
        mul_le_mul h1 h2 (by positivity) ((abs_nonneg _).trans h1)
    _ = K * C₂ / π * (Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2 / (1 + latNorm (x - y)) ^ 2) := by ring

/-- (30): the series of `v` converges absolutely, term by term in `j`. -/
theorem summable_latV {g : ℤ × ℤ → ℝ}
    (hL : ∀ z, latLap (fun _ _ => latW₀) g z = if z = 0 then -π else 0)
    (hb : ∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm z)))
    {J : ℤ × ℤ → Fin 6 → ℝ} {K : ℝ}
    (hJb : ∀ y j, |J y j| ≤ K * Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2) (x : ℤ × ℤ) (j : Fin 6) :
    Summable fun y => |J y j * (-g (x - y) / π - -g (x - y - ustep j) / π)| := by
  obtain ⟨C₁, C₂, C₃, hC⟩ := exists_abs_latD_le_pow hL hb
  obtain ⟨C, hC'⟩ := exists_tsum_le (k := 1) le_rfl (by norm_num)
  exact Summable.of_nonneg_of_le (fun y => abs_nonneg _)
    (fun y => abs_term_le hJb (fun z e => (hC z e 0 0).1) x y j) ((hC' x).1.mul_left (K * C₁ / π))

/-- (31): `L₀v = div J`. `L₀` applies termwise, `L₀H(· − y) = δ_y`, and `J(x − e_j, j) = −J(x, j + 3)`. -/
theorem latLap_latV {g : ℤ × ℤ → ℝ}
    (hL : ∀ z, latLap (fun _ _ => latW₀) g z = if z = 0 then -π else 0)
    (hb : ∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm z)))
    {J : ℤ × ℤ → Fin 6 → ℝ} (hJ : ∀ y j, J (y + ustep j) (j + 3) = -J y j) {K : ℝ}
    (hJb : ∀ y j, |J y j| ≤ K * Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2) (x : ℤ × ℤ) :
    latLap (fun _ _ => latW₀) (latV g J) x = ∑ j, J x j := by
  have hK : ∀ z, ∑ i : Fin 6, latW₀ * (-g z / π - -g (z + ustep i) / π) = if z = 0 then 1 else 0 := by
    intro z
    have h := hL z
    simp only [latLap] at h
    have e1 : ∀ i : Fin 6, latW₀ * (-g z / π - -g (z + ustep i) / π) = -(latW₀ * (g z - g (z + ustep i))) / π :=
      fun i => by ring
    have e : ∑ i : Fin 6, latW₀ * (-g z / π - -g (z + ustep i) / π) =
        -(∑ i : Fin 6, latW₀ * (g z - g (z + ustep i))) / π := by
      simp only [e1]
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
    rw [e, h]
    split_ifs
    · rw [neg_neg, div_self Real.pi_ne_zero]
    · rw [neg_zero, zero_div]
  have hs : ∀ (x' : ℤ × ℤ) (j : Fin 6), Summable fun y => J y j * (-g (x' - y) / π - -g (x' - y - ustep j) / π) :=
    fun x' j => summable_abs_iff.mp (summable_latV hL hb hJb x' j)
  have hT : ∀ x' : ℤ × ℤ, Summable fun y => ∑ j, J y j * (-g (x' - y) / π - -g (x' - y - ustep j) / π) :=
    fun x' => summable_sum fun j _ => hs x' j
  have step : ∀ i : Fin 6, latW₀ * (latV g J x - latV g J (x + ustep i)) =
      ∑' y, latW₀ * (∑ j, J y j * (-g (x - y) / π - -g (x - y - ustep j) / π) -
        ∑ j, J y j * (-g (x + ustep i - y) / π - -g (x + ustep i - y - ustep j) / π)) / 2 := by
    intro i
    unfold latV
    rw [tsum_div_const, tsum_mul_left, (hT x).tsum_sub (hT (x + ustep i))]
    ring
  have hf : ∀ i : Fin 6, Summable fun y => latW₀ * (∑ j, J y j * (-g (x - y) / π - -g (x - y - ustep j) / π) -
        ∑ j, J y j * (-g (x + ustep i - y) / π - -g (x + ustep i - y - ustep j) / π)) / 2 :=
    fun i => (((hT x).sub (hT (x + ustep i))).mul_left latW₀).div_const 2
  simp only [latLap, step]
  rw [← Summable.tsum_finsetSum fun i _ => hf i]
  have e3 : ∀ (y : ℤ × ℤ) (j : Fin 6), ∑ i : Fin 6, latW₀ * (J y j * (-g (x - y) / π - -g (x - y - ustep j) / π) -
        J y j * (-g (x + ustep i - y) / π - -g (x + ustep i - y - ustep j) / π)) / 2 =
      (J y j * (if x - y = 0 then 1 else 0) - J y j * (if x - y - ustep j = 0 then 1 else 0)) / 2 := by
    intro y j
    rw [← hK (x - y), ← hK (x - y - ustep j), ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show x + ustep i - y - ustep j = x - y - ustep j + ustep i by abel,
      show x + ustep i - y = x - y + ustep i by abel]
    ring
  have e2 : ∀ y : ℤ × ℤ, ∑ i : Fin 6, latW₀ * (∑ j, J y j * (-g (x - y) / π - -g (x - y - ustep j) / π) -
        ∑ j, J y j * (-g (x + ustep i - y) / π - -g (x + ustep i - y - ustep j) / π)) / 2 =
      ∑ j, (J y j * (if x - y = 0 then 1 else 0) - J y j * (if x - y - ustep j = 0 then 1 else 0)) / 2 := by
    intro y
    simp only [← e3 y]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  have hA : ∀ j : Fin 6, HasSum (fun y => J y j * (if x - y = 0 then (1 : ℝ) else 0)) (J x j) := by
    intro j
    have h := hasSum_single (f := fun y => J y j * (if x - y = 0 then (1 : ℝ) else 0)) x
      (fun y hy => by
        show J y j * (if x - y = 0 then (1 : ℝ) else 0) = 0
        rw [if_neg (fun h => hy (sub_eq_zero.mp h).symm), mul_zero])
    simpa only [sub_self, ↓reduceIte, mul_one] using h
  have hB : ∀ j : Fin 6,
      HasSum (fun y => J y j * (if x - y - ustep j = 0 then (1 : ℝ) else 0)) (J (x - ustep j) j) := by
    intro j
    have h := hasSum_single (f := fun y => J y j * (if x - y - ustep j = 0 then (1 : ℝ) else 0)) (x - ustep j)
      (fun y hy => by
        show J y j * (if x - y - ustep j = 0 then (1 : ℝ) else 0) = 0
        rw [if_neg (fun h => hy (by rw [← sub_eq_zero, show y - (x - ustep j) = -(x - y - ustep j) by abel, h,
          neg_zero])), mul_zero])
    simpa only [sub_sub_cancel, sub_self, ↓reduceIte, mul_one] using h
  have hJ' : ∀ j : Fin 6, J (x - ustep j) j = -J x (j + 3) := by
    intro j
    have h := hJ x (j + 3)
    rwa [ustep_add_three_eq_neg, ← sub_eq_add_neg, add_assoc, show (3 : Fin 6) + 3 = 0 by decide, add_zero] at h
  have hsum3 : ∑ j : Fin 6, J x (j + 3) = ∑ j : Fin 6, J x j :=
    Fintype.sum_equiv (Equiv.addRight 3) _ _ (fun j => rfl)
  rw [tsum_congr e2, (hasSum_sum fun j _ => ((hA j).sub (hB j)).div_const 2).tsum_eq]
  simp only [hJ', sub_neg_eq_add]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hsum3]
  ring

/-- (32): `|v(x)| ≤ C K log³(2 + N(x))/(1 + N(x))`, one `C` for every `J` with (29)'s bound `K`. -/
theorem exists_abs_latV_le {g : ℤ × ℤ → ℝ}
    (hL : ∀ z, latLap (fun _ _ => latW₀) g z = if z = 0 then -π else 0)
    (hb : ∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm z))) :
    ∃ C, ∀ (J : ℤ × ℤ → Fin 6 → ℝ) (K : ℝ),
      (∀ y j, |J y j| ≤ K * Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2) →
      ∀ x, |latV g J x| ≤ C * K * Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) := by
  obtain ⟨C₁, C₂, C₃, hC⟩ := exists_abs_latD_le_pow hL hb
  obtain ⟨C, hC'⟩ := exists_tsum_le (k := 1) le_rfl (by norm_num)
  have hC₁ : 0 ≤ C₁ := le_of_not_gt fun h =>
    absurd ((abs_nonneg _).trans (hC 0 0 0 0).1) (not_le.mpr (div_neg_of_neg_of_pos h (by positivity)))
  refine ⟨3 * (C₁ / π) * C, fun J K hJb x => ?_⟩
  have hK := nonneg_of_abs_le_log hJb
  have hterm : ∀ y, |∑ j, J y j * (-g (x - y) / π - -g (x - y - ustep j) / π)| ≤
      6 * (K * C₁ / π) * (Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2 / (1 + latNorm (x - y)) ^ 1) := by
    intro y
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => abs_term_le hJb (fun z e => (hC z e 0 0).1) x y j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hB := (hC' x).1.mul_left (6 * (K * C₁ / π))
  have hA : Summable fun y => |∑ j, J y j * (-g (x - y) / π - -g (x - y - ustep j) / π)| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm hB
  have hn := norm_tsum_le_tsum_norm (f := fun y => ∑ j, J y j * (-g (x - y) / π - -g (x - y - ustep j) / π))
    (by simpa only [Real.norm_eq_abs] using hA)
  simp only [Real.norm_eq_abs] at hn
  have h6 : 0 ≤ 6 * (K * C₁ / π) := by positivity
  unfold latV
  rw [abs_div, abs_two]
  calc |∑' y, ∑ j, J y j * (-g (x - y) / π - -g (x - y - ustep j) / π)| / 2
      ≤ (∑' y, |∑ j, J y j * (-g (x - y) / π - -g (x - y - ustep j) / π)|) / 2 :=
        div_le_div_of_nonneg_right hn (by norm_num)
    _ ≤ (∑' y, 6 * (K * C₁ / π) *
          (Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2 / (1 + latNorm (x - y)) ^ 1)) / 2 :=
        div_le_div_of_nonneg_right (Summable.tsum_le_tsum hterm hA hB) (by norm_num)
    _ = 6 * (K * C₁ / π) *
          (∑' y, Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2 / (1 + latNorm (x - y)) ^ 1) / 2 := by
        rw [tsum_mul_left]
    _ ≤ 6 * (K * C₁ / π) * (C * Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ 1) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC' x).2 h6) (by norm_num)
    _ = 3 * (C₁ / π) * C * K * Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) := by ring

/-- (33): `|D_f v(x)| ≤ C K log³(2 + N(x))/(1 + N(x))²`, one `C` for every `J` with (29)'s bound `K`; it uses
(27)'s sharp `C₂/(1 + N)²`. -/
theorem exists_abs_latD_latV_le {g : ℤ × ℤ → ℝ}
    (hL : ∀ z, latLap (fun _ _ => latW₀) g z = if z = 0 then -π else 0)
    (hb : ∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm z))) :
    ∃ C, ∀ (J : ℤ × ℤ → Fin 6 → ℝ) (K : ℝ),
      (∀ y j, |J y j| ≤ K * Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2) →
      ∀ x f, |latD f (latV g J) x| ≤ C * K * Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ 2 := by
  obtain ⟨C₁, C₂, C₃, hC⟩ := exists_abs_latD_le_pow hL hb
  obtain ⟨C, hC'⟩ := exists_tsum_le (k := 2) (by norm_num) le_rfl
  have hC₂ : 0 ≤ C₂ := le_of_not_gt fun h =>
    absurd ((abs_nonneg _).trans (hC 0 0 0 0).2.1) (not_le.mpr (div_neg_of_neg_of_pos h (by positivity)))
  refine ⟨3 * (C₂ / π) * C, fun J K hJb x f => ?_⟩
  have hK := nonneg_of_abs_le_log hJb
  have hs : ∀ (x' : ℤ × ℤ) (j : Fin 6), Summable fun y => J y j * (-g (x' - y) / π - -g (x' - y - ustep j) / π) :=
    fun x' j => summable_abs_iff.mp (summable_latV hL hb hJb x' j)
  have hT : ∀ x' : ℤ × ℤ, Summable fun y => ∑ j, J y j * (-g (x' - y) / π - -g (x' - y - ustep j) / π) :=
    fun x' => summable_sum fun j _ => hs x' j
  have hterm : ∀ y, |∑ j, J y j * (-g (x + ustep f - y) / π - -g (x + ustep f - y - ustep j) / π) -
      ∑ j, J y j * (-g (x - y) / π - -g (x - y - ustep j) / π)| ≤
      6 * (K * C₂ / π) * (Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2 / (1 + latNorm (x - y)) ^ 2) := by
    intro y
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ =>
      abs_term_sub_le hJb (fun z e f' => (hC z e f' 0).2.1) x y f j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hB := (hC' x).1.mul_left (6 * (K * C₂ / π))
  have hA : Summable fun y => |∑ j, J y j * (-g (x + ustep f - y) / π - -g (x + ustep f - y - ustep j) / π) -
      ∑ j, J y j * (-g (x - y) / π - -g (x - y - ustep j) / π)| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm hB
  have hn := norm_tsum_le_tsum_norm
    (f := fun y => ∑ j, J y j * (-g (x + ustep f - y) / π - -g (x + ustep f - y - ustep j) / π) -
      ∑ j, J y j * (-g (x - y) / π - -g (x - y - ustep j) / π)) (by simpa only [Real.norm_eq_abs] using hA)
  simp only [Real.norm_eq_abs] at hn
  have h6 : 0 ≤ 6 * (K * C₂ / π) := by positivity
  unfold latD latV
  rw [← sub_div, ← (hT (x + ustep f)).tsum_sub (hT x), abs_div, abs_two]
  calc |∑' y, (∑ j, J y j * (-g (x + ustep f - y) / π - -g (x + ustep f - y - ustep j) / π) -
          ∑ j, J y j * (-g (x - y) / π - -g (x - y - ustep j) / π))| / 2
      ≤ (∑' y, |∑ j, J y j * (-g (x + ustep f - y) / π - -g (x + ustep f - y - ustep j) / π) -
          ∑ j, J y j * (-g (x - y) / π - -g (x - y - ustep j) / π)|) / 2 :=
        div_le_div_of_nonneg_right hn (by norm_num)
    _ ≤ (∑' y, 6 * (K * C₂ / π) *
          (Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2 / (1 + latNorm (x - y)) ^ 2)) / 2 :=
        div_le_div_of_nonneg_right (Summable.tsum_le_tsum hterm hA hB) (by norm_num)
    _ = 6 * (K * C₂ / π) *
          (∑' y, Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2 / (1 + latNorm (x - y)) ^ 2) / 2 := by
        rw [tsum_mul_left]
    _ ≤ 6 * (K * C₂ / π) * (C * Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ 2) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC' x).2 h6) (by norm_num)
    _ = 3 * (C₂ / π) * C * K * Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) ^ 2 := by ring

end

end FixedSep.LatCorrect
