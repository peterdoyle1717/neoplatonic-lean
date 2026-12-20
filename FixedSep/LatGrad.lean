import FixedSep.LatTail

/-!
# E1b part 4, packet 12: the gradient bound and Liouville

Step 6's (G) and (L), as `notes/e1-trial/E1B4-PLAN.md` §1–2 sets them out, for a constant weight `c > 0`: the plan
takes `c = w₀ = 2/√3`, and the proofs use nothing about `c` but its sign. `latLap (fun _ _ => c)` commutes with
translation (`latLap_const_comp_add`), so first differences of a harmonic function are harmonic (`latLap_const_sub`).

(G), `|v(x + e_j) − v(x)| ≤ 23300 (b − a)/R` for `v` harmonic where `N(y − x) < R`, `R ≥ 1`, with values in `[a, b]`
where `N(y − x) ≤ R` (`abs_sub_le_osc`). For `R ≥ 16`, with `m = ⌊R/8⌋`: packet 9's mean value inequality
(`sq_le_meanValue`) for `D_e v` on `D(x, 2m)`; packet 11's `mul_sum_sq_le_discEnergy`, the sum of `(D_e v)²` over
`D(x, 2m)` against the energy on `D(x, 2m + 1)`; packet 8's Caccioppoli inequality (`discEnergy_le`) from `2m + 1` to
`R` about the midpoint of `[a, b]`. The arithmetic is `abs_le_of_meanValue_arith`:
`C_G² = (4/3 + 20736) · 16² · 24 (33/16)² ≤ 23300²`. For `R < 16`, `|D_e v(x)| ≤ b − a`.

(L), a function harmonic on `ℤ²` with `|h(y)| ≤ A + B log(2 + N(y))`, `B ≥ 0`, is constant (`eq_of_harmonic_le_log`):
(G) on `D(x, R)` bounds `|D_e h(x)|` by `46600 (A + B log(2 + N(x) + R))/R`, which tends to `0` as `R → ∞`, and steps
along `e_0` and `e_1` reach every point.
-/

set_option autoImplicit false

namespace FixedSep.LatGrad

noncomputable section

open FixedSep Seam LatLift AvgOp LatGreen LatDisc LatHolder LatTranslate LatTail Fin.NatCast
open Filter Topology
open scoped Real

/-- `latLap` at a constant weight commutes with translation. -/
theorem latLap_const_comp_add (c : ℝ) (v : ℤ × ℤ → ℝ) (e z : ℤ × ℤ) :
    latLap (fun _ _ => c) (fun y => v (y + e)) z = latLap (fun _ _ => c) v (z + e) := by
  simp only [latLap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_right_comm]

/-- The first difference along `e` of `v` has as `latLap` the first difference of `latLap v`. -/
theorem latLap_const_sub (c : ℝ) (v : ℤ × ℤ → ℝ) (e z : ℤ × ℤ) :
    latLap (fun _ _ => c) (fun y => v (y + e) - v y) z =
      latLap (fun _ _ => c) v (z + e) - latLap (fun _ _ => c) v z := by
  simp only [latLap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_right_comm]
  ring

/-- The arithmetic of (G): `C_G² = (4/3 + 20736) · 16² · 24 (33/16)² ≤ 23300²`. -/
theorem abs_le_of_meanValue_arith {r M P D S T δ : ℝ} (hr : 16 ≤ r) (hM : r ≤ 16 * M) (hP : r ≤ 2 * P)
    (hδ : 0 ≤ δ) (hD : D ^ 2 ≤ (4 / 3 + 20736) / M ^ 2 * S) (hS : S ≤ 24 / P ^ 2 * T)
    (hT : T ≤ (2 * r + 1) ^ 2 * (δ / 2) ^ 2) : |D| ≤ 23300 * δ / r := by
  have hr0 : 0 < r := by linarith
  have hM0 : 0 < M := by linarith
  have hP0 : 0 < P := by linarith
  have h1 : D ^ 2 ≤ (4 / 3 + 20736) / M ^ 2 * (24 / P ^ 2 * ((2 * r + 1) ^ 2 * (δ / 2) ^ 2)) :=
    hD.trans (mul_le_mul_of_nonneg_left (hS.trans (mul_le_mul_of_nonneg_left hT (by positivity))) (by positivity))
  have h2 : (4 / 3 + 20736) / M ^ 2 * (24 / P ^ 2 * ((2 * r + 1) ^ 2 * (δ / 2) ^ 2)) =
      6 * (4 / 3 + 20736) * ((2 * r + 1) ^ 2 * δ ^ 2) / (M ^ 2 * P ^ 2) := by
    field_simp
    ring
  have h33 : (2 * r + 1) ^ 2 ≤ (33 * r / 16) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hMP : r ^ 4 / 1024 ≤ M ^ 2 * P ^ 2 := by
    have h4 : r * r ≤ 16 * M * (2 * P) := mul_le_mul hM hP hr0.le (by positivity)
    have h5 : (r * r) ^ 2 ≤ (16 * M * (2 * P)) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    calc r ^ 4 / 1024 = (r * r) ^ 2 / 1024 := by ring
      _ ≤ (16 * M * (2 * P)) ^ 2 / 1024 := by gcongr
      _ = M ^ 2 * P ^ 2 := by ring
  have h3 : 6 * (4 / 3 + 20736) * ((2 * r + 1) ^ 2 * δ ^ 2) / (M ^ 2 * P ^ 2) ≤
      6 * (4 / 3 + 20736) * ((33 * r / 16) ^ 2 * δ ^ 2) / (r ^ 4 / 1024) :=
    div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h33 (sq_nonneg δ)) (by norm_num)) (by positivity) hMP
  have h6 : 6 * (4 / 3 + 20736) * ((33 * r / 16) ^ 2 * δ ^ 2) / (r ^ 4 / 1024) =
      26136 * (4 / 3 + 20736) * δ ^ 2 / r ^ 2 := by
    field_simp
    ring
  have h7 : 26136 * (4 / 3 + 20736) * δ ^ 2 / r ^ 2 ≤ (23300 * δ / r) ^ 2 := by
    rw [div_pow, mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg δ)) (sq_nonneg r)
  exact abs_le_of_sq_le_sq (h1.trans (h2 ▸ h3.trans (h6 ▸ h7))) (by positivity)

/-- (G): if `v` is harmonic for a constant weight `c > 0` where `N(y − x) < R`, `R ≥ 1`, and takes values in `[a, b]`
where `N(y − x) ≤ R`, then `|v(x + e_j) − v(x)| ≤ 23300 (b − a)/R`. -/
theorem abs_sub_le_osc {c : ℝ} (hc : 0 < c) {v : ℤ × ℤ → ℝ} {x : ℤ × ℤ} {R : ℕ} (hR : 1 ≤ R)
    (hv : ∀ y, latNorm (y - x) < R → latLap (fun _ _ => c) v y = 0) {a b : ℝ}
    (hab : ∀ y, latNorm (y - x) ≤ R → a ≤ v y ∧ v y ≤ b) (j : Fin 6) :
    |v (x + ustep j) - v x| ≤ 23300 * (b - a) / R := by
  have hx := hab x (by rw [sub_self, latNorm_zero]; omega)
  have hxj := hab (x + ustep j) (by rw [add_sub_cancel_left, latNorm_ustep]; exact hR)
  have hba : 0 ≤ b - a := by linarith [hx.1, hx.2]
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  by_cases h16 : R < 16
  · have h1 : |v (x + ustep j) - v x| ≤ b - a := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hxj.1, hxj.2]
    have hR15 : (R : ℝ) ≤ 15 := by exact_mod_cast (by omega : R ≤ 15)
    calc |v (x + ustep j) - v x| ≤ b - a := h1
      _ ≤ 23300 * (b - a) / R := by
        rw [le_div_iff₀ hRpos]
        nlinarith
  · obtain ⟨m, hm⟩ : ∃ m, m = R / 8 := ⟨_, rfl⟩
    have hm2 : 2 ≤ m := by omega
    have h2m : 2 * m + 1 < R := by omega
    have h16m : R ≤ 16 * m := by omega
    have hmid : R + 4 * m + 2 ≤ 2 * R := by omega
    have hsymm : ∀ (y : ℤ × ℤ) (k : Fin 6), (fun (_ : ℤ × ℤ) (_ : Fin 6) => c) (y + ustep k) (k + 3) =
        (fun (_ : ℤ × ℤ) (_ : Fin 6) => c) y k := fun _ _ => rfl
    have hu : ∀ y, latNorm (y - x) < 2 * m →
        latLap (fun _ _ => c) (fun y => v (y + ustep j) - v y) y = 0 := by
      intro y hy
      have hy1 := (latNorm_sub_add_ustep x y j).1
      rw [latLap_const_sub, hv y (by omega), hv (y + ustep j) (by omega), sub_zero]
    have hmv := sq_le_meanValue (w := fun _ _ => c) (u := fun y => v (y + ustep j) - v y) (x := x) hm2 hc hsymm
      (fun _ _ _ => ⟨le_rfl, le_rfl⟩) hu (y := x) (by rw [sub_self, latNorm_zero]; omega)
    beta_reduce at hmv
    rw [div_self hc.ne', mul_one] at hmv
    have hE := mul_sum_sq_le_discEnergy (w := fun _ _ => c) v (x := x) (r := 2 * m) (ρ := 2 * m + 1) le_rfl hc
      (fun _ _ _ => le_rfl) j
    have hC := discEnergy_le (w := fun _ _ => c) (u := v) (x := x) h2m hsymm (fun _ _ _ => ⟨hc.le, le_rfl⟩) hv
      ((a + b) / 2)
    have hPcast : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
    rw [hPcast] at hC
    have hS : ∑ z ∈ latBall x (2 * m), (v (z + ustep j) - v z) ^ 2 ≤
        24 / ((R : ℝ) - (2 * (m : ℝ) + 1)) ^ 2 * ∑ y ∈ latLayer x (2 * m + 1) R, (v y - (a + b) / 2) ^ 2 := by
      have h := hE.trans hC
      rw [show 24 * c / ((R : ℝ) - (2 * (m : ℝ) + 1)) ^ 2 = c * (24 / ((R : ℝ) - (2 * (m : ℝ) + 1)) ^ 2)
        by ring, mul_assoc] at h
      exact le_of_mul_le_mul_left h hc
    have hT : ∑ y ∈ latLayer x (2 * m + 1) R, (v y - (a + b) / 2) ^ 2 ≤ (2 * (R : ℝ) + 1) ^ 2 * ((b - a) / 2) ^ 2 := by
      have hterm : ∀ y ∈ latLayer x (2 * m + 1) R, (v y - (a + b) / 2) ^ 2 ≤ ((b - a) / 2) ^ 2 := by
        intro y hy
        have hy' := hab y (mem_latLayer.1 hy).2
        exact sq_le_sq' (by linarith [hy'.1]) (by linarith [hy'.2])
      have hcard : ((latLayer x (2 * m + 1) R).card : ℝ) ≤ (2 * (R : ℝ) + 1) ^ 2 := by
        have h1 : (latLayer x (2 * m + 1) R).card ≤ (latBall x R).card := by
          unfold latLayer; exact Finset.card_filter_le _ _
        have h2 : ((latLayer x (2 * m + 1) R).card : ℝ) ≤ ((2 * R + 1) ^ 2 : ℕ) := by
          exact_mod_cast h1.trans (card_latBall_le x R)
        simpa using h2
      calc ∑ y ∈ latLayer x (2 * m + 1) R, (v y - (a + b) / 2) ^ 2
          ≤ (latLayer x (2 * m + 1) R).card • ((b - a) / 2) ^ 2 := Finset.sum_le_card_nsmul _ _ _ hterm
        _ = ((latLayer x (2 * m + 1) R).card : ℝ) * ((b - a) / 2) ^ 2 := nsmul_eq_mul _ _
        _ ≤ (2 * (R : ℝ) + 1) ^ 2 * ((b - a) / 2) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    have hrM : (R : ℝ) ≤ 16 * m := by exact_mod_cast h16m
    have hrP : (R : ℝ) ≤ 2 * ((R : ℝ) - (2 * (m : ℝ) + 1)) := by
      have : (R : ℝ) + 4 * m + 2 ≤ 2 * R := by exact_mod_cast hmid
      linarith
    have hr16 : (16 : ℝ) ≤ R := by exact_mod_cast (by omega : 16 ≤ R)
    exact abs_le_of_meanValue_arith hr16 hrM hrP hba hmv hS hT

/-- (L): a function harmonic on all of `ℤ²` for a constant weight `c > 0`, with `|h(y)| ≤ A + B log(2 + N(y))` and
`B ≥ 0`, is constant. -/
theorem eq_of_harmonic_le_log {c : ℝ} (hc : 0 < c) {h : ℤ × ℤ → ℝ} (hh : ∀ y, latLap (fun _ _ => c) h y = 0)
    {A B : ℝ} (hB : 0 ≤ B) (hbd : ∀ y, |h y| ≤ A + B * Real.log (2 + latNorm y)) (y : ℤ × ℤ) :
    h y = h 0 := by
  have hstep : ∀ (x : ℤ × ℤ) (j : Fin 6), h (x + ustep j) = h x := by
    intro x j
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = latNorm x := ⟨_, rfl⟩
    have hbound : ∀ R : ℕ, 1 ≤ R →
        |h (x + ustep j) - h x| ≤ 23300 * (2 * (A + B * Real.log (2 + N + R))) / R := by
      intro R hR
      have hab : ∀ y, latNorm (y - x) ≤ R →
          -(A + B * Real.log (2 + N + R)) ≤ h y ∧ h y ≤ A + B * Real.log (2 + N + R) := by
        intro y hy
        have hy1 : (latNorm y : ℝ) ≤ N + R := by
          have h1 := latNorm_add_le (y - x) x
          rw [sub_add_cancel] at h1
          have h2 : latNorm y ≤ latNorm x + R := by omega
          rw [hN]; exact_mod_cast h2
        have hlog : Real.log (2 + latNorm y) ≤ Real.log (2 + N + R) :=
          Real.log_le_log (by positivity) (by linarith)
        have h3 := hbd y
        have hB' : B * Real.log (2 + latNorm y) ≤ B * Real.log (2 + N + R) := mul_le_mul_of_nonneg_left hlog hB
        constructor
        · linarith [neg_abs_le (h y)]
        · linarith [le_abs_self (h y)]
      have h4 := abs_sub_le_osc hc hR (fun z _ => hh z) hab j
      convert h4 using 2
      ring
    have htend : Tendsto (fun R : ℕ => 23300 * (2 * (A + B * Real.log (2 + N + R))) / (R : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℕ => (1 : ℝ) / R) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
      have h2 : Tendsto (fun R : ℕ => Real.log (2 + N + R) / R) atTop (𝓝 0) := by
        have hg := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-(2 + N)) 1 one_ne_zero).comp
          (tendsto_atTop_add_const_left atTop (2 + N) tendsto_natCast_atTop_atTop)
        refine hg.congr fun R => ?_
        simp only [Function.comp, pow_one]
        congr 1
        ring
      have h3 := (h1.const_mul (46600 * A)).add (h2.const_mul (46600 * B))
      rw [mul_zero, mul_zero, add_zero] at h3
      refine h3.congr fun R => ?_
      ring
    have h5 := ge_of_tendsto htend (eventually_atTop.2 ⟨1, hbound⟩)
    have h6 : |h (x + ustep j) - h x| = 0 := le_antisymm h5 (abs_nonneg _)
    linarith [abs_eq_zero.1 h6]
  have hz : ∀ e : ℤ × ℤ, (∀ x, h (x + e) = h x) → ∀ (n : ℤ) (x : ℤ × ℤ), h (x + n • e) = h x := by
    intro e he n
    induction n with
    | zero => intro x; simp
    | succ k ih => intro x; rw [add_smul, one_smul, ← add_assoc, he, ih]
    | pred k ih =>
      intro x
      have h1 := he (x + (-(k : ℤ) - 1) • e)
      have h2 : x + (-(k : ℤ) - 1) • e + e = x + (-(k : ℤ)) • e := by
        rw [add_assoc]; congr 1; rw [sub_smul, one_smul, sub_add_cancel]
      rw [h2, ih] at h1
      exact h1.symm
  have hy : y = (0 : ℤ × ℤ) + y.1 • ustep 0 + y.2 • ustep 1 := by
    ext <;> simp [ustep]
  rw [hy, hz (ustep 1) (fun x => hstep x 1) y.2, hz (ustep 0) (fun x => hstep x 0) y.1]

end

end FixedSep.LatGrad
