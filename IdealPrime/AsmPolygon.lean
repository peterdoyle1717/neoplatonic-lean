import FixedSep.ConvexTurn

/-!
# The assembly, packet A3: the convex polygon, non-strict

Parent spec `notes/g1-specs/2026-11-06-idealprime-assembly.md`, A3 (with G1 fix 2): F's packet 4
(`FixedSep/ConvexTurn.lean`) for a closed polygon whose turns lie in `[0, π)` rather than `(0, π)`, as the boundary of
the developed disk turns at a pin of angle sum `π`. Steps `ℓ k e^{iθ k}` with `θ` non-decreasing and `2π` over a
period; (BI) and (WN≤) inside also use each increase below `π`.

* `convex_turn_le`, `left_of_steps`: (CT≤), every vertex on the closed left of every edge line (`orient` is `ℓ k` times
  a sum of terms `≥ 0` then `≤ 0`, total `0`, so every partial sum is `≥ 0`); no strictness is claimed (G1: equality can
  follow a completed excursion);
* `run_ne_zero`, `inj_of_steps`: (BI), vertices with distinct indices mod `n` are distinct: a nonempty run of steps
  whose directions span at most `π` does not close (its `orient` terms are `≥ 0`, so all vanish, and then every
  direction is the first one), and of the two runs between two vertices one spans less than `π`;
* `interior_angle_of_turn_le`, `winding_turns_inside_le`, `winding_turns_outside_le`: (WN≤), winding `2π` strictly
  left of every edge line, `0` strictly right of one;
* `left_of_turns`, `inj_of_turns`: (CT≤) and (BI) for a polygon given by its turns.

(BI) is proved directly rather than by merging runs of zero turns, as the parent spec sketched; the statement is the
same.
-/

set_option autoImplicit false

namespace IdealPrime.AsmPoly

open FixedSep.ConvexTurn
open Complex Finset
open scoped Real

noncomputable section

/-! ## (CT≤) -/

/-- (CT≤) from a vertex: a closed polygon whose steps `ℓ k e^{iθ k}` turn left by `0` or more each time and by `2π`
in all has the vertices `k + m`, `m ≤ n`, on the closed left of the edge line `k → k + 1`. -/
theorem convex_turn_le {n : ℕ} (H : ℕ → ℂ) (ℓ θ : ℕ → ℝ) (hH : ∀ k, H (k + n) = H k) (hℓ : ∀ k, 0 < ℓ k)
    (hstep : ∀ k, H (k + 1) - H k = ℓ k * exp (θ k * I)) (hθ : ∀ k, θ k ≤ θ (k + 1))
    (h2π : ∀ k, θ (k + n) = θ k + 2 * π) (k : ℕ) {m : ℕ} (hmn : m ≤ n) :
    0 ≤ orient (H k) (H (k + 1)) (H (k + m)) := by
  have hmono : Monotone θ := monotone_nat_of_le_succ hθ
  set t : ℕ → ℝ := fun i => ℓ (k + i) * Real.sin (θ (k + i) - θ k) with ht
  have hsum : ∀ p, orient (H k) (H (k + 1)) (H (k + p)) = ℓ k * ∑ i ∈ range p, t i :=
    orient_step_sum H ℓ θ hstep k
  have hS : ∑ i ∈ range n, t i = 0 := by
    have h0 := hsum n
    rw [hH, orient_self_left] at h0
    exact (mul_eq_zero.1 h0.symm).resolve_left (hℓ k).ne'
  have hnn : ∀ i, 0 ≤ θ (k + i) - θ k := fun i => sub_nonneg.2 (hmono (by omega))
  have hle : ∀ i, i < n → θ (k + i) - θ k ≤ 2 * π := by
    intro i hi
    have := hmono (show k + i ≤ k + n by omega)
    rw [h2π] at this
    linarith
  rw [hsum m]
  refine mul_nonneg (hℓ k).le ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  by_cases hA : θ (k + (m - 1)) - θ k ≤ π
  · -- every direction up to `m − 1` is within `π` of the first: every term is at least `0`
    refine sum_nonneg fun i hi => ?_
    have hi' : i ≤ m - 1 := by simp only [mem_range] at hi; omega
    have hle' : θ (k + i) ≤ θ (k + (m - 1)) := hmono (by omega)
    exact mul_nonneg (hℓ _).le (Real.sin_nonneg_of_nonneg_of_le_pi (hnn i) (by linarith))
  · -- step `m − 1` turns by more than `π`: every later term is at most `0`
    rw [not_le] at hA
    have hneg : ∀ i ∈ Ico m n, t i ≤ 0 := by
      intro i hi
      simp only [mem_Ico] at hi
      have hgt : θ (k + (m - 1)) ≤ θ (k + i) := hmono (by omega)
      have hs : 0 ≤ Real.sin (θ (k + i) - θ k - π) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hle i hi.2])
      rw [Real.sin_sub_pi] at hs
      exact mul_nonpos_of_nonneg_of_nonpos (hℓ _).le (by linarith)
    have hsplit := sum_range_add_sum_Ico t hmn
    rw [hS] at hsplit
    have : ∑ i ∈ Ico m n, t i ≤ 0 := sum_nonpos hneg
    linarith

/-- (CT≤): every vertex lies on the closed left of every edge line. -/
theorem left_of_steps {n : ℕ} (H : ℕ → ℂ) (ℓ θ : ℕ → ℝ) (hH : ∀ k, H (k + n) = H k)
    (hℓ : ∀ k, 0 < ℓ k) (hstep : ∀ k, H (k + 1) - H k = ℓ k * exp (θ k * I))
    (hθ : ∀ k, θ k ≤ θ (k + 1)) (h2π : ∀ k, θ (k + n) = θ k + 2 * π)
    (k j : ℕ) : 0 ≤ orient (H k) (H (k + 1)) (H j) := by
  have hn : n ≠ 0 := by
    rintro rfl
    have := h2π 0
    rw [add_zero] at this
    linarith [Real.pi_pos]
  have hm : H j = H (k + (j + n * k - k) % n) := by
    rw [← periodic_mul H hH j k]
    conv_lhs => rw [show j + n * k = k + (j + n * k - k) % n + n * ((j + n * k - k) / n) by
      have := Nat.mod_add_div (j + n * k - k) n
      have : k ≤ j + n * k := le_add_left (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hn))
      omega]
    rw [periodic_mul H hH]
  rw [hm]
  exact convex_turn_le H ℓ θ hH hℓ hstep hθ h2π k (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)).le

/-! ## (BI) -/

/-- A nonempty run of steps whose directions span at most `π`, each turn less than `π`, does not close up. -/
theorem run_ne_zero (H : ℕ → ℂ) (ℓ θ : ℕ → ℝ) (hℓ : ∀ k, 0 < ℓ k)
    (hstep : ∀ k, H (k + 1) - H k = ℓ k * exp (θ k * I)) (hθ : ∀ k, θ k ≤ θ (k + 1))
    (hπ : ∀ k, θ (k + 1) < θ k + π) {a m : ℕ} (hm : 0 < m) (hspan : θ (a + (m - 1)) - θ a ≤ π) :
    H (a + m) ≠ H a := by
  intro e
  have hmono : Monotone θ := monotone_nat_of_le_succ hθ
  set t : ℕ → ℝ := fun i => ℓ (a + i) * Real.sin (θ (a + i) - θ a) with ht
  have ht0 : ∀ i ∈ range m, 0 ≤ t i := by
    intro i hi
    have hi' : i ≤ m - 1 := by simp only [mem_range] at hi; omega
    have hle' : θ (a + i) ≤ θ (a + (m - 1)) := hmono (by omega)
    exact mul_nonneg (hℓ _).le
      (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 (hmono (by omega))) (by linarith))
  have hsum := orient_step_sum H ℓ θ hstep a m
  rw [e, orient_self_left] at hsum
  have hz : ∑ i ∈ range m, t i = 0 :=
    ((mul_eq_zero.1 hsum.symm).resolve_left (hℓ a).ne')
  have hall := (sum_eq_zero_iff_of_nonneg ht0).1 hz
  -- every direction in the run is the first one
  have hdir : ∀ i, i < m → θ (a + i) = θ a := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hprev := ih (by omega)
      have hti := hall (i + 1) (mem_range.2 hi)
      have hs : Real.sin (θ (a + (i + 1)) - θ a) = 0 :=
        (mul_eq_zero.1 hti).resolve_left (hℓ _).ne'
      have h1 : θ (a + (i + 1)) < θ a + π := by
        have := hπ (a + i)
        rw [hprev, show a + i + 1 = a + (i + 1) by ring] at this
        exact this
      have h0 : θ a ≤ θ (a + (i + 1)) := hmono (by omega)
      have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith)).1 hs
      linarith
  -- so the run is a positive multiple of one direction
  have htel : H (a + m) - H a = ∑ i ∈ range m, (H (a + (i + 1)) - H (a + i)) := by
    rw [sum_range_sub (fun i => H (a + i)) m]
    simp
  have hcol : H (a + m) - H a = ((∑ i ∈ range m, ℓ (a + i) : ℝ) : ℂ) * exp (θ a * I) := by
    rw [htel, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [← add_assoc, hstep, hdir i (mem_range.1 hi)]
  have hpos : 0 < ∑ i ∈ range m, ℓ (a + i) := sum_pos (fun i _ => hℓ _) ⟨0, mem_range.2 hm⟩
  rw [e, sub_self] at hcol
  exact mul_ne_zero (by exact_mod_cast hpos.ne') (Complex.exp_ne_zero _) hcol.symm

/-- (BI): vertices `d` steps apart, `0 < d < n`, are distinct. -/
theorem inj_of_steps {n : ℕ} (H : ℕ → ℂ) (ℓ θ : ℕ → ℝ) (hH : ∀ k, H (k + n) = H k)
    (hℓ : ∀ k, 0 < ℓ k) (hstep : ∀ k, H (k + 1) - H k = ℓ k * exp (θ k * I))
    (hθ : ∀ k, θ k ≤ θ (k + 1)) (hπ : ∀ k, θ (k + 1) < θ k + π) (h2π : ∀ k, θ (k + n) = θ k + 2 * π)
    (k : ℕ) {d : ℕ} (hd0 : 0 < d) (hdn : d < n) : H (k + d) ≠ H k := by
  have hmono : Monotone θ := monotone_nat_of_le_succ hθ
  by_cases hA : θ (k + (d - 1)) - θ k ≤ π
  · exact run_ne_zero H ℓ θ hℓ hstep hθ hπ hd0 hA
  · -- the other run, from `k + d` around to `k + n`, spans less than `π`
    rw [not_le] at hA
    intro e
    have hB : θ (k + d + (n - d - 1)) - θ (k + d) ≤ π := by
      have h1 : θ (k + d + (n - d - 1)) ≤ θ (k + n) := hmono (by omega)
      have h2 : θ (k + (d - 1)) ≤ θ (k + d) := hmono (by omega)
      rw [h2π] at h1
      linarith
    apply run_ne_zero H ℓ θ hℓ hstep hθ hπ (a := k + d) (m := n - d) (by omega) hB
    rw [show k + d + (n - d) = k + n by omega, hH, e]

/-! ## (WN≤) -/

/-- The interior angle at a vertex of a polygon given by its turns is `π` minus the turn there, for a turn in
`[0, π)`. -/
theorem interior_angle_of_turn_le {a b c : ℂ} {r τ : ℝ} (hr : 0 < r) (hτ0 : 0 ≤ τ) (hτπ : τ < π) (hab : b ≠ a)
    (h : c - b = r * exp (τ * I) * (b - a)) : arg ((a - b) / (c - b)) = π - τ := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e : (a - b) / (c - b) = ((1 / r : ℝ) : ℂ) * exp ((π - τ : ℝ) * I) := by
    rw [h, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
    have := Complex.exp_ne_zero (τ * I)
    push_cast
    field_simp
    ring
  rw [e]
  exact arg_ofReal_mul_exp (by positivity) (by linarith [Real.pi_pos]) (by linarith)

/-- (WN≤) inside, for a closed polygon given by its turns in `[0, π)`: a point strictly left of every edge winds
`2π`. -/
theorem winding_turns_inside_le {n : ℕ} (H : ℕ → ℂ) (r τ : ℕ → ℝ) (hH : ∀ k, H (k + n) = H k)
    (hr : ∀ k, 0 < r k) (hturn : ∀ k, H (k + 2) - H (k + 1) = r k * exp (τ k * I) * (H (k + 1) - H k))
    (hτ0 : ∀ k, 0 ≤ τ k) (hτπ : ∀ k, τ k < π) (hτs : ∑ k ∈ range n, τ k = 2 * π) {y : ℂ}
    (hy : ∀ k, 0 < orient (H k) (H (k + 1)) y) :
    ∑ k ∈ range n, arg ((H (k + 1) - y) / (H k - y)) = 2 * π := by
  have hne : ∀ k, H (k + 1) ≠ H k := fun k e => by
    have := hy k
    rw [e, orient_same] at this
    exact lt_irrefl _ this
  have hI : ∀ k, arg ((H k - H (k + 1)) / (H (k + 2) - H (k + 1))) = π - τ k := fun k =>
    interior_angle_of_turn_le (hr k) (hτ0 k) (hτπ k) (hne k) (hturn k)
  refine winding_inside H hH (fun k => by rw [hI]; linarith [hτπ k]) ?_ hy
  rw [sum_congr rfl fun k _ => hI k, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hτs]
  ring

/-- (CT≤) for a closed polygon given by its turns, each at least `0`, the first step nonzero. -/
theorem left_of_turns {n : ℕ} (H : ℕ → ℂ) (r τ : ℕ → ℝ) (hH : ∀ k, H (k + n) = H k) (h01 : H 1 ≠ H 0)
    (hr : ∀ k, 0 < r k) (hturn : ∀ k, H (k + 2) - H (k + 1) = r k * exp (τ k * I) * (H (k + 1) - H k))
    (hτ0 : ∀ k, 0 ≤ τ k) (hτn : ∀ k, τ (k + n) = τ k)
    (hτs : ∑ k ∈ range n, τ k = 2 * π) (k j : ℕ) : 0 ≤ orient (H k) (H (k + 1)) (H j) := by
  obtain ⟨ℓ, θ, hℓ, hstep, hθ, h2π⟩ := steps_of_turns H r τ h01 hr hturn hτn hτs
  exact left_of_steps H ℓ θ hH hℓ hstep (fun k => by rw [hθ]; linarith [hτ0 k]) h2π k j

/-- (BI) for a closed polygon given by its turns in `[0, π)`, the first step nonzero: vertices `d` steps apart,
`0 < d < n`, are distinct. -/
theorem inj_of_turns {n : ℕ} (H : ℕ → ℂ) (r τ : ℕ → ℝ) (hH : ∀ k, H (k + n) = H k) (h01 : H 1 ≠ H 0)
    (hr : ∀ k, 0 < r k) (hturn : ∀ k, H (k + 2) - H (k + 1) = r k * exp (τ k * I) * (H (k + 1) - H k))
    (hτ0 : ∀ k, 0 ≤ τ k) (hτπ : ∀ k, τ k < π) (hτn : ∀ k, τ (k + n) = τ k)
    (hτs : ∑ k ∈ range n, τ k = 2 * π) (k : ℕ) {d : ℕ} (hd0 : 0 < d) (hdn : d < n) : H (k + d) ≠ H k := by
  obtain ⟨ℓ, θ, hℓ, hstep, hθ, h2π⟩ := steps_of_turns H r τ h01 hr hturn hτn hτs
  exact inj_of_steps H ℓ θ hH hℓ hstep (fun k => by rw [hθ]; linarith [hτ0 k])
    (fun k => by rw [hθ]; linarith [hτπ k]) h2π k hd0 hdn

/-- (WN≤) outside, for a closed polygon given by its turns, each at least `0`: a point strictly right of an edge line winds
`0`. -/
theorem winding_turns_outside_le {n : ℕ} (H : ℕ → ℂ) (r τ : ℕ → ℝ) (hH : ∀ k, H (k + n) = H k)
    (hr : ∀ k, 0 < r k) (hturn : ∀ k, H (k + 2) - H (k + 1) = r k * exp (τ k * I) * (H (k + 1) - H k))
    (hτ0 : ∀ k, 0 ≤ τ k) (hτn : ∀ k, τ (k + n) = τ k)
    (hτs : ∑ k ∈ range n, τ k = 2 * π) {y : ℂ} {k₀ : ℕ} (hy : orient (H k₀) (H (k₀ + 1)) y < 0) :
    ∑ k ∈ range n, arg ((H (k + 1) - y) / (H k - y)) = 0 := by
  have h0 : H (k₀ + 1) ≠ H k₀ := fun e => by
    rw [e, orient_same] at hy
    exact lt_irrefl _ hy
  have h01 := step_ne_zero_of_turns H r τ hr hturn h0 0
  exact winding_outside H hH (left_of_turns H r τ hH h01 hr hturn hτ0 hτn hτs k₀) hy

end

end IdealPrime.AsmPoly
