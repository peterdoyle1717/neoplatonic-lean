import FixedSep.Discrete

/-!
# E1b, packet 1: the triangle potential

The triangle potential `Λ(t) = −∫₀ᵗ log (2 sin s) ds` (`triPot`) and nw102's face energy: for a row `x` on a face's
three corners, `e_T(x)` is the maximum over the angle triples `β` (nonnegative, summing to `π`) of
`Σ Λ(β_i) − β · x`. The maximum is attained at the extended angles `α = potAngle x` (`potObj_le_potE`): the angles of
the triangle whose side opposite corner `i` is `e^{x_j + x_k}`, in `CornerRow.labAngle`'s shape, which `triAngle`'s
clamping makes `π` at the corner opposite a side at least the sum of the other two and `0` at the other corners. Hence
`e_T` has derivative `−α(x) · v` along every line (`hasDerivAt_potE`), is continuous, satisfies `−π x_m ≤ e_T(x)` at
every corner `m` and `e_T(x) ≤ C − π min x`, drops by `π c` under `x ↦ x + c`, and is invariant under permuting the
corners. The extended angles sum to `π`, satisfy the sine law (`sin α_i e^{x_i}` is the same at every corner) and are
ordered opposite to `x`; the angle at a corner of largest `x` is at most `π/3`, with equality only for a constant row.

The proof of the maximum is not nw102's; the statement is. An interior maximizer satisfies the sine law by
stationarity along `e_i − e_j`, so it is the triangle's angles; on an edge of the simplex the objective is affine
(`Λ(π − t) = −Λ(t)`), so a vertex does as well; and a maximizing vertex forces the side opposite it to dominate, by the
mean value theorem along the path `(π − s, t s, u s)` (`potVertex_gain`). No concavity, uniqueness of the maximizer
or expansion of `Λ` at `0` is used.

The math desk's note 1 on E1c's plan (its `e` is E1c's error, not the face energy here): E1c's departures from
fixed-base §4 make the cones' share of `e` `O(K^{−1/4} log³K)`, not the proof's `K^{−1/2} log³K`, so the Lean proof
gives `e → 0`, not the proof's rate.

* `triPot`, `continuous_triPot`, `triPot_zero`, `triPot_pi`, `triPot_pi_sub`, `hasDerivAt_triPot`: the potential;
* `triAngle_eq_pi`, `triAngle_eq_zero_right`, `triAngle_eq_zero_left`, `triAngle_add_add_of_pos`,
  `sin_triAngle_of_pos`, `triAngle_le_triAngle`, `triAngle_sin`: triangles with positive sides, degenerate ones
  included;
* `potSide`, `potAngle`, `sum_potAngle`, `sin_potAngle_mul_exp_eq`, `potAngle_le_potAngle`,
  `potAngle_le_pi_div_three`, `potAngle_lt_pi_div_three`, `pi_div_three_le_potAngle`, `pi_div_three_lt_potAngle`,
  `potAngle_comp_perm`, `potAngle_add_const`, `continuous_potAngle`: the extended angles;
* `angleSimplex`, `potObj`, `potE`, `potVertex`, `potObj_le_potE`: the face energy as a maximum;
* `potE_sub_bounds`, `hasDerivAt_potE`, `continuous_potE`, `neg_pi_mul_le_potE`, `exists_potE_le`, `potE_add_const`,
  `potE_comp_perm`: its derivative, bounds and symmetries.
-/

set_option autoImplicit false

namespace FixedSep.TriPot

open Real Filter Topology

noncomputable section

/-! ## The triangle potential -/

/-- The triangle potential `Λ(t) = −∫₀ᵗ log (2 sin s) ds`, written `−(t log 2 + ∫₀ᵗ log sin)`. -/
def triPot (t : ℝ) : ℝ := -(t * Real.log 2 + ∫ s in (0 : ℝ)..t, Real.log (Real.sin s))

theorem intervalIntegrable_logSin (a b : ℝ) :
    IntervalIntegrable (fun s => Real.log (Real.sin s)) MeasureTheory.volume a b :=
  intervalIntegrable_log_sin

theorem continuous_triPot : Continuous triPot := by
  have h := intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_logSin a b) 0
  exact ((continuous_id.mul continuous_const).add h).neg

theorem triPot_zero : triPot 0 = 0 := by simp [triPot]

theorem triPot_pi : triPot π = 0 := by
  rw [triPot, integral_log_sin_zero_pi]
  ring

theorem triPot_pi_sub (t : ℝ) : triPot (π - t) = -triPot t := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_logSin 0 (π - t))
    (intervalIntegrable_logSin (π - t) π)
  have hsub : ∫ s in (π - t)..π, Real.log (Real.sin s) = ∫ s in (0 : ℝ)..t, Real.log (Real.sin s) := by
    have := intervalIntegral.integral_comp_sub_left (fun s => Real.log (Real.sin s)) (a := 0) (b := t) π
    simp only [Real.sin_pi_sub, sub_zero] at this
    exact this.symm
  rw [hsub, integral_log_sin_zero_pi] at hadd
  unfold triPot
  linear_combination (-1 : ℝ) * hadd

theorem hasDerivAt_triPot {t : ℝ} (h0 : 0 < t) (hπ : t < π) :
    HasDerivAt triPot (-(Real.log 2 + Real.log (Real.sin t))) t := by
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hc : ContinuousAt (fun s => Real.log (Real.sin s)) t :=
    (Real.continuousAt_log hs.ne').comp Real.continuous_sin.continuousAt
  have hmeas : StronglyMeasurableAtFilter (fun s => Real.log (Real.sin s)) (𝓝 t) :=
    (Real.measurable_log.comp Real.measurable_sin).aestronglyMeasurable.stronglyMeasurableAtFilter
  have hI := intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_logSin 0 t) hmeas hc
  have := (((hasDerivAt_id t).mul_const (Real.log 2)).add hI).neg
  convert this using 1
  ring

/-! ## Triangles with positive sides, degenerate ones included -/

theorem triAngle_eq_pi {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (h : b + c ≤ a) : triAngle a b c = π := by
  unfold triAngle
  apply Real.arccos_of_le_neg_one
  have hbc : 0 < 2 * b * c := by positivity
  rw [div_le_iff₀ hbc]
  nlinarith

/-- The angle opposite `a` vanishes when `c ≥ a + b`. -/
theorem triAngle_eq_zero_right {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (h : a + b ≤ c) :
    triAngle a b c = 0 := by
  unfold triAngle
  apply Real.arccos_of_one_le
  have hbc : 0 < 2 * b * c := by positivity
  rw [le_div_iff₀ hbc]
  nlinarith

/-- The angle opposite `a` vanishes when `b ≥ a + c`. -/
theorem triAngle_eq_zero_left {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (h : a + c ≤ b) :
    triAngle a b c = 0 := by
  unfold triAngle
  apply Real.arccos_of_one_le
  have hbc : 0 < 2 * b * c := by positivity
  rw [le_div_iff₀ hbc]
  nlinarith

theorem triAngle_comm (a b c : ℝ) : triAngle a b c = triAngle a c b := by
  unfold triAngle
  congr 1
  ring_nf

/-- The three angles of a triangle with positive sides sum to `π`, degenerate triangles included. -/
theorem triAngle_add_add_of_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    triAngle a b c + triAngle b c a + triAngle c a b = π := by
  by_cases h : TriStrict a b c
  · exact triAngle_add_add h
  · have h' : b + c ≤ a ∨ c + a ≤ b ∨ a + b ≤ c := by
      by_contra hn
      push Not at hn
      exact h ⟨ha, hb, hc, hn.1, hn.2.1, hn.2.2⟩
    rcases h' with h1 | h1 | h1
    · rw [triAngle_eq_pi hb hc h1, triAngle_eq_zero_right hb.le hc ha (by linarith),
        triAngle_eq_zero_left hc.le ha hb (by linarith)]
      ring
    · rw [triAngle_eq_pi (a := b) hc ha h1, triAngle_eq_zero_left ha.le hb hc (by linarith),
        triAngle_eq_zero_right hc.le ha hb (by linarith)]
      ring
    · rw [triAngle_eq_pi (a := c) ha hb h1, triAngle_eq_zero_right ha.le hb hc (by linarith),
        triAngle_eq_zero_left hb.le hc ha (by linarith)]
      ring

/-- The sine of an angle of a triangle with positive sides, degenerate triangles included (`√` of a negative
number is `0`). -/
theorem sin_triAngle_of_pos {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Real.sin (triAngle a b c) = heronK a b c / (2 * b * c) := by
  have hbc : 0 < 2 * b * c := by positivity
  rw [triAngle, Real.sin_arccos, heronK]
  have : 1 - ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)) ^ 2 =
      (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) / (2 * b * c) ^ 2 := by
    field_simp
    ring
  rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hbc.le]

/-- The larger side faces the larger angle, degenerate triangles included. -/
theorem triAngle_le_triAngle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : b ≤ a) :
    triAngle b c a ≤ triAngle a b c := by
  by_cases hc' : c ≤ a + b
  · unfold triAngle
    apply Real.arccos_le_arccos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hc'), mul_pos ha hb, mul_pos hb hc, mul_pos ha hc,
      mul_nonneg (mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hc')) (add_pos (add_pos ha hb) hc).le, hc.le]
  · push Not at hc'
    rw [triAngle_eq_zero_left hb.le hc ha (by linarith)]
    exact triAngle_nonneg a b c

/-- `triAngle (sin A) (sin B) (sin C) = A` for positive angles summing to `π`. -/
theorem triAngle_sin {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hs : A + B + C = π) :
    triAngle (Real.sin A) (Real.sin B) (Real.sin C) = A := by
  have hBπ : B < π := by linarith
  have hCπ : C < π := by linarith
  have sB := Real.sin_pos_of_pos_of_lt_pi hB hBπ
  have sC := Real.sin_pos_of_pos_of_lt_pi hC hCπ
  have hA' : A = π - (B + C) := by linarith
  have hsA : Real.sin A = Real.sin B * Real.cos C + Real.cos B * Real.sin C := by
    rw [hA', Real.sin_pi_sub, Real.sin_add]
  have hcA : Real.cos A = -(Real.cos B * Real.cos C - Real.sin B * Real.sin C) := by
    rw [hA', Real.cos_pi_sub, Real.cos_add]
  unfold triAngle
  have hr : (Real.sin B ^ 2 + Real.sin C ^ 2 - Real.sin A ^ 2) / (2 * Real.sin B * Real.sin C) =
      Real.cos A := by
    rw [div_eq_iff (by positivity), hsA, hcA]
    linear_combination (-(Real.sin B) ^ 2) * Real.sin_sq_add_cos_sq C +
      (-(Real.sin C) ^ 2) * Real.sin_sq_add_cos_sq B
  rw [hr, Real.arccos_cos hA.le (by linarith)]

/-! ## Corners -/

theorem fin3_cases (m l : Fin 3) : l = m ∨ l = m + 1 ∨ l = m + 2 := by revert m l; decide

theorem fin3_ne_cases {i j : Fin 3} (h : i ≠ j) : j = i + 1 ∨ j = i + 2 := by revert i j; decide

theorem fin3_third {i k : Fin 3} (h1 : k ≠ i) (h2 : k ≠ i + 1) : k = i + 2 := by revert i k; decide

theorem fin3_third' {i k : Fin 3} (h1 : k ≠ i) (h2 : k ≠ i + 2) : k = i + 1 := by revert i k; decide

/-! ## The extended angles of a face -/

/-- The side opposite corner `i` for the row `x`: `exp (x (i + 1) + x (i + 2))`. -/
def potSide (x : Fin 3 → ℝ) (i : Fin 3) : ℝ := Real.exp (x (i + 1) + x (i + 2))

/-- The extended angle at corner `i`, opposite the side `exp (x (i + 1) + x (i + 2))`, in `labAngle`'s shape. -/
def potAngle (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  triAngle (Real.exp (x (i + 1) + x (i + 2))) (Real.exp (x (i + 2) + x i)) (Real.exp (x i + x (i + 1)))

theorem potSide_pos (x : Fin 3 → ℝ) (i : Fin 3) : 0 < potSide x i := Real.exp_pos _

theorem potAngle_eq_side (x : Fin 3 → ℝ) (i : Fin 3) :
    potAngle x i = triAngle (potSide x i) (potSide x (i + 1)) (potSide x (i + 2)) := by
  simp only [potAngle, potSide, fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one,
    fin3_add_two_add_two]

theorem potSide_eq (x : Fin 3 → ℝ) (i : Fin 3) : potSide x i = Real.exp (∑ k, x k) * Real.exp (-x i) := by
  rw [potSide, ← Real.exp_add, sum_fin3_rot x i]
  congr 1
  ring

theorem potAngle_nonneg (x : Fin 3 → ℝ) (i : Fin 3) : 0 ≤ potAngle x i := triAngle_nonneg _ _ _

theorem potAngle_le_pi (x : Fin 3 → ℝ) (i : Fin 3) : potAngle x i ≤ π := triAngle_le_pi _ _ _

theorem sum_potAngle (x : Fin 3 → ℝ) : ∑ i, potAngle x i = π := by
  rw [Fin.sum_univ_three, potAngle_eq_side x 0, potAngle_eq_side x 1, potAngle_eq_side x 2,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  exact triAngle_add_add_of_pos (potSide_pos x 0) (potSide_pos x 1) (potSide_pos x 2)

/-- The sine law, degenerate faces included: `sin (α_i) e^{x_i}` does not depend on the corner. -/
theorem sin_potAngle_mul_exp (x : Fin 3 → ℝ) (i : Fin 3) :
    Real.sin (potAngle x i) * Real.exp (x i) =
      heronK (potSide x 0) (potSide x 1) (potSide x 2) / (2 * Real.exp (∑ k, x k)) := by
  rw [potAngle_eq_side, sin_triAngle_of_pos (potSide_pos _ _) (potSide_pos _ _)]
  have hK : heronK (potSide x i) (potSide x (i + 1)) (potSide x (i + 2)) =
      heronK (potSide x 0) (potSide x 1) (potSide x 2) := by
    rcases fin3_cases 0 i with rfl | rfl | rfl
    · rfl
    · rw [show (0 : Fin 3) + 1 + 1 = 2 from rfl, show (0 : Fin 3) + 1 + 2 = 0 from rfl,
        show (0 : Fin 3) + 1 = 1 from rfl]
      exact heronK_rot _ _ _
    · rw [show (0 : Fin 3) + 2 + 1 = 0 from rfl, show (0 : Fin 3) + 2 + 2 = 1 from rfl,
        show (0 : Fin 3) + 2 = 2 from rfl]
      exact heronK_rot2 _ _ _
  have h2 : 2 * potSide x (i + 1) * potSide x (i + 2) = 2 * Real.exp (∑ k, x k) * Real.exp (x i) := by
    simp only [potSide, fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one,
      fin3_add_two_add_two]
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, sum_fin3_rot x i]
    congr 2
    ring
  rw [hK, h2]
  field_simp

theorem sin_potAngle_mul_exp_eq (x : Fin 3 → ℝ) (i j : Fin 3) :
    Real.sin (potAngle x i) * Real.exp (x i) = Real.sin (potAngle x j) * Real.exp (x j) := by
  rw [sin_potAngle_mul_exp, sin_potAngle_mul_exp]

/-- The angle at `i` with the other two corners named in either order. -/
theorem potAngle_eq_of_ne (x : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    potAngle x i = triAngle (Real.exp (x j + x k)) (Real.exp (x k + x i)) (Real.exp (x i + x j)) := by
  rcases fin3_ne_cases hij with rfl | rfl
  · obtain rfl := fin3_third (Ne.symm hik) (Ne.symm hjk)
    rfl
  · obtain rfl := fin3_third' (Ne.symm hik) (Ne.symm hjk)
    rw [potAngle, triAngle_comm, add_comm (x (i + 1)) (x (i + 2)), add_comm (x i) (x (i + 1)),
      add_comm (x (i + 2)) (x i)]

theorem potAngle_comp_perm (x : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    potAngle (x ∘ σ) i = potAngle x (σ i) := by
  have h1 : i ≠ i + 1 := by revert i; decide
  have h2 : i ≠ i + 2 := by revert i; decide
  have h3 : i + 1 ≠ i + 2 := by revert i; decide
  rw [potAngle_eq_of_ne x (σ.injective.ne h1) (σ.injective.ne h2) (σ.injective.ne h3)]
  rfl

theorem potAngle_add_const (x : Fin 3 → ℝ) (c : ℝ) : potAngle (fun l => x l + c) = potAngle x := by
  funext i
  unfold potAngle
  have e : ∀ u v : ℝ, Real.exp ((u + c) + (v + c)) = Real.exp (2 * c) * Real.exp (u + v) := by
    intro u v
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [e]
  exact triAngle_smul (Real.exp_pos _) _ _ _

/-- The larger side faces the larger angle: `x i ≤ x j` gives `α_j ≤ α_i`. -/
theorem potAngle_le_potAngle (x : Fin 3 → ℝ) {i j : Fin 3} (h : x i ≤ x j) : potAngle x j ≤ potAngle x i := by
  have hs : ∀ a b : Fin 3, x a ≤ x b → potSide x b ≤ potSide x a := by
    intro a b hab
    rw [potSide_eq, potSide_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
  by_cases hij : i = j
  · rw [hij]
  rcases fin3_ne_cases hij with rfl | rfl
  · rw [potAngle_eq_side x i, potAngle_eq_side x (i + 1), fin3_add_one_add_one, fin3_add_one_add_two]
    exact triAngle_le_triAngle (potSide_pos _ _) (potSide_pos _ _) (potSide_pos _ _) (hs _ _ h)
  · rw [potAngle_eq_side x i, potAngle_eq_side x (i + 2), fin3_add_two_add_one, fin3_add_two_add_two,
      triAngle_comm (potSide x (i + 2)), triAngle_comm (potSide x i)]
    exact triAngle_le_triAngle (potSide_pos _ _) (potSide_pos _ _) (potSide_pos _ _) (hs _ _ h)

theorem potAngle_le_pi_div_three {x : Fin 3 → ℝ} {i : Fin 3} (h : ∀ k, x k ≤ x i) : potAngle x i ≤ π / 3 := by
  have hs := sum_potAngle x
  rw [sum_fin3_rot _ i] at hs
  have h1 := potAngle_le_potAngle x (h (i + 1))
  have h2 := potAngle_le_potAngle x (h (i + 2))
  linarith

theorem pi_div_three_le_potAngle {x : Fin 3 → ℝ} {i : Fin 3} (h : ∀ k, x i ≤ x k) : π / 3 ≤ potAngle x i := by
  have hs := sum_potAngle x
  rw [sum_fin3_rot _ i] at hs
  have h1 := potAngle_le_potAngle x (h (i + 1))
  have h2 := potAngle_le_potAngle x (h (i + 2))
  linarith

/-- Three angles of `π/3` force a constant row. -/
theorem eq_of_potAngle_eq {x : Fin 3 → ℝ} (h : ∀ l, potAngle x l = π / 3) (k l : Fin 3) : x k = x l := by
  have e := sin_potAngle_mul_exp_eq x k l
  rw [h k, h l] at e
  have hsin : 0 < Real.sin (π / 3) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  exact Real.exp_injective (mul_left_cancel₀ hsin.ne' e)

theorem potAngle_lt_pi_div_three {x : Fin 3 → ℝ} {i : Fin 3} (h : ∀ k, x k ≤ x i) (h' : ∃ k, x k < x i) :
    potAngle x i < π / 3 := by
  refine lt_of_le_of_ne (potAngle_le_pi_div_three h) fun heq => ?_
  obtain ⟨k, hk⟩ := h'
  have hs := sum_potAngle x
  rw [sum_fin3_rot _ i] at hs
  have h1 := potAngle_le_potAngle x (h (i + 1))
  have h2 := potAngle_le_potAngle x (h (i + 2))
  have hall : ∀ l, potAngle x l = π / 3 := by
    intro l
    rcases fin3_cases i l with rfl | rfl | rfl <;> linarith
  linarith [eq_of_potAngle_eq hall k i]

theorem pi_div_three_lt_potAngle {x : Fin 3 → ℝ} {i : Fin 3} (h : ∀ k, x i ≤ x k) (h' : ∃ k, x i < x k) :
    π / 3 < potAngle x i := by
  refine lt_of_le_of_ne (pi_div_three_le_potAngle h) fun heq => ?_
  obtain ⟨k, hk⟩ := h'
  have hs := sum_potAngle x
  rw [sum_fin3_rot _ i] at hs
  have h1 := potAngle_le_potAngle x (h (i + 1))
  have h2 := potAngle_le_potAngle x (h (i + 2))
  have hall : ∀ l, potAngle x l = π / 3 := by
    intro l
    rcases fin3_cases i l with rfl | rfl | rfl <;> linarith
  linarith [eq_of_potAngle_eq hall i k]

theorem continuous_potAngle (i : Fin 3) : Continuous fun x : Fin 3 → ℝ => potAngle x i := by
  unfold potAngle triAngle
  refine Real.continuous_arccos.comp (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_)
  positivity

/-! ## The face energy as a maximum over the angle triples -/

/-- The angle triples: nonnegative, summing to `π`. -/
def angleSimplex : Set (Fin 3 → ℝ) := {β | (∀ i, 0 ≤ β i) ∧ ∑ i, β i = π}

/-- `Σ Λ(β_i) − β · x`. -/
def potObj (x β : Fin 3 → ℝ) : ℝ := ∑ i, (triPot (β i) - β i * x i)

/-- The face energy `e(x)`: `potObj` at the extended angles. -/
def potE (x : Fin 3 → ℝ) : ℝ := potObj x (potAngle x)

/-- The vertex of `angleSimplex` with `π` at corner `m`. -/
def potVertex (m : Fin 3) : Fin 3 → ℝ := fun l => ![π, 0, 0] (l - m)

theorem potAngle_mem (x : Fin 3 → ℝ) : potAngle x ∈ angleSimplex := ⟨potAngle_nonneg x, sum_potAngle x⟩

theorem isCompact_angleSimplex : IsCompact angleSimplex := by
  have hsub : angleSimplex ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) π) := by
    rintro β ⟨h0, hs⟩ i -
    refine ⟨h0 i, ?_⟩
    have := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
    linarith
  have h1 : IsClosed {β : Fin 3 → ℝ | ∀ i, 0 ≤ β i} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {β : Fin 3 → ℝ | ∑ i, β i = π} :=
    isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (h1.inter h2) hsub

theorem continuous_potObj (x : Fin 3 → ℝ) : Continuous (potObj x) := by
  unfold potObj
  exact continuous_finset_sum _ fun i _ =>
    (continuous_triPot.comp (continuous_apply i)).sub ((continuous_apply i).mul continuous_const)

theorem potVertex_self (m : Fin 3) : potVertex m m = π := by simp [potVertex]

theorem potVertex_add_one (m : Fin 3) : potVertex m (m + 1) = 0 := by simp [potVertex]

theorem potVertex_add_two (m : Fin 3) : potVertex m (m + 2) = 0 := by simp [potVertex]

theorem potVertex_mem (m : Fin 3) : potVertex m ∈ angleSimplex := by
  refine ⟨fun l => ?_, ?_⟩
  · rcases fin3_cases m l with rfl | rfl | rfl
    · rw [potVertex_self]; exact Real.pi_pos.le
    · rw [potVertex_add_one]
    · rw [potVertex_add_two]
  · rw [sum_fin3_rot _ m, potVertex_self, potVertex_add_one, potVertex_add_two]
    ring

theorem potObj_potVertex (x : Fin 3 → ℝ) (m : Fin 3) : potObj x (potVertex m) = -(π * x m) := by
  rw [potObj, sum_fin3_rot _ m, potVertex_self, potVertex_add_one, potVertex_add_two, triPot_pi, triPot_zero]
  ring

/-- The derivative of `potObj` along a line through a point with every coordinate in `(0, π)`. -/
theorem hasDerivAt_potObj_line (x β v : Fin 3 → ℝ) (hβ : ∀ l, 0 < β l ∧ β l < π) :
    HasDerivAt (fun t : ℝ => potObj x (β + t • v))
      (∑ l, (-(Real.log 2 + Real.log (Real.sin (β l))) - x l) * v l) 0 := by
  unfold potObj
  refine HasDerivAt.fun_sum fun l _ => ?_
  have hlin : HasDerivAt (fun t : ℝ => β l + t * v l) (v l) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v l)).const_add (β l)
  have hT := (hasDerivAt_triPot (hβ l).1 (hβ l).2).comp_of_eq (0 : ℝ) hlin (by ring)
  have := hT.sub (hlin.mul_const (x l))
  convert this using 1
  ring

/-- An interior maximizer is the triangle's angles: stationarity is the sine law. -/
theorem eq_potAngle_of_isMaxOn {x β : Fin 3 → ℝ} (hβ : β ∈ angleSimplex) (hpos : ∀ i, 0 < β i)
    (hmax : IsMaxOn (potObj x) angleSimplex β) : β = potAngle x := by
  obtain ⟨-, hsum⟩ := hβ
  have hlt : ∀ l, β l < π := by
    intro l
    have := sum_fin3_rot β l
    have := hpos (l + 1)
    have := hpos (l + 2)
    linarith
  have hβ' : ∀ l, 0 < β l ∧ β l < π := fun l => ⟨hpos l, hlt l⟩
  have hs : ∀ l, 0 < Real.sin (β l) := fun l => Real.sin_pos_of_pos_of_lt_pi (hpos l) (hlt l)
  have hmin : 0 < min (β 0) (min (β 1) (β 2)) := lt_min (hpos 0) (lt_min (hpos 1) (hpos 2))
  have hle : ∀ l, min (β 0) (min (β 1) (β 2)) ≤ β l := by
    intro l
    rcases fin3_cases 0 l with rfl | rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  -- stationarity along `e_i − e_j`
  have hstat : ∀ i j, Real.log (Real.sin (β i)) + x i = Real.log (Real.sin (β j)) + x j := by
    intro i j
    set v : Fin 3 → ℝ := fun l => (if l = i then 1 else 0) - (if l = j then 1 else 0) with hv
    have hD := hasDerivAt_potObj_line x β v hβ'
    have hvb : ∀ l, |v l| ≤ 1 := by
      intro l
      simp only [hv]
      split_ifs <;> norm_num
    have hloc : IsLocalMax (fun t : ℝ => potObj x (β + t • v)) 0 := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hmin) hmin] with t ht
      simp only [zero_smul, add_zero]
      apply hmax
      refine ⟨fun l => ?_, ?_⟩
      · have h1 : |t * v l| ≤ |t| := by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hvb l)
        have h2 : |t| < min (β 0) (min (β 1) (β 2)) := abs_lt.2 ht
        have h3 := neg_abs_le (t * v l)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [hle l]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hv,
          Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self, mul_zero, add_zero]
        exact hsum
    have h0 := hloc.hasDerivAt_eq_zero hD
    have e : ∑ l, (-(Real.log 2 + Real.log (Real.sin (β l))) - x l) * v l =
        (-(Real.log 2 + Real.log (Real.sin (β i))) - x i) - (-(Real.log 2 + Real.log (Real.sin (β j))) - x j) := by
      simp only [hv, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    linarith
  -- the sine law
  have hsin : ∀ l, Real.sin (β l) * Real.exp (x l) = Real.sin (β 0) * Real.exp (x 0) := by
    intro l
    rw [← Real.exp_log (hs l), ← Real.exp_log (hs 0), ← Real.exp_add, ← Real.exp_add, hstat l 0]
  have hκ : 0 < Real.sin (β 0) * Real.exp (x 0) := mul_pos (hs 0) (Real.exp_pos _)
  have hside : ∀ l, potSide x l =
      (Real.exp (∑ k, x k) / (Real.sin (β 0) * Real.exp (x 0))) * Real.sin (β l) := by
    intro l
    have hsl := (hs l).ne'
    rw [potSide_eq, ← hsin l, Real.exp_neg]
    field_simp
  funext i
  symm
  rw [potAngle_eq_side, hside, hside, hside, triAngle_smul (div_pos (Real.exp_pos _) hκ)]
  exact triAngle_sin (hpos i) (hpos (i + 1)) (hpos (i + 2)) (by rw [← sum_fin3_rot β i]; exact hsum)

/-- On an edge of `angleSimplex` `potObj` is affine, so an endpoint does at least as well. -/
theorem exists_potVertex_ge {x β : Fin 3 → ℝ} (hβ : β ∈ angleSimplex) {k : Fin 3} (hk : β k = 0) :
    ∃ m, potObj x β ≤ potObj x (potVertex m) := by
  obtain ⟨h0, hsum⟩ := hβ
  rw [sum_fin3_rot β k, hk] at hsum
  have hj : β (k + 2) = π - β (k + 1) := by linarith
  have hval : potObj x β = -(β (k + 1) * x (k + 1)) - β (k + 2) * x (k + 2) := by
    rw [potObj, sum_fin3_rot _ k, hk, hj, triPot_pi_sub, triPot_zero]
    ring
  have hπ : π = β (k + 1) + β (k + 2) := by linarith
  rcases le_total (x (k + 1)) (x (k + 2)) with h | h
  · refine ⟨k + 1, ?_⟩
    rw [hval, potObj_potVertex]
    have e : -(β (k + 1) * x (k + 1)) - β (k + 2) * x (k + 2) =
        -(π * x (k + 1)) - β (k + 2) * (x (k + 2) - x (k + 1)) := by rw [hπ]; ring
    rw [e]
    linarith [mul_nonneg (h0 (k + 2)) (sub_nonneg.2 h)]
  · refine ⟨k + 2, ?_⟩
    rw [hval, potObj_potVertex]
    have e : -(β (k + 1) * x (k + 1)) - β (k + 2) * x (k + 2) =
        -(π * x (k + 2)) - β (k + 1) * (x (k + 1) - x (k + 2)) := by rw [hπ]; ring
    rw [e]
    linarith [mul_nonneg (h0 (k + 1)) (sub_nonneg.2 h)]

/-- Dominance at `m` makes the extended angles the vertex at `m`. -/
theorem potAngle_of_dom {x : Fin 3 → ℝ} {m : Fin 3}
    (h : Real.exp (-x (m + 1)) + Real.exp (-x (m + 2)) ≤ Real.exp (-x m)) : potAngle x = potVertex m := by
  have hs : potSide x (m + 1) + potSide x (m + 2) ≤ potSide x m := by
    rw [potSide_eq, potSide_eq, potSide_eq, ← mul_add]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  funext l
  rcases fin3_cases m l with rfl | rfl | rfl
  · rw [potVertex_self, potAngle_eq_side]
    exact triAngle_eq_pi (potSide_pos _ _) (potSide_pos _ _) hs
  · rw [potVertex_add_one, potAngle_eq_side, fin3_add_one_add_one, fin3_add_one_add_two]
    exact triAngle_eq_zero_right (potSide_pos _ _).le (potSide_pos _ _) (potSide_pos _ _) (by linarith)
  · rw [potVertex_add_two, potAngle_eq_side, fin3_add_two_add_one, fin3_add_two_add_two]
    exact triAngle_eq_zero_left (potSide_pos _ _).le (potSide_pos _ _) (potSide_pos _ _) (by linarith)

/-- The real-variable core of the vertex case. At the vertex `π` of a corner carrying `a`, if
`e^{−a} < e^{−b} + e^{−c}`, the path `(π − s, t s, u s)`, `t = e^{−b}/σ`, `u = e^{−c}/σ`, `σ = e^{−b} + e^{−c}`,
gains at some `s ∈ (0, π)`: its derivative tends to `log σ + a > 0` as `s → 0⁺`. -/
theorem potVertex_gain {a b c : ℝ} (h : Real.exp (-a) < Real.exp (-b) + Real.exp (-c)) :
    ∃ s, 0 < s ∧ s < π ∧
      -(π * a) < triPot (π - s) + triPot (Real.exp (-b) / (Real.exp (-b) + Real.exp (-c)) * s)
        + triPot (Real.exp (-c) / (Real.exp (-b) + Real.exp (-c)) * s)
        - ((π - s) * a + Real.exp (-b) / (Real.exp (-b) + Real.exp (-c)) * s * b
          + Real.exp (-c) / (Real.exp (-b) + Real.exp (-c)) * s * c) := by
  set σ := Real.exp (-b) + Real.exp (-c) with hσdef
  have hp : 0 < Real.exp (-b) := Real.exp_pos _
  have hr : 0 < Real.exp (-c) := Real.exp_pos _
  have hσ : 0 < σ := by positivity
  set t := Real.exp (-b) / σ with htdef
  set u := Real.exp (-c) / σ with hudef
  have ht : 0 < t := div_pos hp hσ
  have hu : 0 < u := div_pos hr hσ
  have htu : t + u = 1 := by rw [htdef, hudef, ← add_div, div_self hσ.ne']
  have hlt : Real.log t = -b - Real.log σ := by rw [htdef, Real.log_div hp.ne' hσ.ne', Real.log_exp]
  have hlu : Real.log u = -c - Real.log σ := by rw [hudef, Real.log_div hr.ne' hσ.ne', Real.log_exp]
  have hL : 0 < Real.log σ + a := by
    have := Real.log_lt_log (Real.exp_pos (-a)) h
    rw [Real.log_exp] at this
    linarith
  set g : ℝ → ℝ := fun s =>
    triPot (π - s) + triPot (t * s) + triPot (u * s) - ((π - s) * a + t * s * b + u * s * c) with hg
  set D : ℝ → ℝ := fun s => Real.log (Real.sinc s) - t * Real.log (Real.sinc (t * s))
    - u * Real.log (Real.sinc (u * s)) + (Real.log σ + a) with hD
  have hD0 : D 0 = Real.log σ + a := by simp [hD, Real.sinc_zero]
  have hlogsinc : ∀ k : ℝ, ContinuousAt (fun s => Real.log (Real.sinc (k * s))) 0 := by
    intro k
    refine ContinuousAt.comp (f := fun s => Real.sinc (k * s)) (g := Real.log) ?_ ?_
    · apply Real.continuousAt_log
      simp [Real.sinc_zero]
    · exact (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).continuousAt
  have hDc : ContinuousAt D 0 := by
    have h1 := hlogsinc 1
    simp only [one_mul] at h1
    exact ((h1.sub (continuousAt_const.mul (hlogsinc t))).sub (continuousAt_const.mul (hlogsinc u))).add
      continuousAt_const
  have hderiv : ∀ s, 0 < s → s < π → HasDerivAt g (D s) s := by
    intro s hs0 hsπ
    have hts : t * s < π := by nlinarith
    have hus : u * s < π := by nlinarith
    have hts0 : 0 < t * s := mul_pos ht hs0
    have hus0 : 0 < u * s := mul_pos hu hs0
    have h1 := (hasDerivAt_triPot (by linarith : 0 < π - s) (by linarith : π - s < π)).comp_of_eq s
      ((hasDerivAt_id' s).const_sub π) rfl
    have h2 := (hasDerivAt_triPot hts0 hts).comp_of_eq s ((hasDerivAt_id' s).const_mul t) rfl
    have h3 := (hasDerivAt_triPot hus0 hus).comp_of_eq s ((hasDerivAt_id' s).const_mul u) rfl
    have hlin := ((((hasDerivAt_id' s).const_sub π).mul_const a).add
      (((hasDerivAt_id' s).const_mul t).mul_const b)).add (((hasDerivAt_id' s).const_mul u).mul_const c)
    have hgs := ((h1.add h2).add h3).sub hlin
    convert hgs using 1
    have hsin0 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0 hsπ
    have hsint : 0 < Real.sin (t * s) := Real.sin_pos_of_pos_of_lt_pi hts0 hts
    have hsinu : 0 < Real.sin (u * s) := Real.sin_pos_of_pos_of_lt_pi hus0 hus
    simp only [hD, Real.sin_pi_sub]
    rw [Real.sinc_of_ne_zero hs0.ne', Real.sinc_of_ne_zero hts0.ne', Real.sinc_of_ne_zero hus0.ne',
      Real.log_div hsin0.ne' hs0.ne', Real.log_div hsint.ne' hts0.ne', Real.log_div hsinu.ne' hus0.ne',
      Real.log_mul ht.ne' hs0.ne', Real.log_mul hu.ne' hs0.ne', hlt, hlu]
    linear_combination (Real.log s - Real.log σ + Real.log 2) * htu
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < D s := hDc.eventually (lt_mem_nhds (by rw [hD0]; exact hL))
  obtain ⟨δ, hδ, hδD⟩ := Metric.eventually_nhds_iff.1 hev
  set s₀ := min (δ / 2) (π / 2) with hs₀def
  have hs₀ : 0 < s₀ := lt_min (by linarith) (by linarith [Real.pi_pos])
  have hs₀π : s₀ < π := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hs₀δ : s₀ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hgc : Continuous g :=
    (((continuous_triPot.comp (continuous_const.sub continuous_id)).add
      (continuous_triPot.comp (continuous_const.mul continuous_id))).add
      (continuous_triPot.comp (continuous_const.mul continuous_id))).sub (by fun_prop)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g D hs₀ hgc.continuousOn
    (fun s hs => hderiv s hs.1 (lt_trans hs.2 hs₀π))
  have hpos : 0 < D ξ := hδD (by rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]; exact lt_trans hξ.2 hs₀δ)
  rw [hslope, sub_zero] at hpos
  have hgain : 0 < g s₀ - g 0 := by
    have := mul_pos hpos hs₀
    rwa [div_mul_cancel₀ _ hs₀.ne'] at this
  have hg0 : g 0 = -(π * a) := by simp [hg, triPot_pi, triPot_zero]
  refine ⟨s₀, hs₀, hs₀π, ?_⟩
  have : g 0 < g s₀ := by linarith
  rw [hg0] at this
  exact this

/-- If the vertex at `m` maximizes `potObj x`, the side opposite `m` dominates. -/
theorem dom_of_isMaxOn_potVertex {x : Fin 3 → ℝ} {m : Fin 3} (hmax : IsMaxOn (potObj x) angleSimplex (potVertex m)) :
    Real.exp (-x (m + 1)) + Real.exp (-x (m + 2)) ≤ Real.exp (-x m) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hs0, hsπ, hgain⟩ := potVertex_gain hlt
  set σ := Real.exp (-x (m + 1)) + Real.exp (-x (m + 2)) with hσdef
  have hσ : 0 < σ := by positivity
  set t := Real.exp (-x (m + 1)) / σ with htdef
  set u := Real.exp (-x (m + 2)) / σ with hudef
  have ht : 0 < t := div_pos (Real.exp_pos _) hσ
  have hu : 0 < u := div_pos (Real.exp_pos _) hσ
  have htu : t + u = 1 := by rw [htdef, hudef, ← add_div, div_self hσ.ne']
  set β : Fin 3 → ℝ := fun l => ![π - s, t * s, u * s] (l - m) with hβdef
  have hβm : β m = π - s := by simp [hβdef]
  have hβ1 : β (m + 1) = t * s := by simp [hβdef]
  have hβ2 : β (m + 2) = u * s := by simp [hβdef]
  have hβ : β ∈ angleSimplex := by
    refine ⟨fun l => ?_, ?_⟩
    · rcases fin3_cases m l with rfl | rfl | rfl
      · rw [hβm]; linarith
      · rw [hβ1]; positivity
      · rw [hβ2]; positivity
    · rw [sum_fin3_rot β m, hβm, hβ1, hβ2]
      linear_combination s * htu
  have hle := isMaxOn_iff.1 hmax β hβ
  rw [potObj_potVertex, potObj, sum_fin3_rot _ m, hβm, hβ1, hβ2] at hle
  linarith

/-- **The maximum.** The extended angles maximize `potObj x` over the angle triples. -/
theorem potObj_le_potE (x : Fin 3 → ℝ) {β : Fin 3 → ℝ} (hβ : β ∈ angleSimplex) : potObj x β ≤ potE x := by
  obtain ⟨β₀, hβ₀, hmax⟩ :=
    isCompact_angleSimplex.exists_isMaxOn ⟨potVertex 0, potVertex_mem 0⟩ (continuous_potObj x).continuousOn
  refine (isMaxOn_iff.1 hmax β hβ).trans ?_
  by_cases hint : ∀ i, 0 < β₀ i
  · rw [potE, ← eq_potAngle_of_isMaxOn hβ₀ hint hmax]
  · push Not at hint
    obtain ⟨k, hk⟩ := hint
    obtain ⟨m, hm⟩ := exists_potVertex_ge (x := x) hβ₀ (le_antisymm hk (hβ₀.1 k))
    have hvmax : IsMaxOn (potObj x) angleSimplex (potVertex m) :=
      isMaxOn_iff.2 fun β' hβ' => (isMaxOn_iff.1 hmax β' hβ').trans hm
    rw [potE, potAngle_of_dom (dom_of_isMaxOn_potVertex hvmax)]
    exact hm

/-! ## The face energy: derivative, continuity, bounds, symmetry -/

theorem potObj_sub_potObj (x y β : Fin 3 → ℝ) : potObj y β - potObj x β = -∑ i, β i * (y i - x i) := by
  unfold potObj
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `−α(x) · (y − x) ≤ e(y) − e(x) ≤ −α(y) · (y − x)`. -/
theorem potE_sub_bounds (x y : Fin 3 → ℝ) :
    -∑ i, potAngle x i * (y i - x i) ≤ potE y - potE x ∧
      potE y - potE x ≤ -∑ i, potAngle y i * (y i - x i) := by
  have h1 := potObj_le_potE y (potAngle_mem x)
  have h2 := potObj_le_potE x (potAngle_mem y)
  have e1 := potObj_sub_potObj x y (potAngle x)
  have e2 := potObj_sub_potObj x y (potAngle y)
  unfold potE at *
  constructor <;> linarith

/-- **The derivative.** Along every line `e` has derivative `−α(x) · v`. -/
theorem hasDerivAt_potE (x v : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => potE (x + t • v)) (-∑ i, potAngle x i * v i) 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : Continuous fun t : ℝ => ∑ i, potAngle (x + t • v) i * v i :=
    continuous_finset_sum _ fun i _ =>
      ((continuous_potAngle i).comp (continuous_const.add (continuous_id.smul continuous_const))).mul
        continuous_const
  have hev := hc.continuousAt (x := 0) |>.eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [hev] with t ht
  simp only [Real.dist_eq, zero_smul, add_zero] at ht
  obtain ⟨h1, h2⟩ := potE_sub_bounds x (x + t • v)
  have e : ∀ α : Fin 3 → ℝ, ∑ i, α i * ((x + t • v) i - x i) = t * ∑ i, α i * v i := by
    intro α
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e] at h1 h2
  simp only [zero_smul, add_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
  have hb : |t * (∑ i, potAngle x i * v i - ∑ i, potAngle (x + t • v) i * v i)| ≤ ε * |t| := by
    rw [abs_mul, mul_comm, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right ht.le (abs_nonneg t)
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg hε.le (abs_nonneg t)]
  · nlinarith [le_abs_self (t * (∑ i, potAngle x i * v i - ∑ i, potAngle (x + t • v) i * v i))]

theorem continuous_potE : Continuous potE := by
  unfold potE potObj
  exact continuous_finset_sum _ fun i _ =>
    (continuous_triPot.comp (continuous_potAngle i)).sub ((continuous_potAngle i).mul (continuous_apply i))

theorem neg_pi_mul_le_potE (x : Fin 3 → ℝ) (m : Fin 3) : -(π * x m) ≤ potE x := by
  rw [← potObj_potVertex]
  exact potObj_le_potE x (potVertex_mem m)

theorem exists_potE_le : ∃ C, ∀ (x : Fin 3 → ℝ) (m : Fin 3), (∀ k, x m ≤ x k) → potE x ≤ C - π * x m := by
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 Real.pi_pos.le)
    continuous_triPot.continuousOn
  refine ⟨3 * triPot t₀, fun x m hm => ?_⟩
  have h1 : ∀ i, triPot (potAngle x i) ≤ triPot t₀ := fun i =>
    isMaxOn_iff.1 ht₀ _ ⟨potAngle_nonneg x i, potAngle_le_pi x i⟩
  have h2 : π * x m ≤ ∑ i, potAngle x i * x i := by
    rw [← sum_potAngle x, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i) (potAngle_nonneg x i)
  unfold potE potObj
  rw [Finset.sum_sub_distrib, Fin.sum_univ_three]
  linarith [h1 0, h1 1, h1 2]

theorem potE_add_const (x : Fin 3 → ℝ) (c : ℝ) : potE (fun l => x l + c) = potE x - π * c := by
  unfold potE potObj
  rw [potAngle_add_const]
  have e : ∀ i, triPot (potAngle x i) - potAngle x i * (x i + c) =
      (triPot (potAngle x i) - potAngle x i * x i) - potAngle x i * c := fun i => by ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_potAngle]

theorem potE_comp_perm (x : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) : potE (x ∘ σ) = potE x := by
  unfold potE potObj
  simp only [potAngle_comp_perm, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => triPot (potAngle x i) - potAngle x i * x i)

end

end FixedSep.TriPot
