import Mathlib

/-!
# F, packet 4: the convex hexagon and the winding

`notes/f-realization/PLAN.md`, packet 4, as the math desk accepted it
(`neoconvex-archive/math-desk/audits/f-realization-plan-2026-11-02/CHECK.md`): plane geometry for degree one (packet
5) and the hexagon (T) develops. `orient a b c`, twice the signed area of the triangle `(a, b, c)`, is positive when
`c` lies strictly left of the line from `a` to `b`; a closed polygon is `H : ℕ → ℂ` with `H (k + n) = H k`.

* `convex_turn`: (CT), a closed polygon whose steps `ℓ k e^{iθ k}` turn left by less than `π` at each vertex and by
  `2π` over a period has every vertex strictly left of every edge line but the two edges at it; `convex_turn_left`,
  every vertex on the closed left of every edge line;
* `steps_of_turns`, `convex_of_turns`: the same for a polygon given by its turns, each step the previous one turned
  left by `τ k ∈ (0, π)` and scaled, the turns summing to `2π`, as (T) gives the hexagon;
* `angle_sum_triangle`: the angles of a counterclockwise triangle sum to `π`;
* `winding_inside`, `winding_outside`: (WN), the arguments `arg ((H (k + 1) − y)/(H k − y))` sum to `2π` around a
  point strictly left of every edge of a polygon with positive interior angles summing to `(n − 2)π`, and to 0
  around a point strictly right of an edge line that every vertex is on the closed left of;
* `orient_pos_of_rotate`, `winding_triangle_inside`, `winding_triangle_outside`: (WN) for a counterclockwise
  triangle, as (D) develops a face;
* `interior_angle_of_turn`, `winding_turns_inside`, `winding_turns_outside`: (WN) for a polygon given by its turns.
-/

set_option autoImplicit false

namespace FixedSep.ConvexTurn

open Complex Finset
open scoped Real

noncomputable section

/-! ## The orientation and (CT) -/

/-- Twice the signed area of the triangle `(a, b, c)`: positive when `c` lies strictly left of the line from `a`
to `b`. -/
def orient (a b c : ℂ) : ℝ := (b - a).re * (c - a).im - (b - a).im * (c - a).re

theorem orient_cycle (a b c : ℂ) : orient b c a = orient a b c := by
  simp only [orient, Complex.sub_re, Complex.sub_im]; ring

theorem orient_self_left (a b : ℂ) : orient a b a = 0 := by simp [orient]

theorem orient_self_right (a b : ℂ) : orient a b b = 0 := by simp only [orient]; ring

theorem orient_same (a c : ℂ) : orient a a c = 0 := by simp [orient]

/-- The step of the orientation along an edge `d` of the polygon. -/
theorem orient_add (a b c d : ℂ) :
    orient a b (c + d) = orient a b c + ((b - a).re * d.im - (b - a).im * d.re) := by
  simp only [orient, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]; ring

/-- The orientation of a later vertex against an edge of a polygon with steps `ℓ k e^{iθ k}`, as a sum of
sines. -/
theorem orient_step_sum (H : ℕ → ℂ) (ℓ θ : ℕ → ℝ)
    (hstep : ∀ k, H (k + 1) - H k = ℓ k * exp (θ k * I)) (k m : ℕ) :
    orient (H k) (H (k + 1)) (H (k + m)) =
      ℓ k * ∑ i ∈ range m, ℓ (k + i) * Real.sin (θ (k + i) - θ k) := by
  induction m with
  | zero => simp [orient_self_left]
  | succ m ih =>
    have h1 : H (k + (m + 1)) = H (k + m) + ℓ (k + m) * exp (θ (k + m) * I) := by
      rw [← hstep (k + m), ← add_assoc]; ring
    rw [h1, orient_add, ih, hstep k, sum_range_succ, Real.sin_sub]
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring

/-- (CT), the convex-turn lemma: a closed polygon whose steps `ℓ k e^{iθ k}` turn left by less than `π` each time
and by `2π` in all has every vertex strictly left of every edge line but the two edges at that vertex. -/
theorem convex_turn {n : ℕ} (H : ℕ → ℂ) (ℓ θ : ℕ → ℝ) (hH : ∀ k, H (k + n) = H k) (hℓ : ∀ k, 0 < ℓ k)
    (hstep : ∀ k, H (k + 1) - H k = ℓ k * exp (θ k * I)) (hθ : ∀ k, θ k < θ (k + 1))
    (hπ : ∀ k, θ (k + 1) < θ k + π) (h2π : ∀ k, θ (k + n) = θ k + 2 * π) {k j : ℕ} (hkj : k + 2 ≤ j)
    (hjn : j < k + n) : 0 < orient (H k) (H (k + 1)) (H j) := by
  have hmono : StrictMono θ := strictMono_nat_of_lt_succ hθ
  obtain ⟨m, rfl⟩ : ∃ m, j = k + m := ⟨j - k, by omega⟩
  have hm2 : 2 ≤ m := by omega
  have hmn : m < n := by omega
  set t : ℕ → ℝ := fun i => ℓ (k + i) * Real.sin (θ (k + i) - θ k) with ht
  have hsum : ∀ p, orient (H k) (H (k + 1)) (H (k + p)) = ℓ k * ∑ i ∈ range p, t i :=
    orient_step_sum H ℓ θ hstep k
  -- the whole sum vanishes: the polygon closes
  have hS : ∑ i ∈ range n, t i = 0 := by
    have h0 := hsum n
    rw [hH, orient_self_left] at h0
    exact (mul_eq_zero.1 h0.symm).resolve_left (hℓ k).ne'
  -- the angles of the later steps against step `k` lie in `(0, 2π)`
  have hpos : ∀ i, 1 ≤ i → 0 < θ (k + i) - θ k := fun i hi => sub_pos.2 (hmono (by omega))
  have hlt : ∀ i, i < n → θ (k + i) - θ k < 2 * π := by
    intro i hi
    have := hmono (show k + i < k + n by omega)
    rw [h2π] at this
    linarith
  rw [hsum m]
  refine mul_pos (hℓ k) ?_
  by_cases hA : θ (k + (m - 1)) - θ k ≤ π
  · -- the steps up to `m - 1` turn by at most `π`: every term is at least 0, the term `1` positive
    have hnn : ∀ i ∈ range m, 0 ≤ t i := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp [ht]
      · have hle : θ (k + i) ≤ θ (k + (m - 1)) :=
          hmono.monotone (by simp only [mem_range] at hi; omega)
        exact mul_nonneg (hℓ _).le (Real.sin_nonneg_of_nonneg_of_le_pi (hpos i hi0).le (by linarith))
    have h1 : 0 < t 1 := by
      refine mul_pos (hℓ _) (Real.sin_pos_of_pos_of_lt_pi (hpos 1 le_rfl) ?_)
      have := hπ k
      linarith
    exact h1.trans_le (single_le_sum hnn (by simp; omega))
  · -- step `m - 1` turns by more than `π`: every later term is negative, and the sum from `m` on is minus ours
    rw [not_le] at hA
    have hneg : ∀ i ∈ Ico m n, t i < 0 := by
      intro i hi
      simp only [mem_Ico] at hi
      have hgt : θ (k + (m - 1)) < θ (k + i) := hmono (by omega)
      have hs : 0 < Real.sin (θ (k + i) - θ k - π) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hlt i hi.2])
      rw [Real.sin_sub_pi] at hs
      exact mul_neg_of_pos_of_neg (hℓ _) (by linarith)
    have hsplit := sum_range_add_sum_Ico t hmn.le
    rw [hS] at hsplit
    have : ∑ i ∈ Ico m n, t i < 0 := sum_neg hneg ⟨m, by simp [hmn]⟩
    linarith

/-! ## Arguments -/

/-- Two reals less than `2π` apart with the same `e^{i·}` are equal. -/
theorem eq_of_exp_mul_I_eq {s t : ℝ} (h : exp (s * I) = exp (t * I)) (h1 : s < t + 2 * π)
    (h2 : t < s + 2 * π) : s = t := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have him := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.intCast_re, Complex.intCast_im, mul_zero, mul_one, zero_mul, add_zero,
    sub_zero, Complex.mul_re, zero_add] at him
  norm_num at him
  have hpi := Real.pi_pos
  have a : (m : ℝ) < 1 := by nlinarith
  have b : (-1 : ℝ) < m := by nlinarith
  have : m = 0 := by
    have a' : m < 1 := by exact_mod_cast a
    have b' : -1 < m := by exact_mod_cast b
    omega
  subst this
  simpa using him

theorem exp_arg_mul_I {x : ℂ} (hx : x ≠ 0) : exp (arg x * I) = x / (‖x‖ : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I x
  have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
  rw [eq_div_iff hn, mul_comm]
  exact h

theorem arg_mem_of_im_pos {z : ℂ} (h : 0 < z.im) : 0 < arg z ∧ arg z < π := by
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 h.le) fun h0 => ?_, arg_lt_pi_iff.2 (Or.inr h.ne')⟩
  exact h.ne' (arg_eq_zero_iff.1 h0.symm).2

/-- The angle from `b - a` to `c - a` lies in `(0, π)` when `c` is strictly left of the line from `a` to `b`. -/
theorem arg_div_mem_of_orient_pos {a b c : ℂ} (h : 0 < orient a b c) :
    0 < arg ((c - a) / (b - a)) ∧ arg ((c - a) / (b - a)) < π := by
  have hb : b - a ≠ 0 := by
    intro h0
    simp [orient, h0] at h
  refine arg_mem_of_im_pos ?_
  rw [Complex.div_im, ← sub_div]
  refine div_pos ?_ (Complex.normSq_pos.2 hb)
  simp only [orient, Complex.sub_re, Complex.sub_im] at h ⊢
  linarith

/-- Two positive arguments whose product has a positive argument add up to it. -/
theorem arg_add_arg_eq {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : 0 < arg x) (hy0 : 0 < arg y)
    (hxy : 0 < arg (x * y)) : arg x + arg y = arg (x * y) := by
  refine eq_of_exp_mul_I_eq ?_ ?_ ?_
  · rw [Complex.ofReal_add, add_mul, Complex.exp_add, exp_arg_mul_I hx, exp_arg_mul_I hy,
      exp_arg_mul_I (mul_ne_zero hx hy), norm_mul, Complex.ofReal_mul]
    field_simp
  · linarith [arg_le_pi x, arg_le_pi y]
  · linarith [arg_le_pi (x * y)]

/-- Arguments in the upper half-plane subtract. -/
theorem arg_div_eq_sub {u v : ℂ} (hu : 0 < u.im) (hv : 0 < v.im) : arg (v / u) = arg v - arg u := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  have mu := arg_mem_of_im_pos hu
  have mv := arg_mem_of_im_pos hv
  refine eq_of_exp_mul_I_eq ?_ ?_ ?_
  · rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, exp_arg_mul_I hu0, exp_arg_mul_I hv0,
      exp_arg_mul_I (div_ne_zero hv0 hu0), norm_div, Complex.ofReal_div]
    have : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hu0
    have : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv0
    field_simp
  · linarith [arg_le_pi (v / u)]
  · linarith [Complex.neg_pi_lt_arg (v / u)]

/-- The angles of a counterclockwise triangle sum to `π`. -/
theorem angle_sum_triangle {a b c : ℂ} (h : 0 < orient a b c) :
    arg ((c - a) / (b - a)) + arg ((a - b) / (c - b)) + arg ((b - c) / (a - c)) = π := by
  have h2 : 0 < orient b c a := by rwa [orient_cycle]
  have h3 : 0 < orient c a b := by rwa [orient_cycle, orient_cycle]
  have m1 := arg_div_mem_of_orient_pos h
  have m2 := arg_div_mem_of_orient_pos h2
  have m3 := arg_div_mem_of_orient_pos h3
  have hab : b - a ≠ 0 := fun h0 => by simp [orient, h0] at h
  have hbc : c - b ≠ 0 := fun h0 => by simp [orient, h0] at h2
  have hca : a - c ≠ 0 := fun h0 => by simp [orient, h0] at h3
  have hx : (c - a) / (b - a) ≠ 0 := div_ne_zero (by rw [← neg_sub]; exact neg_ne_zero.2 hca) hab
  have hy : (a - b) / (c - b) ≠ 0 := div_ne_zero (by rw [← neg_sub]; exact neg_ne_zero.2 hab) hbc
  have hz : (b - c) / (a - c) ≠ 0 := div_ne_zero (by rw [← neg_sub]; exact neg_ne_zero.2 hbc) hca
  have hprod : (c - a) / (b - a) * ((a - b) / (c - b)) * ((b - c) / (a - c)) = -1 := by
    field_simp
    ring
  refine eq_of_exp_mul_I_eq ?_ (by linarith) (by linarith)
  rw [Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul, Complex.exp_add, Complex.exp_add,
    exp_arg_mul_I hx, exp_arg_mul_I hy, exp_arg_mul_I hz]
  have hn : ‖(c - a) / (b - a)‖ * ‖(a - b) / (c - b)‖ * ‖(b - c) / (a - c)‖ = 1 := by
    rw [← norm_mul, ← norm_mul, hprod, norm_neg, norm_one]
  have : ((c - a) / (b - a)) / (‖(c - a) / (b - a)‖ : ℂ) * (((a - b) / (c - b)) / (‖(a - b) / (c - b)‖ : ℂ)) *
      (((b - c) / (a - c)) / (‖(b - c) / (a - c)‖ : ℂ)) =
      ((c - a) / (b - a) * ((a - b) / (c - b)) * ((b - c) / (a - c))) /
        ((‖(c - a) / (b - a)‖ * ‖(a - b) / (c - b)‖ * ‖(b - c) / (a - c)‖ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [this, hprod, hn, Complex.exp_pi_mul_I]
  simp

/-! ## (WN), the winding of a polygon -/

/-- (WN) inside: a point strictly left of every edge of a closed polygon with positive interior angles summing to
`(n − 2)π` winds `2π`. -/
theorem winding_inside {n : ℕ} (H : ℕ → ℂ) (hH : ∀ k, H (k + n) = H k)
    (hI : ∀ k, 0 < arg ((H k - H (k + 1)) / (H (k + 2) - H (k + 1))))
    (hsum : ∑ k ∈ range n, arg ((H k - H (k + 1)) / (H (k + 2) - H (k + 1))) = (n - 2) * π)
    {y : ℂ} (hy : ∀ k, 0 < orient (H k) (H (k + 1)) y) :
    ∑ k ∈ range n, arg ((H (k + 1) - y) / (H k - y)) = 2 * π := by
  set β : ℕ → ℝ := fun k => arg ((y - H k) / (H (k + 1) - H k)) with hβ
  set γ : ℕ → ℝ := fun k => arg ((H k - H (k + 1)) / (y - H (k + 1))) with hγ
  have htri : ∀ k, arg ((H (k + 1) - y) / (H k - y)) = π - β k - γ k := by
    intro k
    have := angle_sum_triangle (a := y) (b := H k) (c := H (k + 1)) (by rw [← orient_cycle]; exact hy k)
    simp only [hβ, hγ]
    linarith
  have hne : ∀ k, y ≠ H k := fun k h0 => by
    have := hy k
    rw [h0, orient_self_left] at this
    exact lt_irrefl _ this
  have hcorner : ∀ k, γ k + β (k + 1) = arg ((H k - H (k + 1)) / (H (k + 2) - H (k + 1))) := by
    intro k
    have m1 := arg_div_mem_of_orient_pos (a := H (k + 1)) (b := y) (c := H k) (by
      rw [orient_cycle]; exact hy k)
    have m2 := arg_div_mem_of_orient_pos (a := H (k + 1)) (b := H (k + 2)) (c := y) (hy (k + 1))
    have hx : (H k - H (k + 1)) / (y - H (k + 1)) ≠ 0 := fun h0 => by
      rw [h0, arg_zero] at m1; exact lt_irrefl _ m1.1
    have hx' : (y - H (k + 1)) / (H (k + 2) - H (k + 1)) ≠ 0 := fun h0 => by
      rw [h0, arg_zero] at m2; exact lt_irrefl _ m2.1
    have hprod : (H k - H (k + 1)) / (y - H (k + 1)) * ((y - H (k + 1)) / (H (k + 2) - H (k + 1))) =
        (H k - H (k + 1)) / (H (k + 2) - H (k + 1)) := by
      have : y - H (k + 1) ≠ 0 := sub_ne_zero.2 (hne (k + 1))
      field_simp
    have := arg_add_arg_eq hx hx' m1.1 m2.1 (by rw [hprod]; exact hI k)
    rw [hprod] at this
    exact this
  have hn0 : H n = H 0 := by simpa using hH 0
  have hn1 : H (n + 1) = H 1 := by rw [add_comm]; exact hH 1
  have hshift : ∑ k ∈ range n, β (k + 1) = ∑ k ∈ range n, β k := by
    have e1 := sum_range_succ β n
    have e2 := sum_range_succ' β n
    have : β n = β 0 := by simp only [hβ, hn0, hn1, zero_add]
    linarith
  calc ∑ k ∈ range n, arg ((H (k + 1) - y) / (H k - y))
      = ∑ k ∈ range n, (π - β k - γ k) := sum_congr rfl fun k _ => htri k
    _ = n * π - ∑ k ∈ range n, (γ k + β (k + 1)) := by
        rw [sum_add_distrib, hshift, sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
        ring
    _ = 2 * π := by
        rw [sum_congr rfl fun k _ => hcorner k, hsum]
        ring

/-- (WN) outside: a point strictly right of an edge line of a closed polygon whose vertices all lie on the closed
left of that line winds 0. -/
theorem winding_outside {n : ℕ} (H : ℕ → ℂ) (hH : ∀ k, H (k + n) = H k) {k₀ : ℕ}
    (hleft : ∀ j, 0 ≤ orient (H k₀) (H (k₀ + 1)) (H j)) {y : ℂ}
    (hy : orient (H k₀) (H (k₀ + 1)) y < 0) :
    ∑ k ∈ range n, arg ((H (k + 1) - y) / (H k - y)) = 0 := by
  set d := H (k₀ + 1) - H k₀ with hd
  set u : ℕ → ℂ := fun j => (starRingEnd ℂ) d * (H j - y) with hu
  have him : ∀ j, 0 < (u j).im := by
    intro j
    have e : (u j).im = orient (H k₀) (H (k₀ + 1)) (H j) - orient (H k₀) (H (k₀ + 1)) y := by
      simp only [hu, hd, orient, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
        Complex.sub_im]
      ring
    rw [e]
    linarith [hleft j]
  have hd0 : (starRingEnd ℂ) d ≠ 0 := by
    rw [map_ne_zero]
    intro h0
    simp [orient, ← hd, h0] at hy
  have hq : ∀ k, (H (k + 1) - y) / (H k - y) = u (k + 1) / u k := fun k => by
    simp only [hu]
    rw [mul_div_mul_left _ _ hd0]
  have hn0 : H n = H 0 := by simpa using hH 0
  calc ∑ k ∈ range n, arg ((H (k + 1) - y) / (H k - y))
      = ∑ k ∈ range n, (arg (u (k + 1)) - arg (u k)) :=
        sum_congr rfl fun k _ => by rw [hq, arg_div_eq_sub (him k) (him (k + 1))]
    _ = arg (u n) - arg (u 0) := sum_range_sub (fun k => arg (u k)) n
    _ = 0 := by simp only [hu, hn0, sub_self]

/-! ## Triangles -/

/-- The triangle `(a, b, c)` as a closed polygon. -/
def triPoly (a b c : ℂ) (k : ℕ) : ℂ := if k % 3 = 0 then a else if k % 3 = 1 then b else c

theorem triPoly_cases (a b c : ℂ) (k : ℕ) :
    (triPoly a b c k = a ∧ triPoly a b c (k + 1) = b ∧ triPoly a b c (k + 2) = c) ∨
      (triPoly a b c k = b ∧ triPoly a b c (k + 1) = c ∧ triPoly a b c (k + 2) = a) ∨
      (triPoly a b c k = c ∧ triPoly a b c (k + 1) = a ∧ triPoly a b c (k + 2) = b) := by
  have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with h | h | h
  · left
    have h1 : (k + 1) % 3 = 1 := by omega
    have h2 : (k + 2) % 3 = 2 := by omega
    simp [triPoly, h, h1, h2]
  · right; left
    have h1 : (k + 1) % 3 = 2 := by omega
    have h2 : (k + 2) % 3 = 0 := by omega
    simp [triPoly, h, h1, h2]
  · right; right
    have h1 : (k + 1) % 3 = 0 := by omega
    have h2 : (k + 2) % 3 = 1 := by omega
    simp [triPoly, h, h1, h2]

theorem triPoly_periodic (a b c : ℂ) (k : ℕ) : triPoly a b c (k + 3) = triPoly a b c k := by
  simp [triPoly, Nat.add_mod_right]

theorem sum_range_three_triPoly (a b c : ℂ) (f : ℂ → ℂ → ℝ) :
    ∑ k ∈ range 3, f (triPoly a b c k) (triPoly a b c (k + 1)) = f a b + f b c + f c a := by
  simp [sum_range_succ, triPoly]

/-- A triangle with `c − a = ρ e^{iθ}(b − a)`, `ρ > 0`, `θ ∈ (0, π)` and `b ≠ a`, as (D) develops a face, is
counterclockwise. -/
theorem orient_pos_of_rotate {a b c : ℂ} {ρ θ : ℝ} (hρ : 0 < ρ) (hθ0 : 0 < θ) (hθπ : θ < π) (hab : b ≠ a)
    (h : c - a = ρ * exp (θ * I) * (b - a)) : 0 < orient a b c := by
  have e : orient a b c = ρ * Complex.normSq (b - a) * Real.sin θ := by
    simp only [orient, h, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.normSq_apply]
    ring
  rw [e]
  exact mul_pos (mul_pos hρ (Complex.normSq_pos.2 (sub_ne_zero.2 hab))) (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)

/-- (WN) for a counterclockwise triangle and a point strictly inside it. -/
theorem winding_triangle_inside {a b c y : ℂ} (h : 0 < orient a b c) (ha : 0 < orient a b y)
    (hb : 0 < orient b c y) (hc : 0 < orient c a y) :
    arg ((b - y) / (a - y)) + arg ((c - y) / (b - y)) + arg ((a - y) / (c - y)) = 2 * π := by
  have hA := angle_sum_triangle h
  have m1 := arg_div_mem_of_orient_pos h
  have m2 := arg_div_mem_of_orient_pos (show 0 < orient b c a by rwa [orient_cycle])
  have m3 := arg_div_mem_of_orient_pos (show 0 < orient c a b by rwa [orient_cycle, orient_cycle])
  have := winding_inside (n := 3) (triPoly a b c) (triPoly_periodic a b c) (y := y) ?_ ?_ ?_
  · rwa [sum_range_three_triPoly a b c fun p q => arg ((q - y) / (p - y))] at this
  · intro k
    rcases triPoly_cases a b c k with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;> rw [e0, e1, e2]
    · exact m2.1
    · exact m3.1
    · exact m1.1
  · simp only [sum_range_succ, sum_range_zero, zero_add]
    simp only [triPoly, Nat.reduceMod, Nat.reduceAdd, if_true, if_false, zero_ne_one, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, one_ne_zero, Nat.cast_ofNat]
    linarith [hA]
  · intro k
    rcases triPoly_cases a b c k with ⟨e0, e1, -⟩ | ⟨e0, e1, -⟩ | ⟨e0, e1, -⟩ <;> rw [e0, e1] <;> assumption

/-- A vertex of a counterclockwise triangle lies on the closed left of every edge line. -/
theorem triPoly_left {a b c : ℂ} (h : 0 < orient a b c) (k j : ℕ) :
    0 ≤ orient (triPoly a b c k) (triPoly a b c (k + 1)) (triPoly a b c j) := by
  have h2 : orient b c a = orient a b c := orient_cycle a b c
  have h3 : orient c a b = orient a b c := by rw [orient_cycle, orient_cycle]
  rcases triPoly_cases a b c j with ⟨e, -, -⟩ | ⟨e, -, -⟩ | ⟨e, -, -⟩ <;> rw [e] <;>
    rcases triPoly_cases a b c k with ⟨e0, e1, -⟩ | ⟨e0, e1, -⟩ | ⟨e0, e1, -⟩ <;> rw [e0, e1] <;>
    simp only [orient_self_left, orient_self_right, h2, h3, le_refl, h.le]

/-- (WN) for a counterclockwise triangle and a point strictly right of one of its edge lines. -/
theorem winding_triangle_outside {a b c y : ℂ} (h : 0 < orient a b c)
    (hy : orient a b y < 0 ∨ orient b c y < 0 ∨ orient c a y < 0) :
    arg ((b - y) / (a - y)) + arg ((c - y) / (b - y)) + arg ((a - y) / (c - y)) = 0 := by
  rw [← sum_range_three_triPoly a b c fun p q => arg ((q - y) / (p - y))]
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, orient (triPoly a b c k₀) (triPoly a b c (k₀ + 1)) y < 0 := by
    rcases hy with hy | hy | hy
    · exact ⟨0, by simpa [triPoly] using hy⟩
    · exact ⟨1, by simpa [triPoly] using hy⟩
    · exact ⟨2, by simpa [triPoly] using hy⟩
  exact winding_outside (triPoly a b c) (triPoly_periodic a b c) (triPoly_left h k₀) hk₀

/-! ## Polygons given by their turns -/

/-- The argument of `r e^{iα}` for `r > 0` and `α ∈ (−π, π]`. -/
theorem arg_ofReal_mul_exp {r α : ℝ} (hr : 0 < r) (h1 : -π < α) (h2 : α ≤ π) :
    arg (r * exp (α * I)) = α := by
  rw [Complex.exp_mul_I]
  exact arg_mul_cos_add_sin_mul_I hr ⟨h1, h2⟩

/-- A closed polygon whose every step is the previous one turned left by `τ k ∈ (0, π)` and scaled by `r k > 0`,
the turns summing to `2π` over a period, has steps `ℓ k e^{iθ k}` as (CT) takes them. -/
theorem steps_of_turns {n : ℕ} (H : ℕ → ℂ) (r τ : ℕ → ℝ) (h01 : H 1 ≠ H 0)
    (hr : ∀ k, 0 < r k) (hturn : ∀ k, H (k + 2) - H (k + 1) = r k * exp (τ k * I) * (H (k + 1) - H k))
    (hτn : ∀ k, τ (k + n) = τ k) (hτs : ∑ k ∈ range n, τ k = 2 * π) :
    ∃ ℓ θ : ℕ → ℝ, (∀ k, 0 < ℓ k) ∧ (∀ k, H (k + 1) - H k = ℓ k * exp (θ k * I)) ∧
      (∀ k, θ (k + 1) = θ k + τ k) ∧ (∀ k, θ (k + n) = θ k + 2 * π) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → ℝ, θ = fun k => arg (H 1 - H 0) + ∑ i ∈ range k, τ i := ⟨_, rfl⟩
  have hstep : ∀ k, H (k + 1) - H k ≠ 0 ∧ H (k + 1) - H k = ‖H (k + 1) - H k‖ * exp (θ k * I) := by
    intro k
    induction k with
    | zero =>
      refine ⟨sub_ne_zero.2 h01, ?_⟩
      rw [hθ]
      simp only [range_zero, sum_empty, add_zero]
      exact (Complex.norm_mul_exp_arg_mul_I _).symm
    | succ k ih =>
      obtain ⟨hne0, he⟩ := ih
      set L := ‖H (k + 1) - H k‖ with hL
      have hθs : θ (k + 1) = θ k + τ k := by rw [hθ]; simp only [sum_range_succ]; ring
      have ht : H (k + 1 + 1) - H (k + 1) = r k * exp (τ k * I) * (H (k + 1) - H k) := hturn k
      have e : H (k + 1 + 1) - H (k + 1) = ((r k * L : ℝ) : ℂ) * exp (θ (k + 1) * I) := by
        rw [ht, he, hθs, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul]
        ring
      have hpos : 0 < r k * L := mul_pos (hr k) (norm_pos_iff.2 hne0)
      have hne : H (k + 1 + 1) - H (k + 1) ≠ 0 := by
        rw [e]
        exact mul_ne_zero (by exact_mod_cast hpos.ne') (Complex.exp_ne_zero _)
      refine ⟨hne, ?_⟩
      have hn : ‖H (k + 1 + 1) - H (k + 1)‖ = r k * L := by
        rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos]
      rw [hn]
      exact e
  have hshift : ∀ k, ∑ i ∈ range n, τ (k + i) = 2 * π := by
    intro k
    induction k with
    | zero => simpa using hτs
    | succ k ih =>
      have e1 := sum_range_succ (fun i => τ (k + i)) n
      have e2 := sum_range_succ' (fun i => τ (k + i)) n
      have e3 : ∑ i ∈ range n, τ (k + (i + 1)) = ∑ i ∈ range n, τ (k + 1 + i) :=
        sum_congr rfl fun i _ => by rw [add_assoc, add_comm 1 i]
      have e4 : τ (k + n) = τ (k + 0) := by rw [hτn, add_zero]
      simp only at e1 e2
      linarith
  refine ⟨fun k => ‖H (k + 1) - H k‖, θ, fun k => norm_pos_iff.2 (hstep k).1, fun k => (hstep k).2,
    fun k => by rw [hθ]; simp only [sum_range_succ]; ring, fun k => ?_⟩
  rw [hθ]
  simp only
  rw [← sum_range_add_sum_Ico _ (show k ≤ k + n by omega), sum_Ico_eq_sum_range, add_tsub_cancel_left,
    hshift k]
  ring

/-- A step of a polygon given by its turns vanishes only if every step does. -/
theorem step_ne_zero_of_turns (H : ℕ → ℂ) (r τ : ℕ → ℝ) (hr : ∀ k, 0 < r k)
    (hturn : ∀ k, H (k + 2) - H (k + 1) = r k * exp (τ k * I) * (H (k + 1) - H k)) {k₀ : ℕ}
    (h0 : H (k₀ + 1) ≠ H k₀) (k : ℕ) : H (k + 1) ≠ H k := by
  have hc : ∀ k, (r k : ℂ) * exp (τ k * I) ≠ 0 := fun k =>
    mul_ne_zero (by exact_mod_cast (hr k).ne') (Complex.exp_ne_zero _)
  have fwd : ∀ k, H (k + 1) ≠ H k → H (k + 2) ≠ H (k + 1) := fun k h => by
    rw [← sub_ne_zero, hturn k]
    exact mul_ne_zero (hc k) (sub_ne_zero.2 h)
  have bwd : ∀ k, H (k + 2) ≠ H (k + 1) → H (k + 1) ≠ H k := fun k h e => by
    rw [← sub_ne_zero, hturn k, e, sub_self, mul_zero] at h
    exact h rfl
  rcases le_total k₀ k with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simpa using h0
    | succ d ih => exact fwd (k₀ + d) (ih (by omega))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction d generalizing k with
    | zero => simpa using h0
    | succ d ih => exact bwd k (ih (k + 1) (by rw [show k + 1 + d = k + (d + 1) by ring]; exact h0))

theorem periodic_mul {n : ℕ} (H : ℕ → ℂ) (hH : ∀ k, H (k + n) = H k) (k q : ℕ) : H (k + n * q) = H k := by
  induction q with
  | zero => simp
  | succ q ih => rw [mul_add, mul_one, ← add_assoc, hH, ih]

/-- (CT) as (WN) takes it: every vertex lies on the closed left of every edge line. -/
theorem convex_turn_left {n : ℕ} (H : ℕ → ℂ) (ℓ θ : ℕ → ℝ) (hH : ∀ k, H (k + n) = H k)
    (hℓ : ∀ k, 0 < ℓ k) (hstep : ∀ k, H (k + 1) - H k = ℓ k * exp (θ k * I))
    (hθ : ∀ k, θ k < θ (k + 1)) (hπ : ∀ k, θ (k + 1) < θ k + π) (h2π : ∀ k, θ (k + n) = θ k + 2 * π)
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
  set t := (j + n * k - k) % n
  have ht : t < n := Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
  rcases Nat.lt_or_ge t 2 with h2 | h2
  · interval_cases t
    · simp [orient_self_left]
    · simp [orient_self_right]
  · exact (convex_turn H ℓ θ hH hℓ hstep hθ hπ h2π (by omega) (by omega)).le

/-- (CT) for a closed polygon given by its turns: every vertex lies strictly left of every edge line but the two
edges at that vertex. -/
theorem convex_of_turns {n : ℕ} (H : ℕ → ℂ) (r τ : ℕ → ℝ) (hH : ∀ k, H (k + n) = H k) (h01 : H 1 ≠ H 0)
    (hr : ∀ k, 0 < r k) (hturn : ∀ k, H (k + 2) - H (k + 1) = r k * exp (τ k * I) * (H (k + 1) - H k))
    (hτ0 : ∀ k, 0 < τ k) (hτπ : ∀ k, τ k < π) (hτn : ∀ k, τ (k + n) = τ k)
    (hτs : ∑ k ∈ range n, τ k = 2 * π) {k j : ℕ} (hkj : k + 2 ≤ j) (hjn : j < k + n) :
    0 < orient (H k) (H (k + 1)) (H j) := by
  obtain ⟨ℓ, θ, hℓ, hstep, hθ, h2π⟩ := steps_of_turns H r τ h01 hr hturn hτn hτs
  exact convex_turn H ℓ θ hH hℓ hstep (fun k => by rw [hθ]; linarith [hτ0 k])
    (fun k => by rw [hθ]; linarith [hτπ k]) h2π hkj hjn

/-- The interior angle at a vertex of a polygon given by its turns is `π` minus the turn there. -/
theorem interior_angle_of_turn {a b c : ℂ} {r τ : ℝ} (hr : 0 < r) (hτ0 : 0 < τ) (hτπ : τ < π) (hab : b ≠ a)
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

/-- (WN) inside, for a closed polygon given by its turns: a point strictly left of every edge winds `2π`. -/
theorem winding_turns_inside {n : ℕ} (H : ℕ → ℂ) (r τ : ℕ → ℝ) (hH : ∀ k, H (k + n) = H k)
    (hr : ∀ k, 0 < r k) (hturn : ∀ k, H (k + 2) - H (k + 1) = r k * exp (τ k * I) * (H (k + 1) - H k))
    (hτ0 : ∀ k, 0 < τ k) (hτπ : ∀ k, τ k < π) (hτs : ∑ k ∈ range n, τ k = 2 * π) {y : ℂ}
    (hy : ∀ k, 0 < orient (H k) (H (k + 1)) y) :
    ∑ k ∈ range n, arg ((H (k + 1) - y) / (H k - y)) = 2 * π := by
  have hne : ∀ k, H (k + 1) ≠ H k := fun k e => by
    have := hy k
    rw [e, orient_same] at this
    exact lt_irrefl _ this
  have hI : ∀ k, arg ((H k - H (k + 1)) / (H (k + 2) - H (k + 1))) = π - τ k := fun k =>
    interior_angle_of_turn (hr k) (hτ0 k) (hτπ k) (hne k) (hturn k)
  refine winding_inside H hH (fun k => by rw [hI]; linarith [hτπ k]) ?_ hy
  rw [sum_congr rfl fun k _ => hI k, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hτs]
  ring

/-- (WN) outside, for a closed polygon given by its turns: a point strictly right of an edge line winds 0. -/
theorem winding_turns_outside {n : ℕ} (H : ℕ → ℂ) (r τ : ℕ → ℝ) (hH : ∀ k, H (k + n) = H k)
    (hr : ∀ k, 0 < r k) (hturn : ∀ k, H (k + 2) - H (k + 1) = r k * exp (τ k * I) * (H (k + 1) - H k))
    (hτ0 : ∀ k, 0 < τ k) (hτπ : ∀ k, τ k < π) (hτn : ∀ k, τ (k + n) = τ k)
    (hτs : ∑ k ∈ range n, τ k = 2 * π) {y : ℂ} {k₀ : ℕ} (hy : orient (H k₀) (H (k₀ + 1)) y < 0) :
    ∑ k ∈ range n, arg ((H (k + 1) - y) / (H k - y)) = 0 := by
  have h0 : H (k₀ + 1) ≠ H k₀ := fun e => by
    rw [e, orient_same] at hy
    exact lt_irrefl _ hy
  obtain ⟨ℓ, θ, hℓ, hstep, hθ, h2π⟩ :=
    steps_of_turns H r τ (step_ne_zero_of_turns H r τ hr hturn h0 0) hr hturn hτn hτs
  exact winding_outside H hH (convex_turn_left H ℓ θ hH hℓ hstep (fun k => by rw [hθ]; linarith [hτ0 k])
    (fun k => by rw [hθ]; linarith [hτπ k]) h2π k₀) hy

end

end FixedSep.ConvexTurn
