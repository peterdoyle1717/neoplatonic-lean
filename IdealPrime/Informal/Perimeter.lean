import IdealPrime.Turning
import IdealPrime.Sampled
import IdealPrime.CuspAny

/-!
# Perimeter is monotone on nested convex polygons

The background fact that §§3–4 of the informal proof cite ("perimeter is monotone on nested convex sets"), proved by
the support function. G1 spec `notes/g1-specs/2026-11-06-informal-design.md` §6 R2.

For a `ConvexAround` polygon `b`, `sdir b k` is a continuous lift of the direction of side `k` (nondecreasing, steps
below `π`, `2π` per period), and `cross (b k) (cis θ)` is the support function of the vertex `b k` in the outward
normal `cis (θ - π/2)`. On `[sdir b k, sdir b (k+1)]` the support function of the polygon is that of the vertex
`b (k+1)` (`cross_le_vertex`), and `∫ cross p (cis θ) dθ = dot p (cis α) - dot p (cis β)` sums to the perimeter
(`perim_eq_sum`). So the integral of the support function over a period is the perimeter, and a polygon inside
another has the smaller support function, hence the smaller perimeter (`perim_mono`).
-/

namespace IdealPrime

open Complex Finset FixedSep.ConvexTurn
open scoped Real

noncomputable section

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

/-! ## Turning, for any `ConvexAround` (the proofs of `Turning.lean`, which use only these fields) -/

theorem pside_ne (j : ℕ) : pside b j ≠ 0 := by
  intro h
  have := hb.inside j
  have e : b (j + 1) = b j := sub_eq_zero.1 h
  simp only [orient, e, sub_self, Complex.zero_re, Complex.zero_im, zero_mul] at this
  exact lt_irrefl _ this

/-- **Turns are in `[0, π)`.** -/
theorem turnAt_mem (j : ℕ) : 0 ≤ turnAt b j ∧ turnAt b j < π := by
  have hd0 := hb.pside_ne j
  have hd1 := hb.pside_ne (j + 1)
  set r := pside b (j + 1) / pside b j with hr
  have hrd : pside b (j + 1) = r * pside b j := by rw [hr]; field_simp
  have hcv := hb.convex j (j + 2)
  have him : 0 ≤ r.im := by
    have e : orient (b j) (b (j + 1)) (b (j + 2)) = Complex.normSq (pside b j) * r.im := by
      have e2 : b (j + 2) = b (j + 1) + r * pside b j := by rw [← hrd]; simp only [pside]; ring
      rw [e2]
      simp only [orient, pside, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [e] at hcv
    exact nonneg_of_mul_nonneg_right (by linarith) (Complex.normSq_pos.2 hd0)
  refine ⟨arg_nonneg_iff.2 him, lt_of_le_of_ne (arg_le_pi _) fun hpi => ?_⟩
  obtain ⟨hre, him0⟩ := arg_eq_pi_iff.1 hpi
  rw [← hr] at hre him0
  have h1 := hb.inside j
  have h2 := hb.inside (j + 1)
  have e2 : b (j + 2) = b (j + 1) + r * pside b j := by rw [← hrd]; simp only [pside]; ring
  rw [e2] at h2
  have e3 : orient (b (j + 1)) (b (j + 1) + r * pside b j) 0 = r.re * orient (b j) (b (j + 1)) 0 := by
    simp only [orient, pside, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, him0, Complex.zero_re, Complex.zero_im]
    ring
  rw [e3] at h2
  have := mul_neg_of_neg_of_pos hre h1
  linarith

theorem dirFrom_mono (a : ℕ) : Monotone (dirFrom b a) :=
  monotone_nat_of_le_succ fun k => by rw [dirFrom_succ]; linarith [(hb.turnAt_mem (a + k)).1]

theorem dirFrom_nonneg (a k : ℕ) : 0 ≤ dirFrom b a k := by
  have := hb.dirFrom_mono a (Nat.zero_le k); simpa [dirFrom] using this

/-- The angle `δ j` between `b j` and the side leaving it is in `(0, π)`. -/
theorem delta_mem (j : ℕ) : 0 < arg (pside b j / b j) ∧ arg (pside b j / b j) < π := by
  apply arg_mem_of_im_pos
  have h := hb.inside j
  rw [orient_zero] at h
  have hn := Complex.normSq_pos.2 (hb.ne_zero j)
  have e : (pside b j / b j).im = cross (b j) (b (j + 1)) / Complex.normSq (b j) := by
    rw [Complex.div_im]; simp only [cross, pside, Complex.sub_re, Complex.sub_im]; field_simp; ring
  rw [e]; exact div_pos h hn

/-- The exact turn identity: `turnAt b j = δ (j+1) + arg (b (j+1) / b j) − δ j`. -/
theorem turnAt_eq (j : ℕ) :
    turnAt b j = arg (pside b (j + 1) / b (j + 1)) + arg (b (j + 1) / b j) - arg (pside b j / b j) := by
  have hp0 := hb.pside_ne j
  have hp1 := hb.pside_ne (j + 1)
  have hc0 := hb.ne_zero j
  have hc1 := hb.ne_zero (j + 1)
  have e : pside b (j + 1) / pside b j = (pside b (j + 1) / b (j + 1)) * (b (j + 1) / b j) * (pside b j / b j)⁻¹ := by
    field_simp
  have hA : (turnAt b j : Real.Angle) =
      ((arg (pside b (j + 1) / b (j + 1)) + arg (b (j + 1) / b j) - arg (pside b j / b j) : ℝ) : Real.Angle) := by
    simp only [turnAt]
    rw [e, arg_mul_coe_angle (mul_ne_zero (div_ne_zero hp1 hc1) (div_ne_zero hc1 hc0))
      (inv_ne_zero (div_ne_zero hp0 hc0)), arg_mul_coe_angle (div_ne_zero hp1 hc1) (div_ne_zero hc1 hc0),
      arg_inv_coe_angle]
    simp only [Real.Angle.coe_sub, Real.Angle.coe_add]; abel
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hA
  have t := hb.turnAt_mem j
  have d1 := hb.delta_mem (j + 1)
  have d0 := hb.delta_mem j
  have a1 := hb.step_mem j
  have hpi := Real.pi_pos
  have hk1 : (k : ℝ) < 1 := by nlinarith
  have hk2 : (-1 : ℝ) < k := by nlinarith
  have hk0 : k = 0 := by
    have : k < 1 := by exact_mod_cast hk1
    have : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0, Int.cast_zero, mul_zero] at hk
  linarith

/-- **The turns of one period sum to `2π`.** -/
theorem turn_sum (a : ℕ) : ∑ i ∈ range M, turnAt b (a + i) = 2 * π := by
  have hδ : ∀ j, arg (pside b (j + M) / b (j + M)) = arg (pside b j / b j) := fun j => by
    simp only [pside, show j + M + 1 = (j + 1) + M by omega, hb.periodic]
  rw [sum_congr rfl fun i _ => hb.turnAt_eq (a + i)]
  have e : ∀ i, arg (pside b (a + i + 1) / b (a + i + 1)) + arg (b (a + i + 1) / b (a + i)) -
      arg (pside b (a + i) / b (a + i)) =
      (arg (pside b (a + (i + 1)) / b (a + (i + 1))) - arg (pside b (a + i) / b (a + i))) +
        arg (b (a + i + 1) / b (a + i)) := fun i => by rw [show a + i + 1 = a + (i + 1) by omega]; ring
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib,
    sum_range_sub (fun i => arg (pside b (a + i) / b (a + i))), add_zero, hδ, sub_self, zero_add]
  -- the winding, started at `a`
  have hw := hb.wind
  have hper : ∀ k, arg (b (k + M + 1) / b (k + M)) = arg (b (k + 1) / b k) := fun k => by
    rw [show k + M + 1 = (k + 1) + M by omega, hb.periodic, hb.periodic]
  have hs := sum_range_add_period (f := fun k => arg (b (k + 1) / b k)) hper a
  have hs2 : ∑ j ∈ range (a + M), arg (b (j + 1) / b j) =
      ∑ j ∈ range a, arg (b (j + 1) / b j) + ∑ i ∈ range M, arg (b (a + i + 1) / b (a + i)) := by
    rw [sum_range_add]
  rw [hs2, hw] at hs
  linarith

/-- **Every side is the first one, scaled and turned by its direction.** -/
theorem side_dir (a k : ℕ) : pside b (a + k) =
    ((‖pside b (a + k)‖ / ‖pside b a‖ : ℝ) : ℂ) * pside b a * cis (dirFrom b a k) := by
  have hn : ∀ j, ‖pside b j‖ ≠ 0 := fun j => norm_ne_zero_iff.2 (hb.pside_ne j)
  induction k with
  | zero =>
    simp only [add_zero, dirFrom, range_zero, sum_empty, div_self (hn a)]
    rw [show cis 0 = 1 from Complex.ext (by simp [cis]) (by simp [cis])]; push_cast; ring
  | succ k ih =>
    have hk0 : (‖pside b (a + k)‖ : ℂ) ≠ 0 := by exact_mod_cast hn (a + k)
    have ha0 : (‖pside b a‖ : ℂ) ≠ 0 := by exact_mod_cast hn a
    have hr' : pside b (a + (k + 1)) = pside b (a + k) *
        (((‖pside b (a + (k + 1))‖ / ‖pside b (a + k)‖ : ℝ) : ℂ) * cis (turnAt b (a + k))) := by
      have hr := polar (pside b (a + k + 1) / pside b (a + k))
      rw [norm_div] at hr
      simp only [turnAt]
      rw [show a + (k + 1) = a + k + 1 by omega, ← hr]
      field_simp [hb.pside_ne (a + k)]
    rw [dirFrom_succ, cis_add]
    nth_rewrite 1 [hr']
    nth_rewrite 1 [ih]
    push_cast
    field_simp


/-! ## The side directions -/

end ConvexAround

/-- The direction of side `k`, lifted: `arg` of side `0` plus the turns before `k`. -/
def sdir (b : ℕ → ℂ) (k : ℕ) : ℝ := arg (pside b 0) + dirFrom b 0 k

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

theorem pside_polar (k : ℕ) : pside b k = (‖pside b k‖ : ℂ) * cis (sdir b k) := by
  have h := hb.side_dir 0 k
  rw [zero_add] at h
  have h0 : (‖pside b 0‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hb.pside_ne 0)
  calc pside b k = ((‖pside b k‖ / ‖pside b 0‖ : ℝ) : ℂ) * pside b 0 * cis (dirFrom b 0 k) := h
    _ = ((‖pside b k‖ / ‖pside b 0‖ : ℝ) : ℂ) * ((‖pside b 0‖ : ℂ) * cis (arg (pside b 0))) *
        cis (dirFrom b 0 k) := by rw [← polar]
    _ = (‖pside b k‖ : ℂ) * cis (sdir b k) := by rw [sdir, cis_add]; push_cast; field_simp

theorem sdir_mono : Monotone (sdir b) := fun _ _ h => by
  simp only [sdir]; linarith [hb.dirFrom_mono 0 h]

theorem sdir_succ (k : ℕ) : sdir b (k + 1) = sdir b k + turnAt b k := by
  simp only [sdir, dirFrom_succ, zero_add]; ring

theorem sdir_succ_lt (k : ℕ) : sdir b (k + 1) < sdir b k + π := by
  rw [hb.sdir_succ]; linarith [(hb.turnAt_mem k).2]

theorem sdir_period (k : ℕ) : sdir b (k + M) = sdir b k + 2 * π := by
  have h := hb.turn_sum k
  simp only [sdir, dirFrom, sum_range_add, zero_add] at h ⊢
  rw [h]; ring

end ConvexAround

/-! ## The support function -/

/-- The support function of the polygon, in the outward normal `cis (θ - π/2)` of a side of direction `θ`. -/
def supp (b : ℕ → ℂ) (M : ℕ) (θ : ℝ) : ℝ :=
  if h : 0 < M then (range M).sup' (nonempty_range_iff.2 h.ne') (fun k => cross (b k) (cis θ)) else 0

theorem cross_cis_eq (p : ℂ) (θ : ℝ) : cross p (cis θ) = p.re * Real.sin θ - p.im * Real.cos θ := by
  simp only [cross, cis]

theorem dot_cis (p : ℂ) (θ : ℝ) : dot p (cis θ) = p.re * Real.cos θ + p.im * Real.sin θ := by
  simp only [dot, cis]

theorem continuous_cross_cis (p : ℂ) : Continuous fun θ => cross p (cis θ) := by
  simp only [cross_cis_eq]; fun_prop

/-- `∫_α^β cross p (cis θ) dθ = dot p (cis α) - dot p (cis β)`. -/
theorem integral_cross_cis (p : ℂ) (α β : ℝ) :
    ∫ θ in α..β, cross p (cis θ) = dot p (cis α) - dot p (cis β) := by
  simp only [cross_cis_eq, dot_cis]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin, integral_cos]
  ring

/-- The sine identity behind the normal cone: `sin Δ · cis (a + t) = sin (Δ - t) · cis a + sin t · cis (a + Δ)`,
read through `cross p`. -/
theorem cross_cis_comb (p : ℂ) (a t Δ : ℝ) :
    Real.sin Δ * cross p (cis (a + t)) =
      Real.sin (Δ - t) * cross p (cis a) + Real.sin t * cross p (cis (a + Δ)) := by
  simp only [cross_cis_eq, Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub]; ring

theorem cis_add_int_mul_two_pi (x : ℝ) (n : ℤ) : cis (x + n * (2 * π)) = cis x := by
  apply Complex.ext <;> simp [cis, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

theorem periodic_mod (k : ℕ) : b (k % M) = b k := by
  conv_rhs => rw [← Nat.mod_add_div k M]
  induction k / M with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, hb.periodic, ih]

/-- The edge inequality in the side's normal: `orient (b j) (b (j+1)) z = ‖side‖ (cross (b j) e - cross z e)`. -/
theorem orient_eq (j : ℕ) (z : ℂ) :
    orient (b j) (b (j + 1)) z =
      ‖pside b j‖ * (cross (b j) (cis (sdir b j)) - cross z (cis (sdir b j))) := by
  have h := hb.pside_polar j
  have hre : b (j + 1) - b j = (‖pside b j‖ : ℂ) * cis (sdir b j) := h
  have e1 : (b (j + 1)).re = (b j).re + ‖pside b j‖ * Real.cos (sdir b j) := by
    have := congrArg Complex.re hre; simp [cis] at this; linarith
  have e2 : (b (j + 1)).im = (b j).im + ‖pside b j‖ * Real.sin (sdir b j) := by
    have := congrArg Complex.im hre; simp [cis] at this; linarith
  simp only [orient, cross_cis_eq, Complex.sub_re, Complex.sub_im, e1, e2]; ring

theorem cross_succ (j : ℕ) : cross (b (j + 1)) (cis (sdir b j)) = cross (b j) (cis (sdir b j)) := by
  have h := hb.orient_eq j (b (j + 1))
  rw [orient_self_right] at h
  have hn : ‖pside b j‖ ≠ 0 := norm_ne_zero_iff.2 (hb.pside_ne j)
  have := (mul_eq_zero.1 h.symm).resolve_left hn
  linarith

theorem cross_le_side {z : ℂ} (hz : Contains b M z) (j : ℕ) :
    cross z (cis (sdir b j)) ≤ cross (b j) (cis (sdir b j)) := by
  have h := hz j
  rw [hb.orient_eq] at h
  have hn : 0 < ‖pside b j‖ := norm_pos_iff.2 (hb.pside_ne j)
  have := (mul_nonneg_iff_of_pos_left hn).1 h
  linarith

/-- **The normal cone.** Between the directions of sides `k` and `k + 1`, the support function of a point of the
polygon is at most that of the vertex `b (k + 1)`. -/
theorem cross_le_vertex {z : ℂ} (hz : Contains b M z) {k : ℕ} {θ : ℝ} (h1 : sdir b k ≤ θ)
    (h2 : θ ≤ sdir b (k + 1)) : cross z (cis θ) ≤ cross (b (k + 1)) (cis θ) := by
  set a := sdir b k
  set Δ := sdir b (k + 1) - a
  set t := θ - a
  have hΔ : Δ < π := by have := hb.sdir_succ_lt k; simp only [Δ, a]; linarith
  have hθ : θ = a + t := by simp only [t]; ring
  have hk1 : sdir b (k + 1) = a + Δ := by simp only [Δ]; ring
  have hza := hb.cross_le_side hz k
  have hzb := hb.cross_le_side hz (k + 1)
  rw [← hb.cross_succ k] at hza
  rcases eq_or_lt_of_le (show 0 ≤ t by simp only [t]; linarith) with ht0 | ht0
  · rw [hθ, ← ht0, add_zero]
    exact hza
  have hΔt : t ≤ Δ := by simp only [t, Δ]; linarith
  have hsΔ : 0 < Real.sin Δ := Real.sin_pos_of_pos_of_lt_pi (by linarith) hΔ
  have hs1 : 0 ≤ Real.sin (Δ - t) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0.le (by linarith)
  have ez := cross_cis_comb z a t Δ
  have eb := cross_cis_comb (b (k + 1)) a t Δ
  rw [← hk1] at ez eb
  rw [hθ]
  refine le_of_mul_le_mul_left ?_ hsΔ
  rw [ez, eb]
  exact add_le_add (mul_le_mul_of_nonneg_left hza hs1) (mul_le_mul_of_nonneg_left hzb hs2)

/-- Every direction lies, up to a period, between two consecutive side directions. -/
theorem exists_cone (θ : ℝ) : ∃ k : ℕ, ∃ θ' : ℝ, cis θ' = cis θ ∧ sdir b k ≤ θ' ∧ θ' ≤ sdir b (k + 1) := by
  have hpi := Real.pi_pos
  set n := ⌊(θ - sdir b 0) / (2 * π)⌋
  set θ' := θ - n * (2 * π)
  have hlo : sdir b 0 ≤ θ' := by
    have := Int.floor_le ((θ - sdir b 0) / (2 * π))
    rw [le_div_iff₀ (by positivity)] at this; simp only [θ', n]; linarith
  have hhi : θ' < sdir b 0 + 2 * π := by
    have := Int.lt_floor_add_one ((θ - sdir b 0) / (2 * π))
    rw [div_lt_iff₀ (by positivity)] at this; simp only [θ', n]; linarith
  have hex : ∃ k, θ' < sdir b (k + 1) := ⟨M - 1, by
    rw [Nat.sub_add_cancel hb.pos, show M = 0 + M by ring, hb.sdir_period]; linarith⟩
  classical
  refine ⟨Nat.find hex, θ', ?_, ?_, (Nat.find_spec hex).le⟩
  · rw [show θ = θ' + n * (2 * π) by simp only [θ']; ring, cis_add_int_mul_two_pi]
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0]; exact hlo
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [Nat.sub_add_cancel h0] at this; linarith

theorem cross_le_supp {z : ℂ} (hz : Contains b M z) (θ : ℝ) : cross z (cis θ) ≤ supp b M θ := by
  obtain ⟨k, θ', he, h1, h2⟩ := hb.exists_cone θ
  have hs : supp b M θ = supp b M θ' := by simp only [supp, he]
  rw [hs, ← he, supp, dif_pos hb.pos]
  refine (hb.cross_le_vertex hz h1 h2).trans ?_
  rw [← hb.periodic_mod (k + 1)]
  exact le_sup' (fun j => cross (b j) (cis θ')) (mem_range.2 (Nat.mod_lt _ hb.pos))

theorem supp_eq {k : ℕ} {θ : ℝ} (h1 : sdir b k ≤ θ) (h2 : θ ≤ sdir b (k + 1)) :
    supp b M θ = cross (b (k + 1)) (cis θ) := by
  refine le_antisymm ?_ (hb.cross_le_supp (contains_vertex hb (k + 1)) θ)
  rw [supp, dif_pos hb.pos]
  exact sup'_le _ _ fun j _ => hb.cross_le_vertex (contains_vertex hb j) h1 h2

theorem continuous_supp : Continuous (supp b M) := by
  have : supp b M = fun θ => (range M).sup' (nonempty_range_iff.2 hb.pos.ne') (fun k => cross (b k) (cis θ)) := by
    funext θ; rw [supp, dif_pos hb.pos]
  rw [this]
  exact Continuous.finset_sup'_apply _ fun k _ => continuous_cross_cis (b k)

theorem supp_periodic : Function.Periodic (supp b M) (2 * π) := fun θ => by
  simp only [supp, cis_add_two_pi]

/-- **The perimeter as a sum of vertex terms.** -/
theorem perim_eq_sum : perim b M =
    ∑ j ∈ range M, (dot (b (j + 1)) (cis (sdir b j)) - dot (b (j + 1)) (cis (sdir b (j + 1)))) := by
  set f : ℕ → ℝ := fun j => dot (b j) (cis (sdir b j))
  have hshift : ∑ j ∈ range M, f (j + 1) = ∑ j ∈ range M, f j := by
    have hf : f M = f 0 := by
      simp only [f]; rw [show M = 0 + M by ring, hb.periodic, hb.sdir_period, cis_add_two_pi]
    have h1 := sum_range_succ f M
    have h2 := sum_range_succ' f M
    linarith
  rw [sum_sub_distrib, show ∑ j ∈ range M, dot (b (j + 1)) (cis (sdir b (j + 1))) = ∑ j ∈ range M, f (j + 1)
    from rfl, hshift, ← sum_sub_distrib, perim]
  refine sum_congr rfl fun j _ => ?_
  have h := hb.pside_polar j
  have hre : b (j + 1) - b j = (‖pside b j‖ : ℂ) * cis (sdir b j) := h
  have e1 : (b (j + 1)).re = (b j).re + ‖pside b j‖ * Real.cos (sdir b j) := by
    have := congrArg Complex.re hre; simp [cis] at this; linarith
  have e2 : (b (j + 1)).im = (b j).im + ‖pside b j‖ * Real.sin (sdir b j) := by
    have := congrArg Complex.im hre; simp [cis] at this; linarith
  simp only [f, dot_cis, e1, e2]
  have := Real.sin_sq_add_cos_sq (sdir b j)
  rw [show ‖b (j + 1) - b j‖ = ‖pside b j‖ from rfl]
  linear_combination (-‖pside b j‖) * this

theorem integral_supp : ∫ θ in sdir b 0..sdir b 0 + 2 * π, supp b M θ = perim b M := by
  rw [show sdir b 0 + 2 * π = sdir b M by rw [show M = 0 + M by ring, hb.sdir_period],
    ← intervalIntegral.sum_integral_adjacent_intervals fun k _ => hb.continuous_supp.intervalIntegrable _ _,
    hb.perim_eq_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← integral_cross_cis]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le (hb.sdir_mono (Nat.le_succ k))] at hθ
  exact hb.supp_eq hθ.1 hθ.2

end ConvexAround

/-- **Perimeter is monotone on nested convex polygons** (the fact cited in §3, Lemma 3.2, and §4, Lemma 4.1 and
Step 1): a convex polygon `c` whose vertices lie in the convex polygon `b`, both around `0`, has the smaller
perimeter. -/
theorem perim_mono {b c : ℕ → ℂ} {M m : ℕ} (hb : ConvexAround b M) (hc : ConvexAround c m)
    (hcb : ∀ j, Contains b M (c j)) : perim c m ≤ perim b M := by
  rw [hc.perim_eq_sum, ← hb.integral_supp,
    (hb.supp_periodic).intervalIntegral_add_eq (sdir b 0) (sdir c 0),
    show sdir c 0 + 2 * π = sdir c m by rw [show m = 0 + m by ring, hc.sdir_period],
    ← intervalIntegral.sum_integral_adjacent_intervals fun k _ => hb.continuous_supp.intervalIntegrable _ _]
  refine sum_le_sum fun j _ => ?_
  rw [← integral_cross_cis]
  exact intervalIntegral.integral_mono_on (hc.sdir_mono (Nat.le_succ j))
    ((continuous_cross_cis _).intervalIntegrable _ _) (hb.continuous_supp.intervalIntegrable _ _)
    fun θ _ => hb.cross_le_supp (hcb (j + 1)) θ

/-- **Strict monotonicity.** If moreover some vertex of `b` lies strictly outside a side line of `c`, the perimeter of
`c` is strictly smaller (the rigidity "nested convex curves of equal perimeter coincide", in the form §3 uses). -/
theorem perim_lt {b c : ℕ → ℂ} {M m : ℕ} (hb : ConvexAround b M) (hc : ConvexAround c m)
    (hcb : ∀ j, Contains b M (c j)) {j k : ℕ} (hout : orient (c j) (c (j + 1)) (b k) < 0) :
    perim c m < perim b M := by
  have hpi := Real.pi_pos
  have hle : ∀ θ, supp c m θ ≤ supp b M θ := fun θ => by
    rw [supp, dif_pos hc.pos]
    exact sup'_le _ _ fun i _ => hb.cross_le_supp (hcb i) θ
  have hper : ∀ (f : ℕ → ℂ) (n : ℕ) (hf : ConvexAround f n),
      ∫ θ in sdir c j..sdir c j + 2 * π, supp f n θ = perim f n := fun f n hf => by
    rw [hf.supp_periodic.intervalIntegral_add_eq (sdir c j) (sdir f 0), hf.integral_supp]
  rw [← hper c m hc, ← hper b M hb]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith)
    hc.continuous_supp.continuousOn hb.continuous_supp.continuousOn (fun θ _ => hle θ)
    ⟨sdir c j, ⟨le_rfl, by linarith⟩, ?_⟩
  rw [hc.supp_eq le_rfl (hc.sdir_mono (Nat.le_succ j)), hc.cross_succ]
  have h := hc.orient_eq j (b k)
  have hn : 0 < ‖pside c j‖ := norm_pos_iff.2 (hc.pside_ne j)
  have h1 : cross (c j) (cis (sdir c j)) < cross (b k) (cis (sdir c j)) := by
    by_contra hh; push Not at hh
    have : 0 ≤ ‖pside c j‖ * (cross (c j) (cis (sdir c j)) - cross (b k) (cis (sdir c j))) :=
      mul_nonneg hn.le (by linarith)
    linarith
  exact h1.trans_le (hb.cross_le_supp (hb.contains_vertex k) _)

/-! ## Translation, and polygons around another point -/

theorem orient_sub_zero (a b y : ℂ) : orient (a - y) (b - y) 0 = orient a b y := by
  simp only [orient, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im]; ring

theorem perim_sub (b : ℕ → ℂ) (M : ℕ) (y : ℂ) : perim (fun k => b k - y) M = perim b M := by
  simp only [perim, sub_sub_sub_cancel_right]

theorem contains_sub {b : ℕ → ℂ} {M : ℕ} {y z : ℂ} :
    Contains (fun k => b k - y) M (z - y) ↔ Contains b M z := by
  simp only [Contains, orient_translate]

/-- A closed polygon with every vertex on the closed left of every side, a point `y` strictly left of every side, and
no vertex repeated within a period is convex around `y`. -/
theorem around_of_loop {c : ℕ → ℂ} {L : ℕ} (y : ℂ) (hL : 0 < L) (hper : ∀ k, c (k + L) = c k)
    (hin : ∀ k, 0 < orient (c k) (c (k + 1)) y) (hcv : ∀ k t, 0 ≤ orient (c k) (c (k + 1)) (c t))
    (hinj : ∀ s t, s < t → t < s + L → c s ≠ c t) : ConvexAround (fun k => c k - y) L := by
  have hl : ConvexLoop (fun k => c k - y) L :=
    ⟨hL, fun k => by show c (k + L) - y = c k - y; rw [hper], fun k => by simp only [orient_sub_zero]; exact hin k,
      fun k t => by simp only [orient_translate]; exact hcv k t⟩
  obtain ⟨k₀, hk₀, hmax⟩ := exists_max_image (range L) (fun j => ‖c j - y‖) (nonempty_range_iff.2 hL.ne')
  have hmod : ∀ k, c (k % L) = c k := fun k => by
    conv_rhs => rw [← Nat.mod_add_div k L]
    induction k / L with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
  refine hl.toConvexAround (k₀ := k₀) (fun k => ?_) (fun i hi1 hi2 heq => ?_)
  · show ‖c k - y‖ ≤ ‖c k₀ - y‖; rw [← hmod k]; exact hmax _ (mem_range.2 (Nat.mod_lt _ hL))
  · exact hinj k₀ i hi1 hi2 (sub_left_inj.1 heq).symm

/-! ## The cap fact (§3, Lemma 3.2) -/

theorem orient_mid_zero (a x : ℂ) : orient a 0 x = cross x a := by
  simp only [orient, cross, zero_sub, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im]; ring

theorem orient_first_zero (a x : ℂ) : orient 0 a x = cross a x := by
  simp only [orient, cross, Complex.zero_re, Complex.zero_im, sub_zero]

theorem orient_smul (a b w : ℂ) (τ : ℝ) :
    orient a b ((τ : ℂ) * w) = orient a b 0 + τ * cross (b - a) w := by
  simp only [orient, cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im]; ring

theorem mod_succ_mod (k M : ℕ) : (k + 1) % M = (k % M + 1) % M := by
  exact ((Nat.mod_modEq k M).add_right 1).symm

/-- The polygon `b j, b (j+1), …, b (j+n), 0`, of period `n + 2`. -/
def capK (b : ℕ → ℂ) (j n t : ℕ) : ℂ := if t % (n + 2) ≤ n then b (j + t % (n + 2)) else 0

theorem capK_congr {b : ℕ → ℂ} {j n s t : ℕ} (h : s % (n + 2) = t % (n + 2)) : capK b j n s = capK b j n t := by
  simp only [capK, h]

theorem capK_mod (b : ℕ → ℂ) (j n t : ℕ) : capK b j n (t % (n + 2)) = capK b j n t :=
  capK_congr (Nat.mod_mod _ _)

theorem capK_low (b : ℕ → ℂ) {j n r : ℕ} (hr : r ≤ n) : capK b j n r = b (j + r) := by
  simp only [capK, Nat.mod_eq_of_lt (show r < n + 2 by omega), hr, if_true]

theorem capK_last (b : ℕ → ℂ) (j n : ℕ) : capK b j n (n + 1) = 0 := by
  simp only [capK, Nat.mod_eq_of_lt (show n + 1 < n + 2 by omega)]; simp

theorem capK_wrap (b : ℕ → ℂ) (j n : ℕ) : capK b j n (n + 1 + 1) = b j := by
  rw [← capK_mod, show n + 1 + 1 = n + 2 by ring, Nat.mod_self, capK_low b (Nat.zero_le n), add_zero]

theorem capK_cases (b : ℕ → ℂ) (j n t : ℕ) : capK b j n t = 0 ∨ ∃ u ≤ n, capK b j n t = b (j + u) := by
  rw [← capK_mod]
  rcases Nat.lt_or_ge n (t % (n + 2)) with h | h
  · left; rw [show t % (n + 2) = n + 1 by have := Nat.mod_lt t (show 0 < n + 2 by omega); omega, capK_last]
  · exact Or.inr ⟨_, h, capK_low b h⟩

theorem perim_capK (b : ℕ → ℂ) (j n : ℕ) :
    perim (capK b j n) (n + 2) = arcLen b j (j + n) + ‖b (j + n)‖ + ‖b j‖ := by
  rw [perim, show n + 2 = n + 1 + 1 by ring, sum_range_succ, sum_range_succ, capK_wrap, capK_last,
    capK_low b le_rfl, arcLen, sum_Ico_eq_sum_range, show j + n - j = n by omega]
  rw [sum_congr rfl fun k hk => by
    rw [capK_low b (show k + 1 ≤ n by simp at hk; omega), capK_low b (show k ≤ n by simp at hk; omega),
      show j + (k + 1) = j + k + 1 by ring]]
  simp only [sub_zero, zero_sub, norm_neg]

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

theorem inj {s t : ℕ} (hst : s < t) (hts : t < s + M) : b s ≠ b t := by
  intro he
  have hn : ‖b s‖ ≠ 0 := norm_ne_zero_iff.2 (hb.ne_zero s)
  have hc : cis (ang b s) = cis (ang b t) := by
    have : (‖b s‖ : ℂ) * cis (ang b s) = (‖b s‖ : ℂ) * cis (ang b t) := by
      rw [← hb.polar_ang s, he]; exact hb.polar_ang t
    exact mul_left_cancel₀ (by exact_mod_cast hn) this
  have hlt := hb.ang_strictMono hst
  have hper := hb.ang_add_period s
  have hlt2 := hb.ang_strictMono hts
  rw [cis_eq_exp, cis_eq_exp] at hc
  have := eq_of_exp_mul_I_eq hc (by linarith) (by linarith [Real.pi_pos])
  linarith

theorem cross_vert (s t : ℕ) : cross (b s) (b t) = ‖b s‖ * ‖b t‖ * Real.sin (ang b t - ang b s) := by
  have := cross_polar ‖b s‖ ‖b t‖ (ang b s) (ang b t)
  rwa [← hb.polar_ang s, ← hb.polar_ang t] at this

theorem succ_mod (k : ℕ) : b (k + 1) = b (k % M + 1) := by
  rw [← hb.periodic_mod (k + 1), ← hb.periodic_mod (k % M + 1), mod_succ_mod]

/-- **The cap fact** (§3, proof of Lemma 3.2: "Any point in the cap has sum of distances to the chord's ends at most
`ℓ`, by monotonicity of perimeter for nested convex curves", with the rigidity "nested convex curves of equal
perimeter coincide"). If the arc of `Q` from vertex `i` to vertex `j` subtends at least `π` at the inner point `0`,
then `0` lies in the closed cap, and `|b i| + |b j|` is less than the arc length. Proof: the polygon `K` = the other
arc closed through `0` lies in `Q`, and the vertex `b (i+1)` of `Q` lies strictly outside it (`perim_lt`). -/
theorem cap_fact {i j : ℕ} (hij : i ≤ j) (hjM : j < i + M) (hπ : ang b i + π ≤ ang b j) :
    ‖b i‖ + ‖b j‖ < arcLen b i j := by
  have hpi := Real.pi_pos
  set n := i + M - j with hn
  have hjn : j + n = i + M := by omega
  have hbn : b (j + n) = b i := by rw [hjn, hb.periodic]
  have hangn : ang b (j + n) = ang b i + 2 * π := by rw [hjn, hb.ang_add_period]
  have hn1 : n < M := by
    have : i < j := by
      by_contra h; have : i = j := by omega
      subst this; linarith
    omega
  -- the angles of the other arc
  have hangu : ∀ u ≤ n, ang b j ≤ ang b (j + u) ∧ ang b (j + u) ≤ ang b (j + n) := fun u hu =>
    ⟨hb.ang_mono (by omega), hb.ang_mono (by omega)⟩
  -- convexity of `capK b j n`
  have hKc : ∀ s t, 0 ≤ orient (capK b j n s) (capK b j n (s + 1)) (capK b j n t) := by
    intro s t
    have hs1 : capK b j n (s + 1) = capK b j n (s % (n + 2) + 1) := capK_congr (mod_succ_mod s (n + 2))
    rw [← capK_mod b j n s, hs1]
    have hr := Nat.mod_lt s (show 0 < (n + 2) by omega)
    set r := s % (n + 2)
    rcases capK_cases b j n t with ht | ⟨u, hu, ht⟩
    · rw [ht]
      rcases Nat.lt_or_ge r n with h1 | h1
      · rw [capK_low b h1.le, capK_low b (show r + 1 ≤ n by omega), orient_zero,
          show j + (r + 1) = j + r + 1 by ring, ← orient_zero]
        exact (hb.inside _).le
      · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
        · rw [← h2, capK_low b le_rfl, capK_last, orient_self_right]
        · rw [show r = n + 1 by omega, capK_last, capK_wrap, orient_self_left]
    · rw [ht]
      rcases Nat.lt_or_ge r n with h1 | h1
      · rw [capK_low b h1.le, capK_low b (show r + 1 ≤ n by omega), show j + (r + 1) = j + r + 1 by ring]
        exact hb.convex _ _
      · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
        · rw [← h2, capK_low b le_rfl, capK_last, orient_mid_zero, hb.cross_vert]
          obtain ⟨a1, a2⟩ := hangu u hu
          exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
        · rw [show r = n + 1 by omega, capK_last, capK_wrap, orient_first_zero, hb.cross_vert]
          obtain ⟨a1, a2⟩ := hangu u hu
          exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  -- an inner point `y` near `0`, in the direction bisecting `capK b j n`'s angle at `0`
  set β := (ang b j + ang b i + 2 * π) / 2
  set w := cis β
  have hev : ∀ᶠ τ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ k ∈ range M, 0 < orient (b k) (b (k + 1)) ((τ : ℂ) * w) := by
    rw [Filter.eventually_all_finset]
    intro k _
    have hc : Continuous fun τ : ℝ => orient (b k) (b (k + 1)) ((τ : ℂ) * w) := by
      simp only [orient_smul]; fun_prop
    have h0 : 0 < orient (b k) (b (k + 1)) (((0 : ℝ) : ℂ) * w) := by
      rw [Complex.ofReal_zero, zero_mul]; exact hb.inside k
    exact nhdsWithin_le_nhds ((hc.tendsto 0).eventually (lt_mem_nhds h0))
  obtain ⟨τ, hτ, hτ0⟩ := (hev.and self_mem_nhdsWithin).exists
  set y := (τ : ℂ) * w
  have hyQ : ∀ k, 0 < orient (b k) (b (k + 1)) y := fun k => by
    rw [← hb.periodic_mod k, hb.succ_mod k]
    exact hτ _ (mem_range.2 (Nat.mod_lt _ hb.pos))
  have hji : ang b j < ang b i + 2 * π := by
    have := hb.ang_strictMono hjM; rwa [hb.ang_add_period] at this
  have hsin : 0 < Real.sin ((ang b i + 2 * π - ang b j) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hτ0' : (0 : ℝ) < τ := hτ0
  have hyK : ∀ s, 0 < orient (capK b j n s) (capK b j n (s + 1)) y := by
    intro s
    have hs1 : capK b j n (s + 1) = capK b j n (s % (n + 2) + 1) := capK_congr (mod_succ_mod s (n + 2))
    rw [← capK_mod b j n s, hs1]
    have hr := Nat.mod_lt s (show 0 < (n + 2) by omega)
    set r := s % (n + 2)
    rcases Nat.lt_or_ge r n with h1 | h1
    · rw [capK_low b h1.le, capK_low b (show r + 1 ≤ n by omega), show j + (r + 1) = j + r + 1 by ring]
      exact hyQ _
    · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
      · rw [← h2, capK_low b le_rfl, capK_last, orient_mid_zero]
        have e := cross_polar τ ‖b (j + n)‖ β (ang b (j + n))
        rw [← hb.polar_ang] at e
        rw [show y = (τ : ℂ) * cis β from rfl, e, hangn,
          show ang b i + 2 * π - β = (ang b i + 2 * π - ang b j) / 2 by simp only [β]; ring]
        exact mul_pos (mul_pos hτ0' (norm_pos_iff.2 (hb.ne_zero _))) hsin
      · rw [show r = n + 1 by omega, capK_last, capK_wrap, orient_first_zero]
        have e := cross_polar ‖b j‖ τ (ang b j) β
        rw [← hb.polar_ang] at e
        rw [show y = (τ : ℂ) * cis β from rfl, e,
          show β - ang b j = (ang b i + 2 * π - ang b j) / 2 by simp only [β]; ring]
        exact mul_pos (mul_pos (norm_pos_iff.2 (hb.ne_zero _)) hτ0') hsin
  -- no vertex of `capK b j n` is repeated within a period
  have hKinj : ∀ s t, s < t → t < s + (n + 2) → capK b j n s ≠ capK b j n t := by
    intro s t hst hts he
    have hne : s % (n + 2) ≠ t % (n + 2) := by
      intro h
      have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm)
      have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
    rw [← capK_mod b j n s, ← capK_mod b j n t] at he
    have hs := Nat.mod_lt s (show 0 < (n + 2) by omega)
    have ht := Nat.mod_lt t (show 0 < (n + 2) by omega)
    rcases Nat.lt_or_ge n (s % (n + 2)) with h1 | h1 <;> rcases Nat.lt_or_ge n (t % (n + 2)) with h2 | h2
    · omega
    · rw [show s % (n + 2) = n + 1 by omega, capK_last, capK_low b h2] at he
      exact hb.ne_zero _ he.symm
    · rw [show t % (n + 2) = n + 1 by omega, capK_last, capK_low b h1] at he
      exact hb.ne_zero _ he
    · rw [capK_low b h1, capK_low b h2] at he
      rcases Nat.lt_or_gt_of_ne hne with h3 | h3
      · exact hb.inj (by omega : j + s % (n + 2) < j + t % (n + 2)) (by omega) he
      · exact hb.inj (by omega : j + t % (n + 2) < j + s % (n + 2)) (by omega) he.symm
  -- the comparison
  have hKa := around_of_loop y (show 0 < (n + 2) by omega) (fun t => capK_congr (Nat.add_mod_right t (n + 2))) hyK hKc hKinj
  have hQa := around_of_loop y hb.pos hb.periodic hyQ (fun k t => hb.convex k t)
    (fun s t h1 h2 => hb.inj h1 h2)
  have hin : ∀ t, Contains (fun k => b k - y) M (capK b j n t - y) := fun t => by
    rw [contains_sub]
    rcases capK_cases b j n t with h | ⟨u, -, h⟩
    · rw [h]; exact fun k => (hb.inside k).le
    · rw [h]; exact hb.contains_vertex _
  have hout : orient (capK b j n n - y) (capK b j n (n + 1) - y) (b (i + 1) - y) < 0 := by
    rw [orient_translate, capK_low b le_rfl, capK_last, hbn, orient_mid_zero]
    have := hb.inside i
    rw [orient_zero] at this
    simp only [cross] at this ⊢; linarith
  have hlt := perim_lt hQa hKa hin hout
  rw [perim_sub, perim_sub, perim_capK, hbn] at hlt
  have hP : perim b M = arcLen b i j + arcLen b j (j + n) := by
    rw [arcLen_split b hij (by omega), hjn, arcLen_eq_cum b (by omega), hb.cum_add_period]; ring
  linarith

end ConvexAround

end

end IdealPrime
