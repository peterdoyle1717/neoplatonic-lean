import IdealPrime.Informal.Perimeter

/-!
# The convex hull of points around `0`, by deletion

§4 of the informal proof takes "the convex hull `W` of the inverses of the strict corners". G1 spec
`notes/g1-specs/2026-11-06-informal-design.md` §6 (Hull), approved with fixes.

Input: `StarAround p n`, points around `0` in angular order (`0` strictly left of every step), winding once. While some
vertex turns right or goes straight (`orient (p (k-1)) (p k) (p (k+1)) ≤ 0`), delete it: (a) the step that replaces
its two steps still has `0` strictly on its left (`cross_skip`), and (b) the deleted point lies in the triangle on `0`
and its two neighbours, with coefficients `cross b c / cross a c` and `cross a b / cross a c` (`contains_skip`). When
every turn is strictly left, the turns lie in `(0, π)` and sum to `2π` (`turn_sum`), so the polygon is convex
(`convexAround_of_left`, by `FixedSep.ConvexTurn.convex_of_turns`). The output (`hull_exists`) is an index map `σ`,
strictly increasing with `σ (k + m) = σ k + n`, such that `p ∘ σ` is `ConvexAround`, every vertex is a strict corner,
and every `p j` lies in it.
-/

namespace IdealPrime

open Complex Finset FixedSep.ConvexTurn
open scoped Real

noncomputable section

/-- Points around `0`: periodic, `0` strictly left of every step, winding once. -/
structure StarAround (p : ℕ → ℂ) (n : ℕ) : Prop where
  pos : 0 < n
  periodic : ∀ k, p (k + n) = p k
  inside : ∀ k, 0 < orient (p k) (p (k + 1)) 0
  wind : ∑ k ∈ range n, arg (p (k + 1) / p k) = 2 * π

theorem ConvexAround.star {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M) : StarAround b M :=
  ⟨hb.pos, hb.periodic, hb.inside, hb.wind⟩

/-- (a) Deleting `b` between `a` and `c` keeps `0` strictly left: `cross a c > 0`. -/
theorem cross_skip {a b c : ℂ} (hab : 0 < cross a b) (hbc : 0 < cross b c) (h : orient a b c ≤ 0) :
    0 < cross a c := by
  have e : orient a b c = cross a b + cross b c - cross a c := by simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring
  linarith

/-- (b) The deleted point `b` is in every polygon containing `0`, `a` and `c`:
`cross a c · orient e e' b = (cross a c − cross b c − cross a b) · orient e e' 0 + cross b c · orient e e' a +
cross a b · orient e e' c`, all coefficients nonnegative. -/
theorem contains_skip {a b c : ℂ} (hab : 0 < cross a b) (hbc : 0 < cross b c) (h : orient a b c ≤ 0)
    {w : ℕ → ℂ} {L : ℕ} (h0 : ∀ j, 0 ≤ orient (w j) (w (j + 1)) 0) (ha : Contains w L a) (hc : Contains w L c) :
    Contains w L b := by
  intro j
  have hac := cross_skip hab hbc h
  have e : cross a c * orient (w j) (w (j + 1)) b = (cross a c - cross b c - cross a b) * orient (w j) (w (j + 1)) 0 +
      cross b c * orient (w j) (w (j + 1)) a + cross a b * orient (w j) (w (j + 1)) c := by
    simp only [orient, cross, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im]; ring
  have e2 : orient a b c = cross a b + cross b c - cross a c := by simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring
  have : 0 ≤ cross a c * orient (w j) (w (j + 1)) b := by
    rw [e]
    have := h0 j; have := ha j; have := hc j
    have : 0 ≤ cross a c - cross b c - cross a b := by linarith
    positivity
  exact (mul_nonneg_iff_of_pos_left hac).1 this

namespace StarAround

variable {p : ℕ → ℂ} {n : ℕ} (hp : StarAround p n)
include hp

theorem cross_pos (k : ℕ) : 0 < cross (p k) (p (k + 1)) := by rw [← orient_zero]; exact hp.inside k

theorem ne_zero (k : ℕ) : p k ≠ 0 := by
  intro h; have := hp.cross_pos k; simp [cross, h] at this

theorem step_mem (k : ℕ) : 0 < arg (p (k + 1) / p k) ∧ arg (p (k + 1) / p k) < π := by
  apply arg_mem_of_im_pos
  have hn := Complex.normSq_pos.2 (hp.ne_zero k)
  have e : (p (k + 1) / p k).im = cross (p k) (p (k + 1)) / Complex.normSq (p k) := by
    rw [Complex.div_im]; simp only [cross]; field_simp; try ring
  rw [e]; exact div_pos (hp.cross_pos k) hn

theorem periodic_mul (a j : ℕ) : p (j + a * n) = p j := by
  induction a with
  | zero => simp
  | succ a ih => rw [show j + (a + 1) * n = (j + a * n) + n by ring, hp.periodic, ih]

theorem periodic_mod (j : ℕ) : p (j % n) = p j := by
  conv_rhs => rw [← Nat.mod_add_div j n, show n * (j / n) = (j / n) * n by ring]
  rw [hp.periodic_mul]

/-- Starting the enumeration at `r`. -/
theorem rotate (r : ℕ) : StarAround (fun j => p (j + r)) n := by
  refine ⟨hp.pos, fun k => by simp only [show k + n + r = (k + r) + n by ring, hp.periodic],
    fun k => by simpa only [show k + 1 + r = (k + r) + 1 by ring] using hp.inside (k + r), ?_⟩
  have hper : ∀ k, arg (p (k + n + 1) / p (k + n)) = arg (p (k + 1) / p k) := fun k => by
    rw [show k + n + 1 = (k + 1) + n by omega, hp.periodic, hp.periodic]
  have hs := sum_range_add_period (f := fun k => arg (p (k + 1) / p k)) hper r
  rw [sum_range_add, hp.wind] at hs
  simp only [show ∀ i, i + 1 + r = r + i + 1 from fun i => by ring, show ∀ i, i + r = r + i from fun i => by ring]
  linarith

/-! ### Strict left turns everywhere: convex -/

variable (hl : ∀ j, 0 < orient (p j) (p (j + 1)) (p (j + 2)))
include hl

omit hl in
theorem pside_ne (j : ℕ) : pside p j ≠ 0 := by
  intro h
  have := hp.inside j
  have e : p (j + 1) = p j := sub_eq_zero.1 h
  simp only [orient, e, sub_self, Complex.zero_re, Complex.zero_im, zero_mul] at this
  exact lt_irrefl _ this

theorem turnAt_pos (j : ℕ) : 0 < turnAt p j ∧ turnAt p j < π := by
  have hd0 := hp.pside_ne j
  set r := pside p (j + 1) / pside p j with hr
  have hrd : pside p (j + 1) = r * pside p j := by rw [hr]; field_simp
  have e : orient (p j) (p (j + 1)) (p (j + 2)) = Complex.normSq (pside p j) * r.im := by
    have e2 : p (j + 2) = p (j + 1) + r * pside p j := by rw [← hrd]; simp only [pside]; ring
    rw [e2]
    simp only [orient, pside, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im]
    ring
  have h := hl j
  rw [e] at h
  exact arg_mem_of_im_pos (pos_of_mul_pos_right h (Complex.normSq_nonneg _))

omit hl in
theorem delta_mem (j : ℕ) : 0 < arg (pside p j / p j) ∧ arg (pside p j / p j) < π := by
  apply arg_mem_of_im_pos
  have h := hp.inside j
  rw [orient_zero] at h
  have hn := Complex.normSq_pos.2 (hp.ne_zero j)
  have e : (pside p j / p j).im = cross (p j) (p (j + 1)) / Complex.normSq (p j) := by
    rw [Complex.div_im]; simp only [cross, pside, Complex.sub_re, Complex.sub_im]; field_simp; try ring
  rw [e]; exact div_pos h hn

theorem turnAt_eq (j : ℕ) :
    turnAt p j = arg (pside p (j + 1) / p (j + 1)) + arg (p (j + 1) / p j) - arg (pside p j / p j) := by
  have hp0 := hp.pside_ne j
  have hp1 := hp.pside_ne (j + 1)
  have hc0 := hp.ne_zero j
  have hc1 := hp.ne_zero (j + 1)
  have e : pside p (j + 1) / pside p j = (pside p (j + 1) / p (j + 1)) * (p (j + 1) / p j) * (pside p j / p j)⁻¹ := by
    field_simp
  have hA : (turnAt p j : Real.Angle) =
      ((arg (pside p (j + 1) / p (j + 1)) + arg (p (j + 1) / p j) - arg (pside p j / p j) : ℝ) : Real.Angle) := by
    simp only [turnAt]
    rw [e, arg_mul_coe_angle (mul_ne_zero (div_ne_zero hp1 hc1) (div_ne_zero hc1 hc0))
      (inv_ne_zero (div_ne_zero hp0 hc0)), arg_mul_coe_angle (div_ne_zero hp1 hc1) (div_ne_zero hc1 hc0),
      arg_inv_coe_angle]
    simp only [Real.Angle.coe_sub, Real.Angle.coe_add]; abel
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hA
  have t := hp.turnAt_pos hl j
  have d1 := hp.delta_mem (j + 1)
  have d0 := hp.delta_mem j
  have a1 := hp.step_mem j
  have hpi := Real.pi_pos
  have hk1 : (k : ℝ) < 1 := by nlinarith
  have hk2 : (-1 : ℝ) < k := by nlinarith
  have hk0 : k = 0 := by
    have : k < 1 := by exact_mod_cast hk1
    have : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0, Int.cast_zero, mul_zero] at hk
  linarith

/-- The turns of one period sum to `2π`. -/
theorem turn_sum : ∑ i ∈ range n, turnAt p i = 2 * π := by
  have hδ : arg (pside p n / p n) = arg (pside p 0 / p 0) := by
    have h1 := hp.periodic 0
    have h2 := hp.periodic 1
    rw [zero_add] at h1
    simp only [pside]; rw [show n + 1 = 1 + n by omega, h2, h1]
  rw [sum_congr rfl fun i _ => hp.turnAt_eq hl i]
  have e : ∀ i, arg (pside p (i + 1) / p (i + 1)) + arg (p (i + 1) / p i) - arg (pside p i / p i) =
      (arg (pside p (i + 1) / p (i + 1)) - arg (pside p i / p i)) + arg (p (i + 1) / p i) := fun i => by ring
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib,
    sum_range_sub (fun i => arg (pside p i / p i)), hδ, sub_self, zero_add, hp.wind]

/-- **Strict left turns everywhere give a convex polygon around `0`, every vertex a strict corner.** -/
theorem convexAround_of_left : ConvexAround p n ∧ ∀ k, IsCorner p n k := by
  have hn := hp.pos
  have key : ∀ k i, i < n → 0 ≤ orient (p k) (p (k + 1)) (p (k + i)) := by
    intro k i hi
    rcases Nat.lt_or_ge i 2 with h | h
    · interval_cases i
      · rw [add_zero, orient_self_left]
      · rw [orient_self_right]
    · refine (convex_of_turns p (fun k => ‖pside p (k + 1)‖ / ‖pside p k‖) (turnAt p) hp.periodic
        (hp.pside_ne 0 ∘ fun h => by simp only [pside, zero_add]; rw [h, sub_self])
        (fun k => div_pos (norm_pos_iff.2 (hp.pside_ne _)) (norm_pos_iff.2 (hp.pside_ne _)))
        (fun k => ?_) (fun k => (hp.turnAt_pos hl k).1) (fun k => (hp.turnAt_pos hl k).2) (fun k => ?_)
        (hp.turn_sum hl) (show k + 2 ≤ k + i by omega) (by omega)).le
      · have e := Complex.norm_mul_exp_arg_mul_I (pside p (k + 1) / pside p k)
        rw [norm_div] at e
        have h0 := hp.pside_ne k
        change pside p (k + 1) = _ * _ * pside p k
        simp only [turnAt]
        rw [e]; field_simp
      · simp only [turnAt, pside, show k + n + 1 = (k + 1) + n by ring, show k + 1 + n + 1 = (k + 1 + 1) + n by ring,
          hp.periodic]
  refine ⟨⟨hp.pos, hp.periodic, hp.inside, fun k j => ?_, hp.wind⟩, fun k => ?_⟩
  · have hj : p j = p (k + (j + k * n - k) % n) := by
      rw [← hp.periodic_mul ((j + k * n - k) / n) (k + _), add_assoc, Nat.mod_add_div',
        show k + (j + k * n - k) = j + k * n by
          have : k ≤ k * n := Nat.le_mul_of_pos_right k hn
          omega, hp.periodic_mul]
    rw [hj]; exact key k _ (Nat.mod_lt _ hn)
  · have := hl (k + n - 1)
    rwa [show k + n - 1 + 1 = k + n by omega, show k + n - 1 + 2 = (k + 1) + n by omega, hp.periodic,
      hp.periodic] at this

end StarAround

/-! ### Deleting one vertex -/

namespace StarAround

variable {p : ℕ → ℂ} {l : ℕ} (hp : StarAround p (l + 2)) (hd : orient (p l) (p (l + 1)) (p (l + 2)) ≤ 0)
include hp hd

/-- Deleting vertex `l + 1` (the last of a period): the rest, `p (t % (l + 1))`, is still around `0`. -/
theorem delete : StarAround (fun t => p (t % (l + 1))) (l + 1) := by
  have hskip := cross_skip (hp.cross_pos l) (hp.cross_pos (l + 1)) hd
  have hp0 : p (l + 2) = p 0 := by rw [show l + 2 = 0 + (l + 2) by ring, hp.periodic]
  rw [hp0] at hskip
  refine ⟨by omega, fun k => by simp only [Nat.add_mod_right], fun k => ?_, ?_⟩
  · rcases Nat.lt_or_ge (k % (l + 1)) l with h | h
    · have e : (k + 1) % (l + 1) = k % (l + 1) + 1 := by
        have hl1 : 1 < l + 1 := by have := lt_of_le_of_lt (Nat.zero_le _) h; omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt hl1]; exact Nat.mod_eq_of_lt (Nat.add_lt_add_right h 1)
      rw [e]
      exact hp.inside _
    · have h1 : k % (l + 1) = l := le_antisymm (Nat.lt_succ_iff.mp (Nat.mod_lt k (by omega))) h
      have h2 : (k + 1) % (l + 1) = 0 := by
        have hk := Nat.mod_add_div k (l + 1)
        rw [h1] at hk
        rw [← hk, show l + (l + 1) * (k / (l + 1)) + 1 = (l + 1) * (k / (l + 1) + 1) by ring, Nat.mul_mod_right]
      rw [h1, h2, orient_zero]; exact hskip
  · -- the winding: the two deleted steps are replaced by one, with the same `arg` sum
    have hsplit : arg (p (l + 2) / p l) = arg (p (l + 1) / p l) + arg (p (l + 2) / p (l + 1)) := by
      have a1 := hp.step_mem l
      have a2 := hp.step_mem (l + 1)
      have hc1 := hp.ne_zero l
      have hc2 := hp.ne_zero (l + 1)
      have hc3 := hp.ne_zero (l + 2)
      have hA : (arg (p (l + 2) / p l) : Real.Angle) = ((arg (p (l + 1) / p l) + arg (p (l + 2) / p (l + 1)) : ℝ) :
          Real.Angle) := by
        rw [show p (l + 2) / p l = (p (l + 1) / p l) * (p (l + 2) / p (l + 1)) by field_simp,
          arg_mul_coe_angle (div_ne_zero hc2 hc1) (div_ne_zero hc3 hc2), Real.Angle.coe_add]
      have a3 : 0 < arg (p (l + 2) / p l) ∧ arg (p (l + 2) / p l) < π := by
        apply arg_mem_of_im_pos
        have hn := Complex.normSq_pos.2 hc1
        have e : (p (l + 2) / p l).im = cross (p l) (p (l + 2)) / Complex.normSq (p l) := by
          rw [Complex.div_im]; simp only [cross]; field_simp; try ring
        rw [e, hp0]; exact div_pos hskip hn
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hA
      have hpi := Real.pi_pos
      have hk1 : (k : ℝ) < 1 := by nlinarith
      have hk2 : (-1 : ℝ) < k := by nlinarith
      have hk0 : k = 0 := by
        have : k < 1 := by exact_mod_cast hk1
        have : -1 < k := by exact_mod_cast hk2
        omega
      rw [hk0, Int.cast_zero, mul_zero] at hk
      linarith
    have hw := hp.wind
    rw [sum_range_succ, sum_range_succ] at hw
    rw [sum_range_succ]
    have e1 : ∑ x ∈ range l, arg (p ((x + 1) % (l + 1)) / p (x % (l + 1))) = ∑ x ∈ range l, arg (p (x + 1) / p x) :=
      sum_congr rfl fun x hx => by
        have := mem_range.1 hx
        rw [Nat.mod_eq_of_lt (show x + 1 < l + 1 by omega), Nat.mod_eq_of_lt (show x < l + 1 by omega)]
    rw [e1, Nat.mod_self, Nat.mod_eq_of_lt (show l < l + 1 by omega), ← hp0, hsplit]
    linarith

/-- The deleted vertex lies in every polygon around `0` that contains the rest. -/
theorem delete_contains {w : ℕ → ℂ} {L : ℕ} (h0 : ∀ j, 0 ≤ orient (w j) (w (j + 1)) 0)
    (hrest : ∀ t, Contains w L (p (t % (l + 1)))) : Contains w L (p (l + 1)) := by
  have hp0 : p (l + 2) = p 0 := by rw [show l + 2 = 0 + (l + 2) by ring, hp.periodic]
  have ha := hrest l
  have hc := hrest (l + 1)
  rw [Nat.mod_eq_of_lt (show l < l + 1 by omega)] at ha
  rw [Nat.mod_self, ← hp0] at hc
  exact contains_skip (hp.cross_pos l) (hp.cross_pos (l + 1)) hd h0 ha hc

end StarAround

/-! ### The hull -/

/-- **The convex hull by deletion.** For points `p` around `0` there is an index map `σ`, strictly increasing with
`σ (k + m) = σ k + n`, such that `p ∘ σ` is a convex polygon around `0` with every vertex a strict corner, containing
every `p j`. -/
theorem hull_exists : ∀ (n : ℕ) (p : ℕ → ℂ), StarAround p n → ∃ (m : ℕ) (σ : ℕ → ℕ), StrictMono σ ∧
    (∀ k, σ (k + m) = σ k + n) ∧ ConvexAround (fun k => p (σ k)) m ∧ (∀ k, IsCorner (fun k => p (σ k)) m k) ∧
    ∀ j, Contains (fun k => p (σ k)) m (p j) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hp
  by_cases hl : ∀ j, 0 < orient (p j) (p (j + 1)) (p (j + 2))
  · obtain ⟨hc, hcor⟩ := hp.convexAround_of_left hl
    exact ⟨n, id, strictMono_id, fun k => rfl, hc, hcor, fun j => hc.contains_vertex j⟩
  push Not at hl
  obtain ⟨j, hj⟩ := hl
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 2 := by
    rcases Nat.lt_or_ge n 2 with h | h
    · exfalso
      have := hp.pos
      have h1 : n = 1 := by omega
      have e : p 1 = p 0 := by have := hp.periodic 0; rwa [h1, zero_add] at this
      have := hp.inside 0
      rw [zero_add, e] at this
      simp [orient] at this
    · exact ⟨n - 2, by omega⟩
  -- rotate so that the vertex to delete is the last of a period
  set r := j + 2
  set p' := fun x => p (x + r) with hp'
  have hp'a : StarAround p' (l + 2) := hp.rotate r
  have hd : orient (p' l) (p' (l + 1)) (p' (l + 2)) ≤ 0 := by
    simp only [hp', show l + r = j + (l + 2) by omega, show l + 1 + r = (j + 1) + (l + 2) by omega,
      show l + 2 + r = (j + 2) + (l + 2) by omega, hp.periodic]
    exact hj
  obtain ⟨m, σ', hmono, hper, hconv, hcor, hcont⟩ := ih (l + 1) (by omega) _ (hp'a.delete hd)
  have hblock : ∀ t, p (r + (t + t / (l + 1))) = p' (t % (l + 1)) := fun t => by
    simp only [hp']
    rw [← hp.periodic_mul (t / (l + 1)) (t % (l + 1) + r)]
    congr 1
    nlinarith [Nat.mod_add_div t (l + 1)]
  have hfun : (fun k => p (r + (σ' k + σ' k / (l + 1)))) = fun k => p' (σ' k % (l + 1)) :=
    funext fun k => hblock (σ' k)
  refine ⟨m, fun k => r + (σ' k + σ' k / (l + 1)), fun a b hab => ?_, fun k => ?_, ?_, ?_, fun i => ?_⟩
  · have := hmono hab
    have := Nat.div_le_div_right (c := l + 1) this.le
    simp only; omega
  · simp only
    rw [hper, Nat.add_div_right _ (show 0 < l + 1 by omega)]; ring
  · simp only; rw [hfun]; exact hconv
  · simp only; rw [hfun]; exact hcor
  · simp only; rw [hfun]
    have hpi : p i = p' (i + r * (l + 1)) := by
      simp only [hp']
      rw [show i + r * (l + 1) + r = i + r * (l + 2) by ring, hp.periodic_mul]
    rw [hpi, ← hp'a.periodic_mod]
    set u := (i + r * (l + 1)) % (l + 2)
    have hu : u < l + 2 := Nat.mod_lt _ (by omega)
    rcases Nat.lt_or_ge u (l + 1) with h | h
    · have := hcont u
      rwa [Nat.mod_eq_of_lt h] at this
    · rw [show u = l + 1 by omega]
      exact hp'a.delete_contains hd (fun j => (hconv.inside j).le) hcont

end

end IdealPrime
