import IdealPrime.CuspPolygon

/-!
# Lemma A, step 4: `q ≥ K`

Lemma A v2 step 4, with fix 6 of the cusp spec (`notes/g1-specs/2026-11-05-idealprime-cusp.md`): in the chart at
`y` the vertices sit at `ū / (q |u|²)` (`CuspFrame.chart_swap`), so `q · conj Q_y`, enumerated backwards to keep
counterclockwise order (`reflectPoly`), contains the inverses of the corners of `Q_x` and has perimeter `6 q`;
Lemma M then gives `6 K ≤ 6 q`.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset ComplexConjugate

/-! ## The reflected polygon -/

/-- `q · conj c`, enumerated backwards (index `m (j + 1) - j`), so that it is again counterclockwise. -/
noncomputable def reflectPoly (c : ℕ → ℂ) (m : ℕ) (q : ℝ) (j : ℕ) : ℂ := (q : ℂ) * conj (c (m * (j + 1) - j))

theorem orient_reflect (q : ℝ) (a b z : ℂ) :
    orient ((q : ℂ) * conj b) ((q : ℂ) * conj a) ((q : ℂ) * conj z) = q ^ 2 * orient a b z := by
  simp only [orient, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

theorem periodic_mul {c : ℕ → ℂ} {m : ℕ} (hc : ∀ k, c (k + m) = c k) (k n : ℕ) : c (k + m * n) = c k := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add, mul_one, ← add_assoc, hc, ih]

theorem rev_add {m : ℕ} (hm : 0 < m) (j n : ℕ) : m * (j + n + 1) - (j + n) = m * (j + 1) - j + (m - 1) * n := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have e1 : (m' + 1) * (j + n + 1) = m' * (j + 1) + m' * n + (j + n + 1) := by ring
  have e2 : (m' + 1) * (j + 1) = m' * (j + 1) + (j + 1) := by ring
  rw [e1, e2, show m' + 1 - 1 = m' by omega]
  generalize m' * (j + 1) = A; generalize m' * n = B
  omega

theorem rev_succ_eq {m j : ℕ} (hj : j < m) : m * (j + 1 + 1) - (j + 1) = (m - 1 - j) + m * (j + 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have e1 : (m' + 1) * (j + 1 + 1) = m' * j + 2 * m' + j + 2 := by ring
  have e2 : (m' + 1) * (j + 1) = m' * j + m' + j + 1 := by ring
  rw [e1, e2]
  generalize m' * j = A
  omega

/-- Summing a period-`m` function along the reversed enumeration. -/
theorem sum_rev {m : ℕ} (f : ℕ → ℝ) (hf : ∀ k, f (k + m) = f k) :
    ∑ j ∈ range m, f (m * (j + 1 + 1) - (j + 1)) = ∑ j ∈ range m, f j := by
  have hfm : ∀ k n, f (k + m * n) = f k := by
    intro k n
    induction n with
    | zero => simp
    | succ n ih => rw [mul_add, mul_one, ← add_assoc, hf, ih]
  rw [← sum_range_reflect f m]
  exact sum_congr rfl fun j hj => by
    rw [rev_succ_eq (mem_range.1 hj), hfm]

section Reflect

variable {c : ℕ → ℂ} {m : ℕ} {q : ℝ}

/-- Consecutive entries: `reflectPoly j` and `reflectPoly (j+1)` are `c (k+1)` and `c k` reflected, `k` the index
of `j + 1`. -/
theorem reflect_pair (hm : 0 < m) (hc : ∀ k, c (k + m) = c k) (j : ℕ) :
    reflectPoly c m q j = (q : ℂ) * conj (c (m * (j + 1 + 1) - (j + 1) + 1)) ∧
      reflectPoly c m q (j + 1) = (q : ℂ) * conj (c (m * (j + 1 + 1) - (j + 1))) := by
  refine ⟨?_, rfl⟩
  have h := rev_add hm j 1
  rw [mul_one] at h
  rw [reflectPoly, show m * (j + 1 + 1) - (j + 1) + 1 = m * (j + 1) - j + m by rw [h]; omega, hc]

theorem contains_reflect (hm : 0 < m) (hc : ∀ k, c (k + m) = c k) {z : ℂ} (h : Contains c m z) :
    Contains (reflectPoly c m q) m ((q : ℂ) * conj z) := by
  intro j
  obtain ⟨e1, e2⟩ := reflect_pair (q := q) hm hc j
  rw [e1, e2, orient_reflect]
  exact mul_nonneg (sq_nonneg q) (h _)

theorem reflect_convex (hc : ConvexAround c m) (hq : 0 < q) : ConvexAround (reflectPoly c m q) m where
  pos := hc.pos
  periodic j := by
    simp only [reflectPoly]
    rw [rev_add hc.pos j m, mul_comm (m - 1) m, periodic_mul hc.periodic]
  inside j := by
    obtain ⟨e1, e2⟩ := reflect_pair (q := q) hc.pos hc.periodic j
    have h0 : (0 : ℂ) = (q : ℂ) * conj 0 := by simp
    rw [e1, e2, h0, orient_reflect]
    exact mul_pos (pow_pos hq 2) (hc.inside _)
  convex k j := by
    obtain ⟨e1, e2⟩ := reflect_pair (q := q) hc.pos hc.periodic k
    rw [e1, e2, show reflectPoly c m q j = (q : ℂ) * conj (c (m * (j + 1) - j)) from rfl, orient_reflect]
    exact mul_nonneg (sq_nonneg q) (hc.convex _ _)
  wind := by
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hterm : ∀ j, Complex.arg (reflectPoly c m q (j + 1) / reflectPoly c m q j) =
        Complex.arg (c (m * (j + 1 + 1) - (j + 1) + 1) / c (m * (j + 1 + 1) - (j + 1))) := by
      intro j
      obtain ⟨e1, e2⟩ := reflect_pair (q := q) hc.pos hc.periodic j
      rw [e1, e2, mul_div_mul_left _ _ hq0, ← map_div₀, Complex.arg_conj, ← Complex.arg_inv, inv_div]
    simp only [hterm]
    rw [sum_rev (fun k => Complex.arg (c (k + 1) / c k)) (fun k => by
      simp only; rw [show k + m + 1 = k + 1 + m by ring, hc.periodic, hc.periodic])]
    exact hc.wind

theorem perim_reflect (hc : ConvexAround c m) (hq : 0 < q) : perim (reflectPoly c m q) m = q * perim c m := by
  simp only [perim]
  rw [mul_sum]
  have hterm : ∀ j, ‖reflectPoly c m q (j + 1) - reflectPoly c m q j‖ =
      q * ‖c (m * (j + 1 + 1) - (j + 1) + 1) - c (m * (j + 1 + 1) - (j + 1))‖ := by
    intro j
    obtain ⟨e1, e2⟩ := reflect_pair (q := q) hc.pos hc.periodic j
    rw [e1, e2, ← mul_sub, ← map_sub, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hq, norm_sub_rev]
  simp only [hterm]
  exact sum_rev (fun k => q * ‖c (k + 1) - c k‖) (fun k => by
    simp only; rw [show k + m + 1 = k + 1 + m by ring, hc.periodic, hc.periodic])

end Reflect

theorem inv_conj_div {q : ℝ} (hq : q ≠ 0) (z : ℂ) : (q : ℂ) * conj (inv (conj z) / q) = inv z := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  simp only [inv, map_div₀, Complex.conj_conj, Complex.conj_ofReal, Complex.norm_conj]
  field_simp

/-! ## Step 4 -/

variable {N : Net} {R : RivinWitness N} {e₁ e₂ : Fin 4 → ℝ}

/-- **Lemma A, step 4.** For a closest pair `x, y` (`q = -⟨x, y⟩` least among all pairs) joined by a net edge,
both of degree six, with `q < 1`: `q ≥ K = (624 + 192√3)/1521`. -/
theorem lemma_A_bound (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) {x y : Fin N.V} (hyx : y ≠ x)
    (hxy : (x, y) ∈ N.dedges) (hyx' : (y, x) ∈ N.dedges) (hLx : N.linkCycleB x = true)
    (hLy : N.linkCycleB y = true) (hdx : N.deg x = 6) (hdy : N.deg y = 6)
    (hq : -mink (R.vec x) (R.vec y) < 1)
    (hmin : ∀ u v, u ≠ v → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec v))
    (hF : CuspFrame (R.vec x) ((-mink (R.vec x) (R.vec y))⁻¹ • R.vec y) e₁ e₂) :
    (624 + 192 * Real.sqrt 3) / 1521 ≤ -mink (R.vec x) (R.vec y) := by
  have hq0 : 0 < -mink (R.vec x) (R.vec y) := neg_mink_pos R hyx.symm
  have hqyx : -mink (R.vec y) (R.vec x) = -mink (R.vec x) (R.vec y) := by rw [mink_comm]
  obtain ⟨b, M, idx, hb, hm, hcor, -⟩ := cusp_polygon hN hP hyx hxy hLx hdx hq (fun u hu => hmin u y hu) hF
  have hF' : CuspFrame (R.vec y) ((-mink (R.vec y) (R.vec x))⁻¹ • R.vec x) e₁ (-e₂) := by
    rw [hqyx]
    have := hF.swap hq0
    rwa [smul_inv_smul₀ hq0.ne'] at this
  obtain ⟨c, m', idc, hc, hmc, -, hcont⟩ := cusp_polygon hN hP hyx.symm hyx' hLy hdy (by rw [hqyx]; exact hq)
    (fun u hu => by rw [hqyx]; exact hmin u x hu) hF'
  have hy0 : chart (R.vec x) e₁ e₂ (R.vec y) = 0 := by
    have := chart_smul_m hF (-mink (R.vec x) (R.vec y))
    rwa [smul_inv_smul₀ hq0.ne'] at this
  have hM := lemma_M hb hm (reflect_convex hc hq0) (fun k hk => by
    obtain ⟨v, hvx, hv⟩ := hcor k hk
    have hvy : v ≠ y := by
      rintro rfl; exact hb.ne_zero k (hv.trans hy0)
    have hsw := hF.chart_swap hq0 (R.null v) (ht_pos R hvx).ne' (hv ▸ hb.ne_zero k)
    rw [smul_inv_smul₀ hq0.ne'] at hsw
    have h := hcont v hvy
    rw [hsw, ← hv] at h
    have := contains_reflect (q := -mink (R.vec x) (R.vec y)) hc.pos hc.periodic h
    rwa [inv_conj_div hq0.ne'] at this)
  rw [perim_reflect hc hq0, hc.perim_eq hmc] at hM
  linarith

end IdealPrime
