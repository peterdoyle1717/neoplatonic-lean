import FixedSep.LatTail
import FixedSep.LatDefect

/-!
# E1b part 4, packet 17: the current

Step 7's (W), (28) and (29), as `notes/e1-trial/E1B4-PLAN.md` §1 states them and §2 proves them, for the lift
`q̃ = latLift (rowPos Q)` of a limit row. The declarations write `v` for the function, as packet 6's `avgW v` does,
and `w̄ = avgW v`.

Near `X = 1/2`, `cot (arccos X)` is within `2δ` of `1/√3` (`abs_cot_arccos_sub_le`), by the identity
`X/√(1 − X²) − 1/√3 = (2X − 1)(2X + 1)/(√3 √(1 − X²)(√3 X + √(1 − X²)))`; at a corner whose values differ pairwise by at
most `δ ≤ 0.09`, the law of cosines puts the cosine there within `δ + 2δ²` of `1/2`, so the cotangent of the angle is
within `2δ` of `1/√3` (`abs_cot_potAngle_sub_le`). The weight of an edge is the sum of two such cotangents, so it is
within `4δ` of `w₀ = 2/√3` when the corner values on its two faces are pairwise within `δ` (`abs_latW_sub_le`), and so
is its average along the segment from `0` to `v` (`abs_avgW_sub_le`). For `v = q̃`, far out, (21) and the
near-equilateral radius give `δ ≤ C log(2 + N(y))/(1 + N(y))`, and near `0` the averaged weights are bounded, so
`|w̄(y, j) − w₀| ≤ C log(2 + N(y))/(1 + N(y))` (`exists_abs_avgW_sub_le`), (W).

The current `J(y, j) = (w₀ − w̄(y, j))(v(y) − v(y + e_j))` (`latJ`) is antisymmetric (`latJ_antisymm`), and
`L₀v = L_w̄ v + Σ_j J(·, j)` (`latLap_const_eq`); for `v = q̃`, with nw113 (12), `L₀q̃ = (2π − 12π/d) δ₀ + Σ_j J(·, j)`
(`latLap_const_eq_of_isLimitRow`), (28). With (21), `|J(y, j)| ≤ C log²(2 + N(y))/(1 + N(y))²` (`exists_abs_latJ_le`),
(29).
-/

set_option autoImplicit false

namespace FixedSep.LatCurrent

noncomputable section

open FixedSep Seam LatLift AvgOp LatGreen LatTranslate LatTail LatDefect Fin.NatCast
open scoped Real

/-! ## The cotangent near `π/3` -/

/-- Near `X = 1/2`, `cot (arccos X)` is near `1/√3`. -/
theorem abs_cot_arccos_sub_le {X δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 9 / 100)
    (hlo : 1 - 2 * δ - 4 * δ ^ 2 ≤ 2 * X) (hhi : 2 * X ≤ 1 + 2 * δ + 2 * δ ^ 2) :
    |Real.cot (Real.arccos X) - 1 / √3| ≤ 2 * δ := by
  have hδδ : δ * δ ≤ 9 / 100 * δ := mul_le_mul_of_nonneg_right hδ hδ0
  have hX0 : 0 ≤ X := by linarith
  have hX1 : X ≤ 3 / 5 := by linarith
  have hXX : X * X ≤ 3 / 5 * (3 / 5) := mul_self_le_mul_self hX0 hX1
  obtain ⟨S, hS⟩ : ∃ S, S = √(1 - X ^ 2) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √3 := ⟨_, rfl⟩
  have h1X : 0 ≤ 1 - X ^ 2 := by linarith
  have hS2 : S ^ 2 = 1 - X ^ 2 := by rw [hS]; exact Real.sq_sqrt h1X
  have hr2 : r ^ 2 = 3 := by rw [hr]; exact Real.sq_sqrt (by norm_num)
  have hS0 : 0 ≤ S := by rw [hS]; exact Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hS45 : 4 / 5 ≤ S := not_lt.1 fun hc => by have := mul_self_lt_mul_self hS0 hc; linarith
  have hr17 : 1732 / 1000 < r := not_le.1 fun hc => by have := mul_self_le_mul_self hr0 hc; linarith
  have hSp : 0 < S := by linarith
  have hrp : 0 < r := by linarith
  have hcot : Real.cot (Real.arccos X) = X / S := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_arccos (by linarith) (by linarith), Real.sin_arccos, hS]
  have hpos : 0 < r * S * (r * X + S) :=
    mul_pos (mul_pos hrp hSp) (add_pos_of_nonneg_of_pos (mul_nonneg hr0 hX0) hSp)
  have hkey : X / S - 1 / r = (2 * X - 1) * (2 * X + 1) / (r * S * (r * X + S)) := by
    rw [div_sub_div _ _ hSp.ne' hrp.ne', div_eq_div_iff (mul_pos hSp hrp).ne' hpos.ne']
    linear_combination (r * S * X ^ 2) * hr2 - (r * S) * hS2
  have hden : r * S * (r * X + S) = 3 * X * S + r * (1 - X ^ 2) := by
    linear_combination (X * S) * hr2 + r * hS2
  have hrX : 1732 / 1000 * (1 - X ^ 2) ≤ r * (1 - X ^ 2) := mul_le_mul_of_nonneg_right hr17.le h1X
  have hδX : δ * (2 * X + 1) ≤ 9 / 100 * (2 * X + 1) := mul_le_mul_of_nonneg_right hδ (by linarith)
  rw [hcot, ← hr, hkey, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_mul,
    abs_of_pos (by linarith : (0 : ℝ) < 2 * X + 1), hden]
  rcases le_total (1 / 2) X with h | h
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * X - 1)]
    have hD : (1 + δ) * (2 * X + 1) ≤ 3 * X * S + r * (1 - X ^ 2) := by
      linarith [mul_le_mul_of_nonneg_left hS45 hX0, mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hX1)]
    calc (2 * X - 1) * (2 * X + 1) ≤ (2 * δ * (1 + δ)) * (2 * X + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = 2 * δ * ((1 + δ) * (2 * X + 1)) := by ring
      _ ≤ 2 * δ * (3 * X * S + r * (1 - X ^ 2)) := mul_le_mul_of_nonneg_left hD (by linarith)
  · rw [abs_of_nonpos (by linarith : 2 * X - 1 ≤ 0)]
    have hXq : X * X ≤ 1 / 2 * (1 / 2) := mul_self_le_mul_self hX0 h
    have hS87 : 433 / 500 ≤ S := not_lt.1 fun hc => by have := mul_self_lt_mul_self hS0 hc; linarith
    have hD : (1 + 2 * δ) * (2 * X + 1) ≤ 3 * X * S + r * (1 - X ^ 2) := by
      linarith [mul_le_mul_of_nonneg_left hS87 hX0, mul_nonneg hX0 (sub_nonneg.2 h)]
    calc -(2 * X - 1) * (2 * X + 1) ≤ (2 * δ * (1 + 2 * δ)) * (2 * X + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = 2 * δ * ((1 + 2 * δ) * (2 * X + 1)) := by ring
      _ ≤ 2 * δ * (3 * X * S + r * (1 - X ^ 2)) := mul_le_mul_of_nonneg_left hD (by linarith)

/-- At a corner whose three values differ pairwise by at most `δ ≤ 0.09`, the cotangent of the angle is within `2δ`
of `1/√3`. -/
theorem abs_cot_potAngle_sub_le {y : Fin 3 → ℝ} {δ : ℝ} (hδ : δ ≤ 9 / 100) (h : ∀ i i', |y i - y i'| ≤ δ)
    (i : Fin 3) : |Real.cot (TriPot.potAngle y i) - 1 / √3| ≤ 2 * δ := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (h 0 0)
  have ha := abs_le.1 (h (i + 2) (i + 1))
  have hb1 := abs_le.1 (h (i + 1) i)
  have hb2 := abs_le.1 (h (i + 2) i)
  have E : ∀ x : ℝ, |x| ≤ 1 → Real.exp x ≤ 1 + x + x ^ 2 := fun x hx => by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2
    linarith
  have e1 := Real.add_one_le_exp (y (i + 2) - y (i + 1))
  have e2 := Real.add_one_le_exp (y (i + 1) - y (i + 2))
  have e3 := Real.add_one_le_exp ((y (i + 1) - y i) + (y (i + 2) - y i))
  have f1 := E (y (i + 2) - y (i + 1)) (abs_le.2 ⟨by linarith, by linarith⟩)
  have f2 := E (y (i + 1) - y (i + 2)) (abs_le.2 ⟨by linarith, by linarith⟩)
  have f3 := E ((y (i + 1) - y i) + (y (i + 2) - y i)) (abs_le.2 ⟨by linarith, by linarith⟩)
  have s1 : (y (i + 2) - y (i + 1)) ^ 2 ≤ δ ^ 2 := sq_le_sq' ha.1 ha.2
  have s2 : (y (i + 1) - y (i + 2)) ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have s3 : ((y (i + 1) - y i) + (y (i + 2) - y i)) ^ 2 ≤ (2 * δ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  rw [potAngle_eq_arccos]
  exact abs_cot_arccos_sub_le hδ0 hδ (by nlinarith) (by nlinarith)

/-- The values at the corners of face `k` at `z` are among `u z`, `u (z + e_k)`, `u (z + e_{k+1})`, so three bounds
on their differences bound every pair. -/
theorem near_sector {u : ℤ × ℤ → ℝ} {z : ℤ × ℤ} {k : Fin 6} {δ : ℝ} (h1 : |u (z + ustep k) - u z| ≤ δ)
    (h2 : |u (z + ustep (k + 1)) - u z| ≤ δ) (h3 : |u (z + ustep (k + 1)) - u (z + ustep k)| ≤ δ) (l l' : Fin 3) :
    |u (corner (sector z k).1 ((sector z k).2 + l)) - u (corner (sector z k).1 ((sector z k).2 + l'))| ≤ δ := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h1
  obtain ⟨c0, c1, c2⟩ := corner_sector z k
  have hg : ∀ l : Fin 3, u (corner (sector z k).1 ((sector z k).2 + l)) = u z ∨
      u (corner (sector z k).1 ((sector z k).2 + l)) = u (z + ustep k) ∨
      u (corner (sector z k).1 ((sector z k).2 + l)) = u (z + ustep (k + 1)) := by
    intro l
    fin_cases l <;> simp [c0, c1, c2]
  rcases hg l with hl | hl | hl <;> rcases hg l' with hl' | hl' | hl' <;> simp only [hl, hl'] <;>
    first
    | exact h1
    | exact h2
    | exact h3
    | (rw [abs_sub_comm]; exact h1)
    | (rw [abs_sub_comm]; exact h2)
    | (rw [abs_sub_comm]; exact h3)
    | (rw [sub_self, abs_zero]; exact hδ0)

/-- The same for the angles of face `k` at `z`, given the differences of `u` along its three edges. -/
theorem abs_cot_rowAngle_sub_le {u : ℤ × ℤ → ℝ} {z : ℤ × ℤ} {k : Fin 6} {δ : ℝ} (hδ : δ ≤ 9 / 100)
    (h1 : |u (z + ustep k) - u z| ≤ δ) (h2 : |u (z + ustep (k + 1)) - u z| ≤ δ)
    (h3 : |u (z + ustep (k + 1)) - u (z + ustep k)| ≤ δ) (i : Fin 3) :
    |Real.cot (rowAngle u (sector z k).1 ((sector z k).2 + i)) - 1 / √3| ≤ 2 * δ := by
  rw [rowAngle_add_corner]
  exact abs_cot_potAngle_sub_le hδ (near_sector h1 h2 h3) i

/-- Under the same bounds every angle of face `k` at `z` lies in `[π/4, 5π/12]`, so its sine is positive. -/
theorem sin_rowAngle_pos {u : ℤ × ℤ → ℝ} {z : ℤ × ℤ} {k : Fin 6} {δ : ℝ} (hδ : δ ≤ 9 / 100)
    (h1 : |u (z + ustep k) - u z| ≤ δ) (h2 : |u (z + ustep (k + 1)) - u z| ≤ δ)
    (h3 : |u (z + ustep (k + 1)) - u (z + ustep k)| ≤ δ) (i : Fin 3) :
    0 < Real.sin (rowAngle u (sector z k).1 ((sector z k).2 + i)) := by
  rw [rowAngle_add_corner]
  obtain ⟨a1, a2⟩ := potAngle_mem_of_near (fun l l' => (near_sector h1 h2 h3 l l').trans hδ) i
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-! ## (W) -/

/-- **(W)**: if the corner values on the two faces at the edge from `z` to `z + e_j` (face `j`, with corners `z`,
`z + e_j`, `z + e_{j+1}`, and face `j + 5`, with corners `z`, `z + e_{j+5}`, `z + e_j`) are pairwise within
`δ ≤ 0.09`, the weight of the edge is within `4δ` of `w₀`. -/
theorem abs_latW_sub_le {u : ℤ × ℤ → ℝ} {z : ℤ × ℤ} {j : Fin 6} {δ : ℝ} (hδ : δ ≤ 9 / 100)
    (h1 : |u (z + ustep j) - u z| ≤ δ) (h2 : |u (z + ustep (j + 1)) - u z| ≤ δ)
    (h3 : |u (z + ustep (j + 1)) - u (z + ustep j)| ≤ δ) (h4 : |u (z + ustep (j + 5)) - u z| ≤ δ)
    (h5 : |u (z + ustep j) - u (z + ustep (j + 5))| ≤ δ) :
    |latW u z j - latW₀| ≤ 4 * δ := by
  have h6 : ∀ j : Fin 6, j + 5 + 1 = j := by decide
  have hA := abs_cot_rowAngle_sub_le hδ h1 h2 h3 2
  have hB := abs_cot_rowAngle_sub_le (k := j + 5) hδ h4 (by rw [h6 j]; exact h1) (by rw [h6 j]; exact h5) 1
  have hw : latW₀ = 1 / √3 + 1 / √3 := by
    unfold latW₀
    ring
  obtain ⟨a1, a2⟩ := abs_le.1 hA
  obtain ⟨b1, b2⟩ := abs_le.1 hB
  unfold latW
  rw [hw, abs_le]
  constructor <;> linarith

/-- (W) for the averaged weight `w̄ = ∫₀¹ latW (p • v) dp`: the bounds scale with `p ∈ [0, 1]`. -/
theorem abs_avgW_sub_le {v : ℤ × ℤ → ℝ} {z : ℤ × ℤ} {j : Fin 6} {δ : ℝ} (hδ : δ ≤ 9 / 100)
    (h1 : |v (z + ustep j) - v z| ≤ δ) (h2 : |v (z + ustep (j + 1)) - v z| ≤ δ)
    (h3 : |v (z + ustep (j + 1)) - v (z + ustep j)| ≤ δ) (h4 : |v (z + ustep (j + 5)) - v z| ≤ δ)
    (h5 : |v (z + ustep j) - v (z + ustep (j + 5))| ≤ δ) :
    |avgW v z j - latW₀| ≤ 4 * δ := by
  have h6 : ∀ j : Fin 6, j + 5 + 1 = j := by decide
  have hs : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ a b : ℤ × ℤ, |v a - v b| ≤ δ → |(p • v) a - (p • v) b| ≤ δ := by
    intro p hp a b hab
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hp.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp.2).trans hab
  have hp : ∀ p ∈ Set.Icc (0 : ℝ) 1, |latW (p • v) z j - latW₀| ≤ 4 * δ := fun p hp =>
    abs_latW_sub_le hδ (hs p hp _ _ h1) (hs p hp _ _ h2) (hs p hp _ _ h3) (hs p hp _ _ h4) (hs p hp _ _ h5)
  have hcot : ∀ (k : Fin 6) (i : Fin 3), (∀ p ∈ Set.Icc (0 : ℝ) 1,
      0 < Real.sin (rowAngle (p • v) (sector z k).1 ((sector z k).2 + i))) → ContinuousOn
      (fun p : ℝ => Real.cot (rowAngle (p • v) (sector z k).1 ((sector z k).2 + i))) (Set.Icc 0 1) := by
    intro k i hk
    have hr : Continuous fun p : ℝ => rowAngle (p • v) (sector z k).1 ((sector z k).2 + i) := by
      simpa only [zero_add] using continuous_rowAngle_line 0 v (sector z k).1 ((sector z k).2 + i)
    simp only [Real.cot_eq_cos_div_sin]
    exact ContinuousOn.div (Real.continuous_cos.comp hr).continuousOn (Real.continuous_sin.comp hr).continuousOn
      fun p hp => (hk p hp).ne'
  have hcont : ContinuousOn (fun p : ℝ => latW (p • v) z j) (Set.Icc 0 1) :=
    (hcot j 2 fun p hp => sin_rowAngle_pos hδ (hs p hp _ _ h1) (hs p hp _ _ h2) (hs p hp _ _ h3) 2).add
      (hcot (j + 5) 1 fun p hp => sin_rowAngle_pos hδ (hs p hp _ _ h4) (by rw [h6 j]; exact hs p hp _ _ h1)
        (by rw [h6 j]; exact hs p hp _ _ h5) 1)
  have hint : IntervalIntegrable (fun p : ℝ => latW (p • v) z j) MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have hlo : ∫ _ in (0 : ℝ)..1, (latW₀ - 4 * δ) ≤ avgW v z j :=
    intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint
      fun p hq => by linarith [(abs_le.1 (hp p hq)).1]
  have hhi : avgW v z j ≤ ∫ _ in (0 : ℝ)..1, (latW₀ + 4 * δ) :=
    intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
      fun p hq => by linarith [(abs_le.1 (hp p hq)).2]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hlo hhi
  rw [abs_le]
  constructor <;> linarith

/-- **(W)** for a limit row: `|w̄(y, j) − w₀| ≤ C log(2 + N(y))/(1 + N(y))`, the same `C` for every limit row with
(16)'s bound for the given `K`. -/
theorem exists_abs_avgW_sub_le {d : ℕ} (hd : d = 4 ∨ d = 5) (K : ℝ) :
    ∃ C : ℝ, ∀ Q : CornerRow.ConeLabel → ℝ, FinLimit.IsLimitRow d Q →
      (∀ P : CornerRow.ConeLabel, 1 ≤ P.2.1 → Q P ≤ K * (10 + 8 * Real.log (1 + P.2.1 + P.2.2))) →
      ∀ (y : ℤ × ℤ) (j : Fin 6), |avgW (latLift (rowPos Q)) y j - latW₀| ≤
        C * Real.log (2 + latNorm y) / (1 + latNorm y) := by
  obtain ⟨r, -, hr⟩ := exists_nearEq hd K
  obtain ⟨C₀, hC₀⟩ := exists_abs_sub_le_log_div hd K
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |Real.sin (FinMargin.gapOf d)| + |2 * Real.cot (2 * π / 3 - 2 * π / d)| + latW₀ :=
    ⟨_, rfl⟩
  refine ⟨max (8 * C₀) (3 / 2 * (1 + r) * M), fun Q hQ hK y j => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (2 + latNorm y) / (1 + latNorm y) := ⟨_, rfl⟩
  have hN0 : (0 : ℝ) ≤ latNorm y := Nat.cast_nonneg _
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hCL : ∀ C : ℝ, C * Real.log (2 + latNorm y) / (1 + latNorm y) = C * L := fun C => by
    rw [hL, mul_div_assoc]
  rw [hCL]
  rcases le_or_gt r (latNorm y) with hfar | hnear
  · have hn := hr Q hQ hK y hfar
    have hC := hC₀ Q hQ hK y
    simp only [hCL] at hC
    have h6 : ∀ j : Fin 6, j + 5 + 1 = j := by decide
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (9 / 100) (2 * (C₀ * L)) := ⟨_, rfl⟩
    have hδ9 : δ ≤ 9 / 100 := by
      rw [hδ]
      exact min_le_left _ _
    have hCL0 : 0 ≤ C₀ * L := (abs_nonneg _).trans (hC j)
    have e1 : ∀ k : Fin 6, |latLift (rowPos Q) (y + ustep k) - latLift (rowPos Q) y| ≤ δ := fun k => by
      rw [hδ]
      exact le_min (hn k).1 ((hC k).trans (by linarith))
    have e2 : ∀ k : Fin 6,
        |latLift (rowPos Q) (y + ustep k) - latLift (rowPos Q) (y + ustep (k + 1))| ≤ δ := fun k => by
      rw [hδ]
      refine le_min (hn k).2 ((abs_sub_le _ (latLift (rowPos Q) y) _).trans ?_)
      rw [abs_sub_comm (latLift (rowPos Q) y)]
      linarith [hC k, hC (k + 1)]
    have hW := abs_avgW_sub_le hδ9 (e1 j) (e1 (j + 1)) (by rw [abs_sub_comm]; exact e2 j) (e1 (j + 5))
      (by have h := e2 (j + 5); rw [h6 j, abs_sub_comm] at h; exact h)
    calc |avgW (latLift (rowPos Q)) y j - latW₀| ≤ 4 * δ := hW
      _ ≤ 4 * (2 * (C₀ * L)) := by
          rw [hδ]
          linarith [min_le_right (9 / 100 : ℝ) (2 * (C₀ * L))]
      _ = 8 * C₀ * L := by ring
      _ ≤ max (8 * C₀) (3 / 2 * (1 + r) * M) * L := mul_le_mul_of_nonneg_right (le_max_left _ _) hL0
  · have hlog := two_thirds_le_log_two_add hN0
    have hNr : (latNorm y : ℝ) < r := by exact_mod_cast hnear
    have h1L : 1 ≤ 3 / 2 * (1 + r) * L := by
      rw [hL, mul_div_assoc', le_div_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 3 / 2 * (1 + r))]
    have hm := avgW_mem hd (isLatMargin_of_isLimitRow hQ) y j
    have hw0 := latW₀_pos
    have hM0 : 0 ≤ M := by
      rw [hM]
      positivity
    have hab : |avgW (latLift (rowPos Q)) y j - latW₀| ≤ M := by
      have a1 := neg_abs_le (Real.sin (FinMargin.gapOf d))
      have a2 := le_abs_self (2 * Real.cot (2 * π / 3 - 2 * π / d))
      have a3 := abs_nonneg (2 * Real.cot (2 * π / 3 - 2 * π / d))
      have a4 := abs_nonneg (Real.sin (FinMargin.gapOf d))
      rw [hM, abs_le]
      constructor <;> linarith [hm.1, hm.2]
    calc |avgW (latLift (rowPos Q)) y j - latW₀| ≤ M := hab
      _ ≤ M * (3 / 2 * (1 + r) * L) := le_mul_of_one_le_right hM0 h1L
      _ = 3 / 2 * (1 + r) * M * L := by ring
      _ ≤ max (8 * C₀) (3 / 2 * (1 + r) * M) * L := mul_le_mul_of_nonneg_right (le_max_right _ _) hL0

/-! ## The current, (28) and (29) -/

/-- The current of (28): `J(y, j) = (w₀ − w̄(y, j))(v(y) − v(y + e_j))`. -/
def latJ (v : ℤ × ℤ → ℝ) (y : ℤ × ℤ) (j : Fin 6) : ℝ := (latW₀ - avgW v y j) * (v y - v (y + ustep j))

/-- (28): the current is antisymmetric, `J(y + e_j, j + 3) = −J(y, j)`. -/
theorem latJ_antisymm (v : ℤ × ℤ → ℝ) (y : ℤ × ℤ) (j : Fin 6) :
    latJ v (y + ustep j) (j + 3) = -latJ v y j := by
  unfold latJ
  rw [avgW_symm, ustep_add_add_three]
  ring

/-- `L₀v = L_w̄ v + Σ_j J(·, j)`, for every `v`. -/
theorem latLap_const_eq (v : ℤ × ℤ → ℝ) (z : ℤ × ℤ) :
    latLap (fun _ _ => latW₀) v z = latLap (avgW v) v z + ∑ j, latJ v z j := by
  simp only [latLap, latJ, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **(28)**: for the lift of a limit row, `L₀q̃ = (2π − 12π/d) δ₀ + div J` with `div J(z) = Σ_j J(z, j)`; the
plan's `−c_d` is `2π − 12π/d`. -/
theorem latLap_const_eq_of_isLimitRow {d : ℕ} (hd : d = 4 ∨ d = 5) {Q : CornerRow.ConeLabel → ℝ}
    (h : FinLimit.IsLimitRow d Q) (z : ℤ × ℤ) :
    latLap (fun _ _ => latW₀) (latLift (rowPos Q)) z =
      (if z = 0 then 2 * π - 12 * π / d else 0) + ∑ j, latJ (latLift (rowPos Q)) z j := by
  rw [latLap_const_eq]
  split_ifs with hz
  · rw [hz, latLap_zero_of_isLimitRow hd h]
  · rw [latLap_eq_zero_of_isLimitRow hd h hz, zero_add]

/-- **(29)**: `|J(y, j)| ≤ C log²(2 + N(y))/(1 + N(y))²`, the same `C` for every limit row with (16)'s bound for the
given `K`. -/
theorem exists_abs_latJ_le {d : ℕ} (hd : d = 4 ∨ d = 5) (K : ℝ) :
    ∃ C : ℝ, ∀ Q : CornerRow.ConeLabel → ℝ, FinLimit.IsLimitRow d Q →
      (∀ P : CornerRow.ConeLabel, 1 ≤ P.2.1 → Q P ≤ K * (10 + 8 * Real.log (1 + P.2.1 + P.2.2))) →
      ∀ (y : ℤ × ℤ) (j : Fin 6), |latJ (latLift (rowPos Q)) y j| ≤
        C * Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2 := by
  obtain ⟨C₁, hC₁⟩ := exists_abs_avgW_sub_le hd K
  obtain ⟨C₀, hC₀⟩ := exists_abs_sub_le_log_div hd K
  refine ⟨C₁ * C₀, fun Q hQ hK y j => ?_⟩
  have h1 := hC₁ Q hQ hK y j
  have h2 := hC₀ Q hQ hK y j
  unfold latJ
  rw [abs_mul, abs_sub_comm latW₀, abs_sub_comm (latLift (rowPos Q) y)]
  exact (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)).trans_eq (by rw [div_mul_div_comm]; ring)

end

end FixedSep.LatCurrent
