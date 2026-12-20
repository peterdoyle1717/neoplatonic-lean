import FixedSep.Contraction

/-!
# Validation tests for the discrete conformal packet (D1–D5)

Controls of the G1 spec `notes/g1-specs/2026-10-17-fixedsep-discrete.md` §3 (revised after the
audit). Positive controls: the equilateral face and the hexagonal star at `q = 0`; the
contraction (14) on the star, at error `0` (it returns `q` itself) and at a positive error
(target centre angle sum `2π − 1/1000`, reached by a nonzero row). Negative
controls each satisfy every hypothesis of the theorem they test but one, and fail its
conclusion: the octahedron with every vertex free (energy positivity needs pinning), the
isosceles face with legs `0.51` (the local bound (35) needs the margin), and the one-face
balance control of the audit (triangle balance needs angle sums `π`).
-/

namespace FixedSep.DiscreteTests

open FixedSep Net Real

/-- One triangle. -/
abbrev tri : Net := { V := 3, faces := [(0, 1, 2)] }

/-- The hexagonal star: centre `0`, rim `1, …, 6`. -/
abbrev star6 : Net :=
  { V := 7, faces := [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 6), (0, 6, 1)] }

/-- The octahedron (as in `FixedSep.Tests.octa`). -/
abbrev octa6 : Net :=
  { V := 6, faces := [(0,1,2), (1,3,2), (3,4,2), (4,0,2), (1,0,5), (3,1,5), (4,3,5), (0,4,5)] }

/-! ## Positive controls -/

/-- The equilateral face: angles `π/3`, sines `√3/2`, cotangents `1/√3`. -/
theorem tri_equilateral (j : Fin 3) : tri.angle 0 (0, 1, 2) j = π / 3 ∧
    Real.sin (tri.angle 0 (0, 1, 2) j) = √3 / 2 ∧ Real.cot (tri.angle 0 (0, 1, 2) j) = 1 / √3 :=
  ⟨angle_zero _ j, sin_angle_zero _ j, cot_angle_zero _ j⟩

/-- The angles of the equilateral face sum to `π` (`angle_sum`). -/
example : ∑ j, tri.angle 0 (0, 1, 2) j = π :=
  angle_sum (by rw [sin_angle_zero]; positivity)

/-- The hexagonal star is flat at its centre. -/
theorem star6_flat : star6.angleExcess 0 0 = 0 := by
  simp only [Net.angleExcess, angle_zero, Fin.sum_univ_three, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  simp (config := { decide := true })
  ring

theorem star6_sineMargin : star6.SineMargin 0 (√3 / 2) := sineMargin_zero

theorem star6_pinnedConnected : star6.PinnedConnected {0} := by
  intro v hv
  rw [Finset.mem_singleton] at hv
  subst hv
  exact ⟨1, by decide, Relation.ReflTransGen.single (by decide)⟩

/-- `A` at the centre of the star: `(A φ) 0 = 4√3 φ 0` for rows supported at the centre. -/
theorem star6_lap (φ : Fin 7 → ℝ) (hφ : ∀ v, v ≠ 0 → φ v = 0) :
    star6.lap 0 φ 0 = 4 * √3 * φ 0 := by
  have h1 := hφ 1 (by decide)
  have h2 := hφ 2 (by decide)
  have h3 := hφ 3 (by decide)
  have h4 := hφ 4 (by decide)
  have h5 := hφ 5 (by decide)
  have h6 := hφ 6 (by decide)
  simp only [Net.lap, Net.angleD, cot_angle_zero, Fin.sum_univ_three, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  simp (config := { decide := true }) [Net.faceVertex, h1, h2, h3, h4, h5, h6]
  have h3' : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- The energy pairing on the star (`lap_pairing`): `D(φ) = 4√3 φ(0)²` at the centre. -/
theorem star6_energy (φ : Fin 7 → ℝ) (hφ : ∀ v, v ≠ 0 → φ v = 0) :
    star6.energy 0 φ = 4 * √3 * φ 0 ^ 2 := by
  rw [Net.energy, ← lap_pairing, Finset.sum_eq_single 0 (fun v _ hv => by rw [hφ v hv, mul_zero])
    (by simp), star6_lap φ hφ]
  ring

/-! ## Negative controls -/

/-- Energy positivity needs pinning: on the octahedron at `q = 0` with every vertex free, the
margin holds and the constant row `1` is a nonzero free row of energy `0`. -/
theorem octa6_energy_one : octa6.energy 0 (fun _ => 1) = 0 := by
  simp [Net.energy, Net.energyForm, Net.energyFormT]

theorem octa6_not_pinnedConnected : ¬ octa6.PinnedConnected Finset.univ := by
  intro hP
  have := energy_pos (by positivity) sineMargin_zero hP (φ := fun _ => 1)
    (fun v hv => absurd (Finset.mem_univ v) hv) (fun h => by simpa using congrFun h 0)
  rw [octa6_energy_one] at this
  exact lt_irrefl _ this

/-- The isosceles face with base `1` and legs `0.51` (`q = (0, 0, log 0.51)`). -/
noncomputable def qIso : Fin 3 → ℝ := ![0, 0, Real.log (51 / 100)]

/-- The local bound (35) needs the margin: at `τ = 1/2` it fails for `φ = (1, 0, 1/2)`. -/
theorem iso_sq_sub_gt :
    ¬ ((![1, 0, 1 / 2] 0 - ![1, 0, 1 / 2] 1 : ℝ) ^ 2 ≤
      tri.energyFormT qIso ![1, 0, 1 / 2] ![1, 0, 1 / 2] (0, 1, 2) / (1 / 2) ^ 2) := by
  have hexp : Real.exp (Real.log (51 / 100)) = 51 / 100 := Real.exp_log (by norm_num)
  have hs : TriStrict (51 / 100) (51 / 100) 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  have hK : heronK (51 / 100) (51 / 100) 1 = √(404 / 10000) := by
    rw [heronK]; norm_num
  have hK1 : heronK (51 / 100) 1 (51 / 100) = √(404 / 10000) := by
    rw [heronK]; norm_num
  have hK2 : heronK 1 (51 / 100) (51 / 100) = √(404 / 10000) := by
    rw [heronK]; norm_num
  have h0 : tri.angle qIso (0, 1, 2) 0 = triAngle (51 / 100) (51 / 100) 1 := by
    simp [Net.angle, Net.faceVertex, qIso, hexp]
  have h1 : tri.angle qIso (0, 1, 2) 1 = triAngle (51 / 100) 1 (51 / 100) := by
    simp [Net.angle, Net.faceVertex, qIso, hexp]
  have h2 : tri.angle qIso (0, 1, 2) 2 = triAngle 1 (51 / 100) (51 / 100) := by
    simp [Net.angle, Net.faceVertex, qIso, hexp]
  have e : tri.energyFormT qIso ![1, 0, 1 / 2] ![1, 0, 1 / 2] (0, 1, 2) =
      (202 / 10000) / √(404 / 10000) := by
    simp only [Net.energyFormT, Fin.sum_univ_three]
    rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, h0, h1, h2,
      cot_triAngle hs, cot_triAngle hs.rot, cot_triAngle hs.rot.rot]
    rw [triCot, triCot, triCot, hK, hK1, hK2]
    generalize √(404 / 10000) = K
    simp [Net.faceVertex]
    ring
  rw [e]
  have hK0 : (808 / 10000 : ℝ) < √(404 / 10000) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hKp : (0 : ℝ) < √(404 / 10000) := lt_trans (by norm_num) hK0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [not_le, div_div, div_lt_iff₀ (by positivity),
    show (1 - 0 : ℝ) ^ 2 * (√(404 / 10000) * (1 / 2) ^ 2) = √(404 / 10000) / 4 by ring]
  linarith

/-- Consequently the margin `1/2` fails on that face (the minimum sine is about `0.197`). -/
theorem iso_not_margin : ¬ ∀ j, (1 / 2 : ℝ) ≤ Real.sin (tri.angle qIso (0, 1, 2) j) :=
  fun h => iso_sq_sub_gt (sq_sub_le_energyFormT ![1, 0, 1 / 2] (by norm_num) h 0 1)

/-- The audit's control for triangle balance: one equilateral face, all vertices free, `q = 0`,
reference angles `2π` (sum `6π ≠ π`). The vertex errors vanish, so their dual bound `0` holds,
but the angle excess `−5π/3` at each vertex pairs with the constant row `−1` (energy `0`) to
`5π > 0`: no dual bound holds. -/
theorem tri_balance_needed :
    (∀ v, ((tri.faces.map fun f => ∑ j : Fin 3,
      if tri.faceVertex f j = v then 2 * π else 0).sum - 2 * π) = 0) ∧
    tri.DualLe Finset.univ 0 (fun v => (tri.faces.map fun f => ∑ j : Fin 3,
      if tri.faceVertex f j = v then 2 * π else 0).sum - 2 * π) 0 ∧
    tri.SineMargin 0 (√3 / 2) ∧
    (∑ _j : Fin 3, (2 * π : ℝ)) ≠ π ∧
    ∀ M, ¬ tri.DualLe Finset.univ 0 (tri.angleExcess 0) M := by
  have hδ : ∀ v : Fin 3, ((tri.faces.map fun f => ∑ j : Fin 3,
      if tri.faceVertex f j = v then 2 * π else 0).sum - 2 * π) = 0 := by
    intro v
    fin_cases v <;> simp (config := { decide := true }) [Net.faceVertex, Fin.sum_univ_three]
  refine ⟨hδ, fun φ _ => by simp only [hδ, zero_mul, Finset.sum_const_zero, le_refl],
    sineMargin_zero, ?_, fun M hM => ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    intro h
    have : (3 : ℝ) * (2 * π) = π := by exact_mod_cast h
    linarith [Real.pi_pos]
  · have hE : tri.energy 0 (fun _ => -1) = 0 := by
      simp [Net.energy, Net.energyForm, Net.energyFormT]
    have := hM (fun _ => -1) (fun v hv => absurd (Finset.mem_univ v) hv)
    rw [hE, Real.sqrt_zero, mul_zero] at this
    have hA : ∀ v : Fin 3, tri.angleExcess 0 v = π / 3 - 2 * π := by
      intro v
      simp only [Net.angleExcess, angle_zero]
      fin_cases v <;> simp (config := { decide := true }) [Net.faceVertex, Fin.sum_univ_three]
    simp only [hA, Fin.sum_univ_three] at this
    linarith [Real.pi_pos]

/-! ## The contraction (D4) on the star -/

theorem star6_freeRow {φ : Fin 7 → ℝ} (hφ : star6.FreeRow {0} φ) : ∀ v, v ≠ 0 → φ v = 0 :=
  fun v hv => hφ v (by simpa using hv)

theorem sqrt3_half_pos : (0 : ℝ) < √3 / 2 := by positivity

theorem sqrt3_half_le_one : √3 / 2 ≤ 1 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

theorem sqrt3_half_pow_six : (√3 / 2) ^ 6 / 384 = 27 / 24576 := by
  rw [div_pow, show √3 ^ 6 = (√3 ^ 2) ^ 3 by ring, Real.sq_sqrt (by norm_num)]
  norm_num

/-- (14) at error `0` on the star (`σ = 0`, `free = {0}`, `τ = √3/2`): the row it returns is
`q = 0` itself, by the uniqueness clause. -/
theorem star6_flat_near_zero :
    ∃ q' : Fin 7 → ℝ, (∀ v, v ≠ 0 → q' v = 0) ∧ star6.angleExcess q' 0 = 0 ∧
      √(star6.energy 0 q') ≤ 0 ∧ q' = 0 := by
  have hF : star6.DualLe {0} 0 (star6.angleExcess 0 - 0) 0 := by
    intro φ hφ
    rw [Finset.sum_eq_single 0 (fun v _ hv => by rw [star6_freeRow hφ v hv, mul_zero]) (by simp)]
    simp [star6_flat]
  obtain ⟨q', hpin, hflat, hD, -, -, huniq⟩ :=
    exists_flat_near (N := star6) sqrt3_half_pos sqrt3_half_le_one star6_sineMargin
      star6_pinnedConnected le_rfl hF (by positivity)
  have h0 : (0 : Fin 7 → ℝ) = q' := huniq 0 (fun _ _ => rfl)
    (fun v hv => by rw [Finset.mem_singleton] at hv; subst hv; simpa using star6_flat)
    (by rw [sub_self, FixedSep.energy_zero, Real.sqrt_zero, mul_zero])
  refine ⟨q', fun v hv => hpin v (by simpa using hv), hflat 0 (Finset.mem_singleton_self 0), ?_,
    h0.symm⟩
  simpa using hD

/-- The target of the positive-error control: centre angle sum `2π − 1/1000`. -/
noncomputable def sigmaStar : Fin 7 → ℝ := fun v => if v = 0 then -(1 / 1000) else 0

/-- (14) at a positive error on the star (`σ = sigmaStar`, `free = {0}`, `τ = √3/2`,
`e = (1/1000)/√(4√3)`, so `0 < e ≤ τ⁶/384 = 27/24576`): it returns a nonzero row, supported at
the centre, with centre angle excess `−1/1000`, energy distance at most `2e` and sines at least
`√3/4`. -/
theorem star6_flat_near_pos :
    ∃ q' : Fin 7 → ℝ, (∀ v, v ≠ 0 → q' v = 0) ∧ star6.angleExcess q' 0 = -(1 / 1000) ∧
      q' ≠ 0 ∧ √(star6.energy 0 q') ≤ 2 * ((1 / 1000) / √(4 * √3)) ∧
      star6.SineMargin q' (√3 / 4) := by
  have h4 : (0 : ℝ) < 4 * √3 := by positivity
  have hs : 0 < √(4 * √3) := Real.sqrt_pos.2 h4
  have hs1 : 1 ≤ √(4 * √3) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt
      (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3])
  have he : 0 ≤ (1 / 1000 : ℝ) / √(4 * √3) := by positivity
  have heτ : (1 / 1000 : ℝ) / √(4 * √3) ≤ (√3 / 2) ^ 6 / 384 := by
    rw [sqrt3_half_pow_six]
    calc (1 / 1000 : ℝ) / √(4 * √3) ≤ 1 / 1000 := div_le_self (by norm_num) hs1
      _ ≤ 27 / 24576 := by norm_num
  have hF : star6.DualLe {0} 0 (star6.angleExcess 0 - sigmaStar) ((1 / 1000) / √(4 * √3)) := by
    intro φ hφ
    have hφ0 := star6_freeRow hφ
    rw [Finset.sum_eq_single 0 (fun v _ hv => by rw [hφ0 v hv, mul_zero]) (by simp),
      star6_energy φ hφ0, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have hσ : (star6.angleExcess 0 - sigmaStar) 0 = 1 / 1000 := by
      simp [sigmaStar, star6_flat]
    rw [hσ, show (1 / 1000 : ℝ) / √(4 * √3) * (√(4 * √3) * |φ 0|) = 1 / 1000 * |φ 0| by
      field_simp]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
  obtain ⟨q', hpin, hflat, hD, hmargin, -, -⟩ :=
    exists_flat_near (N := star6) sqrt3_half_pos sqrt3_half_le_one star6_sineMargin
      star6_pinnedConnected he hF heτ
  have hc : star6.angleExcess q' 0 = -(1 / 1000) := by
    simpa [sigmaStar] using hflat 0 (Finset.mem_singleton_self 0)
  refine ⟨q', fun v hv => hpin v (by simpa using hv), hc, fun h => ?_, by simpa using hD,
    by rw [show √3 / 4 = √3 / 2 / 2 by ring]; exact hmargin⟩
  rw [h, star6_flat] at hc
  norm_num at hc

end FixedSep.DiscreteTests
