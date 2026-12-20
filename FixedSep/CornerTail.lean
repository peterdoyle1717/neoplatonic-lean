import FixedSep.LatCorrect
import FixedSep.LatKernel
import FixedSep.LatCurrent

/-!
# E1b part 4, packet 19: the corner tail

The end of step 7, as `notes/e1-trial/E1B4-PLAN.md` §1 states it and §2 proves it. For a limit row `Q` of part 1
(`d = 4, 5`, (16) for `K`), with `q̃ = latLift (rowPos Q)`, packet 15's kernel `g`, packet 17's current `J = latJ q̃`
and packet 18's correction `v = latV g J`, the remainder `q̃ − (c_d/π) g − v`, `c_d/π = 12/d − 2`, is `L₀`-harmonic
by (28), (K) and (31) and grows at most logarithmically, so it is constant by (L). Then
`D_e(q̃ − (c_d/π) ℓ) = (c_d/π) D_e(g − ℓ) + D_e v`, and (26) and (33) give (4) on the lattice, `(c_d/π) ℓ` being
`((6/d − 1)/2) log ‖·‖`. At a cone label `P = (k, a, b)` with `a ≥ 1`, `Q P` and `coneR P` are `q̃` and `‖·‖` at
`z = secPt 0 a b`, and `coneNbr d j P` sits at `z + e_{j−1}`, so the tail of `IsLimitRow.isCornerRow` is (4) at `z`.
With `LogBound.exists_isLimitRow_le`, which supplies a limit row with (16), this gives `CornerRowExists d`.
-/

set_option autoImplicit false

namespace FixedSep.CornerTail

open FixedSep Seam LatDev LatChart LatLift AvgOp LatGreen LatDefect LatExpand LatGrad LatKernel LatCurrent
  LatCorrect LatTail CornerRow ConeLab FinRow
open scoped Real

/-! ## Two one-variable facts -/

/-- `log² x ≤ 4x` for `x ≥ 1`, from `log √x ≤ √x − 1`. -/
theorem log_sq_le_four_mul {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < x))
  rw [Real.log_sqrt (by linarith)] at h1
  have hs : Real.log x ≤ 2 * √x := by linarith
  calc Real.log x ^ 2 ≤ (2 * √x) ^ 2 := pow_le_pow_left₀ h0 hs 2
    _ = 4 * x := by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num

/-- `log³(2 + t)/(1 + t) ≤ 8 log(2 + t)` for `t ≥ 0`. -/
theorem log_cube_div_le {t : ℝ} (ht : 0 ≤ t) : Real.log (2 + t) ^ 3 / (1 + t) ≤ 8 * Real.log (2 + t) := by
  have h0 : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
  have h2 := log_sq_le_four_mul (show (1 : ℝ) ≤ 2 + t by linarith)
  have h3 : Real.log (2 + t) * Real.log (2 + t) ^ 2 ≤ Real.log (2 + t) * (4 * (2 + t)) :=
    mul_le_mul_of_nonneg_left h2 h0
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg ht h0]

/-! ## The remainder `q̃ − (c_d/π) g − v` is constant -/

/-- By (28), (K) and (31), the remainder is `L₀`-harmonic. -/
theorem latLap_rem_eq_zero {d : ℕ} (hd : d = 4 ∨ d = 5) {Q : ConeLabel → ℝ} (h : FinLimit.IsLimitRow d Q)
    {g : ℤ × ℤ → ℝ} (hL : ∀ z, latLap (fun _ _ => latW₀) g z = if z = 0 then -π else 0)
    (hb : ∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm z))) {CJ : ℝ}
    (hJb : ∀ y j, |latJ (latLift (rowPos Q)) y j| ≤ CJ * Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2)
    (z : ℤ × ℤ) :
    latLap (fun _ _ => latW₀) (fun y => latLift (rowPos Q) y - (12 / d - 2) * g y -
      latV g (latJ (latLift (rowPos Q))) y) z = 0 := by
  show latLap (fun _ _ => latW₀)
    (latLift (rowPos Q) - (12 / (d : ℝ) - 2) • g - latV g (latJ (latLift (rowPos Q)))) z = 0
  rw [latLap_sub, latLap_sub, latLap_smul, latLap_const_eq_of_isLimitRow hd h, hL,
    latLap_latV hL hb (latJ_antisymm _) hJb]
  split_ifs <;> ring

/-- The remainder grows at most logarithmically (packet 11's bound for `q̃`, (K) and (32)), so by (L) it is
constant. -/
theorem rem_eq_rem_zero {d : ℕ} (hd : d = 4 ∨ d = 5) {Q : ConeLabel → ℝ} (h : FinLimit.IsLimitRow d Q) {K : ℝ}
    (hK : ∀ P : ConeLabel, 1 ≤ P.2.1 → Q P ≤ K * (10 + 8 * Real.log (1 + P.2.1 + P.2.2)))
    {g : ℤ × ℤ → ℝ} (hL : ∀ z, latLap (fun _ _ => latW₀) g z = if z = 0 then -π else 0)
    (hb : ∀ z, 0 ≤ g z ∧ g z ≤ π / latW₀ * (10 + 8 * Real.log (1 + latNorm z))) {CJ : ℝ}
    (hJb : ∀ y j, |latJ (latLift (rowPos Q)) y j| ≤ CJ * Real.log (2 + latNorm y) ^ 2 / (1 + latNorm y) ^ 2)
    (y : ℤ × ℤ) :
    latLift (rowPos Q) y - (12 / d - 2) * g y - latV g (latJ (latLift (rowPos Q))) y =
      latLift (rowPos Q) 0 - (12 / d - 2) * g 0 - latV g (latJ (latLift (rowPos Q))) 0 := by
  obtain ⟨Av, hA⟩ := exists_abs_latV_le hL hb
  have hc : 0 < (12 / (d : ℝ) - 2) := by rcases hd with rfl | rfl <;> norm_num
  have hw : 0 < π / latW₀ := div_pos Real.pi_pos latW₀_pos
  have hcw := mul_pos hc hw
  have hB : 0 ≤ 8 * (|K| + (12 / d - 2) * (π / latW₀) + |Av * CJ|) := by
    have := abs_nonneg K; have := abs_nonneg (Av * CJ); linarith
  refine eq_of_harmonic_le_log latW₀_pos (latLap_rem_eq_zero hd h hL hb hJb)
    (A := 10 * (|K| + (12 / d - 2) * (π / latW₀))) hB (fun x => ?_) y
  dsimp only
  have hN : (0 : ℝ) ≤ latNorm x := Nat.cast_nonneg _
  have hX0 : 0 ≤ Real.log (2 + (latNorm x : ℝ)) := Real.log_nonneg (by linarith)
  have h10 : 0 ≤ Real.log (1 + (latNorm x : ℝ)) := Real.log_nonneg (by linarith)
  have h1 : Real.log (1 + (latNorm x : ℝ)) ≤ Real.log (2 + latNorm x) := Real.log_le_log (by linarith) (by linarith)
  obtain ⟨hq0, hq1⟩ := latLift_mem_log h hK x
  obtain ⟨hg0, hg1⟩ := hb x
  have hv : |latV g (latJ (latLift (rowPos Q))) x| ≤ |Av * CJ| * (8 * Real.log (2 + latNorm x)) := by
    calc _ ≤ Av * CJ * Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x) := hA _ _ hJb x
      _ = Av * CJ * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x)) := by ring
      _ ≤ |Av * CJ| * (Real.log (2 + latNorm x) ^ 3 / (1 + latNorm x)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (div_nonneg (pow_nonneg hX0 3) (by linarith))
      _ ≤ |Av * CJ| * (8 * Real.log (2 + latNorm x)) :=
          mul_le_mul_of_nonneg_left (log_cube_div_le hN) (abs_nonneg _)
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  have f1 : K * (10 + 8 * Real.log (1 + latNorm x)) ≤ |K| * (10 + 8 * Real.log (2 + latNorm x)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg K))
  have f2 : (12 / d - 2) * g x ≤ (12 / d - 2) * (π / latW₀) * (10 + 8 * Real.log (2 + latNorm x)) := by
    calc (12 / d - 2) * g x ≤ (12 / d - 2) * (π / latW₀ * (10 + 8 * Real.log (1 + latNorm x))) :=
          mul_le_mul_of_nonneg_left hg1 hc.le
      _ ≤ (12 / d - 2) * (π / latW₀ * (10 + 8 * Real.log (2 + latNorm x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hw.le) hc.le
      _ = _ := by ring
  have f3 : 0 ≤ (12 / d - 2) * g x := mul_nonneg hc.le hg0
  have f4 : 0 ≤ (12 / d - 2) * (π / latW₀) * Real.log (2 + latNorm x) := mul_nonneg hcw.le hX0
  have f5 : 0 ≤ |K| * Real.log (2 + latNorm x) := mul_nonneg (abs_nonneg K) hX0
  have f6 : 0 ≤ |Av * CJ| * Real.log (2 + latNorm x) := mul_nonneg (abs_nonneg _) hX0
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg K]

/-! ## (4) on the lattice -/

/-- (4): `|D_e(q̃ − ((6/d − 1)/2) log ‖·‖)(z)| ≤ C log³(2 + N(z))/(1 + N(z))²` at every `z`, one `C` for every limit
row with (16) for `K`. -/
theorem exists_abs_latD_corner_le {d : ℕ} (hd : d = 4 ∨ d = 5) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ConeLabel → ℝ, FinLimit.IsLimitRow d Q →
      (∀ P : ConeLabel, 1 ≤ P.2.1 → Q P ≤ K * (10 + 8 * Real.log (1 + P.2.1 + P.2.2))) →
      ∀ (z : ℤ × ℤ) (e : Fin 6),
        |latD e (fun y => latLift (rowPos Q) y - (6 / d - 1) / 2 * Real.log ‖latZ y‖) z| ≤
          C * Real.log (2 + latNorm z) ^ 3 / (1 + latNorm z) ^ 2 := by
  obtain ⟨g, hL, -, hb, -⟩ := exists_kernel
  obtain ⟨CJ, hJ⟩ := exists_abs_latJ_le hd K
  obtain ⟨C₄, hC₄⟩ := exists_abs_latD_sub_ell_le hL hb
  obtain ⟨B, hB⟩ := exists_abs_latD_latV_le hL hb
  have hc : 0 < (12 / (d : ℝ) - 2) := by rcases hd with rfl | rfl <;> norm_num
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₄0 : 0 ≤ C₄ := by
    have := (abs_nonneg _).trans (hC₄ 0 0)
    rwa [latNorm_zero, Nat.cast_zero, add_zero, one_pow, div_one] at this
  have hcC : 0 ≤ (12 / d - 2) * C₄ / Real.log 2 ^ 3 := div_nonneg (mul_nonneg hc.le hC₄0) (pow_nonneg hl2.le 3)
  refine ⟨(12 / d - 2) * C₄ / Real.log 2 ^ 3 + |B * CJ|, add_nonneg hcC (abs_nonneg _), fun Q hQ hK z e => ?_⟩
  have hrem := rem_eq_rem_zero hd hQ hK hL hb (hJ Q hQ hK)
  have hsplit : latD e (fun y => latLift (rowPos Q) y - (6 / d - 1) / 2 * Real.log ‖latZ y‖) z =
      (12 / d - 2) * latD e (fun y => g y - ell y) z + latD e (latV g (latJ (latLift (rowPos Q)))) z := by
    simp only [latD, ell]
    linear_combination hrem (z + ustep e) - hrem z
  have hN0 : (0 : ℝ) ≤ latNorm z := Nat.cast_nonneg _
  have hLl : Real.log 2 ≤ Real.log (2 + latNorm z) := Real.log_le_log (by norm_num) (by linarith)
  have hL3 : Real.log 2 ^ 3 ≤ Real.log (2 + latNorm z) ^ 3 := pow_le_pow_left₀ hl2.le hLl 3
  have hD1 : (0 : ℝ) < (1 + latNorm z) ^ 2 := by positivity
  have hD : ((1 : ℝ) + latNorm z) ^ 2 ≤ (1 + latNorm z) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have t1 : |(12 / d - 2) * latD e (fun y => g y - ell y) z| ≤
      (12 / d - 2) * C₄ / Real.log 2 ^ 3 * Real.log (2 + latNorm z) ^ 3 / (1 + latNorm z) ^ 2 := by
    rw [abs_mul, abs_of_pos hc]
    calc (12 / d - 2) * |latD e (fun y => g y - ell y) z| ≤ (12 / d - 2) * (C₄ / (1 + latNorm z) ^ 3) :=
          mul_le_mul_of_nonneg_left (hC₄ z e) hc.le
      _ ≤ (12 / d - 2) * (C₄ / (1 + latNorm z) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC₄0 hD1 hD) hc.le
      _ = (12 / d - 2) * C₄ / Real.log 2 ^ 3 * Real.log 2 ^ 3 / (1 + latNorm z) ^ 2 := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 3 hl2.ne')]; ring
      _ ≤ (12 / d - 2) * C₄ / Real.log 2 ^ 3 * Real.log (2 + latNorm z) ^ 3 / (1 + latNorm z) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL3 hcC) hD1.le
  have t2 : |latD e (latV g (latJ (latLift (rowPos Q)))) z| ≤
      |B * CJ| * Real.log (2 + latNorm z) ^ 3 / (1 + latNorm z) ^ 2 := by
    calc _ ≤ B * CJ * Real.log (2 + latNorm z) ^ 3 / (1 + latNorm z) ^ 2 := hB _ _ (hJ Q hQ hK) z e
      _ ≤ |B * CJ| * Real.log (2 + latNorm z) ^ 3 / (1 + latNorm z) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hl2.le.trans hLl) 3)) hD1.le
  rw [hsplit]
  calc _ ≤ |(12 / d - 2) * latD e (fun y => g y - ell y) z| + |latD e (latV g (latJ (latLift (rowPos Q)))) z| :=
        abs_add_le _ _
    _ ≤ (12 / d - 2) * C₄ / Real.log 2 ^ 3 * Real.log (2 + latNorm z) ^ 3 / (1 + latNorm z) ^ 2 +
          |B * CJ| * Real.log (2 + latNorm z) ^ 3 / (1 + latNorm z) ^ 2 := add_le_add t1 t2
    _ = ((12 / d - 2) * C₄ / Real.log 2 ^ 3 + |B * CJ|) * Real.log (2 + latNorm z) ^ 3 / (1 + latNorm z) ^ 2 := by
        ring

/-! ## From the lattice to the cone labels -/

/-- The label of a lattice point has its norm. -/
theorem norm_latPt_latPos (w : ℤ × ℤ) : ‖latPt (latPos w).1 (latPos w).2‖ = ‖latZ w‖ := by
  by_cases hw : w = 0
  · subst hw
    simp [latPos_zero, latZ, latPt]
  · obtain ⟨s, a, b, ha, rfl⟩ := exists_secPt_of_ne_zero hw
    rw [latPos_secPt s ha b, norm_latZ_secPt]

theorem coneR_eq_norm (k a b : ℕ) : coneR (k, a, b) = ‖latZ (secPt 0 a b)‖ := by
  rw [coneR, norm_latZ_secPt]

theorem coneR_coneNbr_eq_norm (d : ℕ) (j : Fin 6) (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    coneR (coneNbr d j (k, a, b)) = ‖latZ (secPt 0 a b + ustep (j - 1))‖ := by
  rw [coneR, coneNbr_snd, ← norm_latPt_latPos, latPos_secPt_add 0 (j - 1) ha b, sub_add_cancel, sub_zero]

theorem eq_latLift_secPt {d : ℕ} {Q : ConeLabel → ℝ} (h : FinLimit.IsLimitRow d Q) (k : ℕ) {a : ℕ} (ha : 1 ≤ a)
    (b : ℕ) : Q (k, a, b) = latLift (rowPos Q) (secPt 0 a b) := by
  rw [h.rot k a b, latLift, latPos_secPt 0 ha b, rowPos]

theorem coneNbr_eq_latLift {d : ℕ} {Q : ConeLabel → ℝ} (h : FinLimit.IsLimitRow d Q) (j : Fin 6) (k : ℕ) {a : ℕ}
    (ha : 1 ≤ a) (b : ℕ) : Q (coneNbr d j (k, a, b)) = latLift (rowPos Q) (secPt 0 a b + ustep (j - 1)) := by
  rw [show Q (coneNbr d j (k, a, b)) = rowPos Q (coneNbr d j (k, a, b)).2 from congrFun (eq_rowPos h.rot) _,
    coneNbr_snd, latLift, latPos_secPt_add 0 (j - 1) ha b, sub_add_cancel, sub_zero]

/-! ## The tail and the corner rows -/

/-- The tail, `IsLimitRow.isCornerRow`'s hypothesis, for a limit row with (16): (4) at `z = secPt 0 a b`, with
`log(2 + N) ≤ 3 log ‖z‖` and `1 + N ≥ ‖z‖` for `‖z‖ ≥ 2`. -/
theorem exists_cornerDev_tail {d : ℕ} (hd : d = 4 ∨ d = 5) {Q : ConeLabel → ℝ} (h : FinLimit.IsLimitRow d Q) {K : ℝ}
    (hK : ∀ P : ConeLabel, 1 ≤ P.2.1 → Q P ≤ K * (10 + 8 * Real.log (1 + P.2.1 + P.2.2))) :
    ∃ C r₁ : ℝ, 2 ≤ r₁ ∧ ∀ P : ConeLabel, 1 ≤ P.2.1 → r₁ ≤ coneR P → ∀ j : Fin 6,
      |cornerDev d Q (coneNbr d j P) - cornerDev d Q P| ≤ C * Real.log (coneR P) ^ 3 / coneR P ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_latD_corner_le hd K
  refine ⟨27 * C, 2, le_rfl, fun P hP hr j => ?_⟩
  obtain ⟨k, a, b⟩ := P
  have ha : 1 ≤ a := hP
  have hdiff : cornerDev d Q (coneNbr d j (k, a, b)) - cornerDev d Q (k, a, b) =
      latD (j - 1) (fun y => latLift (rowPos Q) y - (6 / d - 1) / 2 * Real.log ‖latZ y‖) (secPt 0 a b) := by
    simp only [cornerDev, latD]
    rw [coneNbr_eq_latLift h j k ha b, eq_latLift_secPt h k ha b, coneR_coneNbr_eq_norm d j k ha b,
      coneR_eq_norm k a b]
  rw [hdiff, coneR_eq_norm k a b]
  rw [coneR_eq_norm k a b] at hr
  have hb := hC Q h hK (secPt 0 a b) (j - 1)
  have hNr : ‖latZ (secPt 0 a b)‖ ≤ latNorm (secPt 0 a b) := norm_latZ_le _
  have hrN : √3 / 2 * latNorm (secPt 0 a b) ≤ ‖latZ (secPt 0 a b)‖ := latNorm_le_norm_latZ _
  have hN0 : (0 : ℝ) ≤ latNorm (secPt 0 a b) := Nat.cast_nonneg _
  have hs3 : 1 ≤ √3 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hN2 : (latNorm (secPt 0 a b) : ℝ) ≤ 2 * ‖latZ (secPt 0 a b)‖ := by nlinarith
  have hr0 : 0 < ‖latZ (secPt 0 a b)‖ := by linarith
  have hlr : 0 ≤ Real.log ‖latZ (secPt 0 a b)‖ := Real.log_nonneg (by linarith)
  have hcube : 2 + (latNorm (secPt 0 a b) : ℝ) ≤ ‖latZ (secPt 0 a b)‖ ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg hr0.le (sub_nonneg.2 hr)) (show (0 : ℝ) ≤ ‖latZ (secPt 0 a b)‖ + 2 by linarith)]
  have hlog : Real.log (2 + latNorm (secPt 0 a b)) ≤ 3 * Real.log ‖latZ (secPt 0 a b)‖ := by
    calc Real.log (2 + latNorm (secPt 0 a b)) ≤ Real.log (‖latZ (secPt 0 a b)‖ ^ 3) :=
          Real.log_le_log (by linarith) hcube
      _ = 3 * Real.log ‖latZ (secPt 0 a b)‖ := by rw [Real.log_pow]; norm_num
  have hL3 : Real.log (2 + latNorm (secPt 0 a b)) ^ 3 ≤ 27 * Real.log ‖latZ (secPt 0 a b)‖ ^ 3 := by
    calc Real.log (2 + latNorm (secPt 0 a b)) ^ 3 ≤ (3 * Real.log ‖latZ (secPt 0 a b)‖) ^ 3 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 3
      _ = 27 * Real.log ‖latZ (secPt 0 a b)‖ ^ 3 := by ring
  have hden : ‖latZ (secPt 0 a b)‖ ^ 2 ≤ (1 + latNorm (secPt 0 a b)) ^ 2 :=
    pow_le_pow_left₀ hr0.le (by linarith) 2
  calc _ ≤ C * Real.log (2 + latNorm (secPt 0 a b)) ^ 3 / (1 + latNorm (secPt 0 a b)) ^ 2 := hb
    _ ≤ C * (27 * Real.log ‖latZ (secPt 0 a b)‖ ^ 3) / ‖latZ (secPt 0 a b)‖ ^ 2 :=
        div_le_div₀ (mul_nonneg hC0 (mul_nonneg (by norm_num) (pow_nonneg hlr 3)))
          (mul_le_mul_of_nonneg_left hL3 hC0) (by positivity) hden
    _ = 27 * C * Real.log ‖latZ (secPt 0 a b)‖ ^ 3 / ‖latZ (secPt 0 a b)‖ ^ 2 := by ring

/-- E1b's target for `d = 4, 5`: a limit row with (16) (`LogBound.exists_isLimitRow_le`) is a corner row. -/
theorem cornerRowExists {d : ℕ} (hd : d = 4 ∨ d = 5) : CornerRowExists d := by
  obtain ⟨-, -, -, -, Q, hQ, -, hK⟩ := LogBound.exists_isLimitRow_le hd
  exact ⟨Q, hQ.isCornerRow hd (exists_cornerDev_tail hd hQ fun P hP => (hK P hP).2)⟩

theorem cornerRowExists_four : CornerRowExists 4 := cornerRowExists (Or.inl rfl)

theorem cornerRowExists_five : CornerRowExists 5 := cornerRowExists (Or.inr rfl)

end FixedSep.CornerTail
