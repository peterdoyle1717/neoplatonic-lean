import FixedSep.LatDefect

/-!
# E1b part 4, packet 14: the mass

Step 6's (Σ), `Σ_z ρ(z) = 0`, as `notes/e1-trial/E1B4-PLAN.md` §2 sets it out.

The flux is `F(R) = Σ_{N(z) ≤ R} L₀ℓ(z)` (`latFlux`). The rotation `Deck.rotZ 1` by `π/3` keeps `D(0, R)` and `ℓ`
(`sum_latBall_rotZ_one`, `ell_rotZ_one`) and takes `e_j` to `e_{j+1}` (`Deck.rotZ_ustep`), so the six directions give
equal sums (`sum_ell_sub_ustep`). Along the rows of `D(0, R)` (`sum_latBall_rows`) the sum for `e_0` telescopes
(`sum_Icc_sub_add_one`) to the ends of the rows, whose squared norms are `Q_R(|b|)` and `Q_{R+1}(|b|)`,
`Q_R(t) = R² − Rt + t²` (`hexQ`). Hence `F(R) = (3w₀/2)[log(R(R + 1)) − P(R + 1) + P(R)]` with
`P(R) = Σ_{t<R} log Q_R(t)` (`hexP`, `latFlux_eq`).

By (D), `Σ_{D(0, R)} ρ = F(R) + π` tends to `Σ_z ρ(z)` (`tendsto_latFlux`), and so do the Cesàro means. Those of `F`
telescope (`sum_range_latFlux`) to `(3w₀/2)[2 log n! − log n − P(n)]`, with `P(n) = 2n log n + Σ_{t<n} φ(t/n)` and
`φ(s) = log(1 − s + s²)` (`latPhi`, `hexP_eq`). `φ` is `4/3`-Lipschitz on `[0, 1]` (`abs_latPhi_sub_le`), so
`(1/n) Σ_{t<n} φ(t/n) → ∫₀¹ φ` (`tendsto_sum_latPhi`), and `∫₀¹ φ = π/√3 − 2` (`integral_latPhi`); by Stirling,
`(log n!)/n − log n → −1` (`tendsto_log_factorial`). So the Cesàro means of `F` tend to
`−(3w₀/2)(2 + ∫₀¹ φ) = −π` (`tendsto_cesaro_latFlux`), and `Σ_z ρ(z) = 0` (`tsum_rho`).
-/

set_option autoImplicit false

namespace FixedSep.LatMass

noncomputable section

open FixedSep Seam LatChart LatLift AvgOp LatGreen LatDisc LatDefect Filter Topology
open scoped Real

/-! ## The rotation -/

theorem rotZ_one_apply (z : ℤ × ℤ) : Deck.rotZ 1 z = (-z.2, z.1 + z.2) := by
  obtain ⟨m, n⟩ := z
  ext <;> simp [Deck.rotZ, ustep]

theorem rotZ_five_apply (z : ℤ × ℤ) : Deck.rotZ 5 z = (z.1 + z.2, -z.1) := by
  obtain ⟨m, n⟩ := z
  ext <;> simp [Deck.rotZ, ustep]

theorem rotZ_five_rotZ_one (z : ℤ × ℤ) : Deck.rotZ 5 (Deck.rotZ 1 z) = z := by
  rw [rotZ_five_apply, rotZ_one_apply]
  ext <;> dsimp only <;> ring

theorem rotZ_one_rotZ_five (z : ℤ × ℤ) : Deck.rotZ 1 (Deck.rotZ 5 z) = z := by
  rw [rotZ_one_apply, rotZ_five_apply]
  ext <;> dsimp only <;> ring

theorem latNorm_rotZ_one (z : ℤ × ℤ) : latNorm (Deck.rotZ 1 z) = latNorm z := by
  simp only [latNorm, latPos_rotZ_one]

theorem norm_latZ_rotZ_one (z : ℤ × ℤ) : ‖latZ (Deck.rotZ 1 z)‖ = ‖latZ z‖ := by
  rw [Deck.latZ_rotZ, norm_mul, norm_ω_pow, one_mul]

theorem ell_rotZ_one (z : ℤ × ℤ) : ell (Deck.rotZ 1 z) = ell z := by
  simp only [ell, norm_latZ_rotZ_one]

theorem sum_latBall_rotZ_one (R : ℕ) (f : ℤ × ℤ → ℝ) :
    ∑ z ∈ latBall 0 R, f (Deck.rotZ 1 z) = ∑ z ∈ latBall 0 R, f z := by
  refine Finset.sum_nbij' (Deck.rotZ 1) (Deck.rotZ 5) (fun z hz => ?_) (fun z hz => ?_)
    (fun z _ => rotZ_five_rotZ_one z) (fun z _ => rotZ_one_rotZ_five z) (fun z _ => rfl)
  · rw [mem_latBall, sub_zero] at hz ⊢
    rwa [latNorm_rotZ_one]
  · rw [mem_latBall, sub_zero] at hz ⊢
    rwa [← latNorm_rotZ_one, rotZ_one_rotZ_five]

/-! ## The flux -/

/-- The flux `F(R) = Σ_{N(z) ≤ R} L₀ℓ(z)`. -/
def latFlux (R : ℕ) : ℝ := ∑ z ∈ latBall 0 R, latLap (fun _ _ => latW₀) ell z

theorem sum_ell_sub_ustep_succ (R : ℕ) (j : Fin 6) :
    ∑ z ∈ latBall 0 R, (ell z - ell (z + ustep (j + 1))) = ∑ z ∈ latBall 0 R, (ell z - ell (z + ustep j)) :=
  calc ∑ z ∈ latBall 0 R, (ell z - ell (z + ustep (j + 1)))
      = ∑ z ∈ latBall 0 R, (ell (Deck.rotZ 1 z) - ell (Deck.rotZ 1 z + ustep (j + 1))) :=
        (sum_latBall_rotZ_one R fun z => ell z - ell (z + ustep (j + 1))).symm
    _ = ∑ z ∈ latBall 0 R, (ell z - ell (z + ustep j)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Deck.rotZ_ustep, ← Deck.rotZ_add, ell_rotZ_one, ell_rotZ_one]

/-- The six directions give equal sums. -/
theorem sum_ell_sub_ustep (R : ℕ) (j : Fin 6) :
    ∑ z ∈ latBall 0 R, (ell z - ell (z + ustep j)) = ∑ z ∈ latBall 0 R, (ell z - ell (z + ustep 0)) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← Fin.coeSucc_eq_succ, sum_ell_sub_ustep_succ, ih]

theorem latFlux_eq_mul (R : ℕ) : latFlux R = 6 * latW₀ * ∑ z ∈ latBall 0 R, (ell z - ell (z + ustep 0)) := by
  have h : ∀ j : Fin 6, ∑ z ∈ latBall 0 R, latW₀ * (ell z - ell (z + ustep j)) =
      latW₀ * ∑ z ∈ latBall 0 R, (ell z - ell (z + ustep 0)) := fun j => by
    rw [← Finset.mul_sum, sum_ell_sub_ustep]
  simp only [latFlux, latLap]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-! ## The rows of `D(0, R)` -/

theorem mem_latBall_zero_iff (z : ℤ × ℤ) (R : ℕ) : z ∈ latBall 0 R ↔
    z.2 ∈ Finset.Icc (-(R : ℤ)) R ∧ z.1 ∈ Finset.Icc (max (-(R : ℤ)) (-R - z.2)) (min (R : ℤ) (R - z.2)) := by
  have h := latNorm_eq_max z
  simp only [abs_eq_max_neg] at h
  rw [mem_latBall, sub_zero, Finset.mem_Icc, Finset.mem_Icc]
  constructor <;> intro h' <;> omega

theorem sum_latBall_rows (R : ℕ) (f : ℤ × ℤ → ℝ) :
    ∑ z ∈ latBall 0 R, f z = ∑ b ∈ Finset.Icc (-(R : ℤ)) R,
      ∑ a ∈ Finset.Icc (max (-(R : ℤ)) (-R - b)) (min (R : ℤ) (R - b)), f (a, b) :=
  Finset.sum_finset_product_right' (latBall 0 R) (Finset.Icc (-(R : ℤ)) R)
    (fun b => Finset.Icc (max (-(R : ℤ)) (-R - b)) (min (R : ℤ) (R - b))) (fun z => mem_latBall_zero_iff z R)
    (f := fun a b => f (a, b))

/-- Telescoping along a row. -/
theorem sum_Icc_sub_add_one (g : ℤ → ℝ) {lo hi : ℤ} (h : lo ≤ hi + 1) :
    ∑ a ∈ Finset.Icc lo hi, (g a - g (a + 1)) = g lo - g (hi + 1) := by
  have h1 := Finset.sum_range_sub' (fun i : ℕ => g (lo + i)) (hi + 1 - lo).toNat
  have h2 : lo + (((hi + 1 - lo).toNat : ℕ) : ℤ) = hi + 1 := by omega
  rw [Int.Icc_eq_finset_map, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, h2, ← add_assoc] at h1
  exact h1

theorem ell_mk (a b : ℤ) : ell (a, b) = Real.log ((a : ℝ) ^ 2 + a * b + b ^ 2) / 8 := by
  have h : ‖latZ (a, b)‖ ^ 2 = (a : ℝ) ^ 2 + a * b + b ^ 2 := norm_latZ_sq_eq (a, b)
  rw [← h, Real.log_pow]
  simp only [ell]
  push_cast
  ring

/-- `Q_R(t) = R² − Rt + t²`, the squared norm of the ends of the rows `±t` of `D(0, R)`. -/
def hexQ (R t : ℕ) : ℝ := (R : ℝ) ^ 2 - R * t + t ^ 2

/-- `P(R) = Σ_{t<R} log Q_R(t)`. -/
def hexP (R : ℕ) : ℝ := ∑ t ∈ Finset.range R, Real.log (hexQ R t)

theorem ell_row_lo (R : ℕ) (b : ℤ) : ell (max (-(R : ℤ)) (-R - b), b) = Real.log (hexQ R b.natAbs) / 8 := by
  rw [ell_mk]
  congr 2
  simp only [hexQ]
  rcases le_total 0 b with hb | hb
  · have h1 : max (-(R : ℤ)) (-R - b) = -R := by omega
    have h2 : ((b.natAbs : ℕ) : ℝ) = b := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb]
    rw [h1, h2]
    push_cast
    ring
  · have h1 : max (-(R : ℤ)) (-R - b) = -R - b := by omega
    have h2 : ((b.natAbs : ℕ) : ℝ) = -b := by
      have h3 : ((b.natAbs : ℕ) : ℤ) = -b := by omega
      rw [← Int.cast_natCast, h3, Int.cast_neg]
    rw [h1, h2]
    push_cast
    ring

theorem ell_row_hi (R : ℕ) (b : ℤ) :
    ell (min (R : ℤ) (R - b) + 1, b) = Real.log (hexQ (R + 1) b.natAbs) / 8 := by
  rw [ell_mk]
  congr 2
  simp only [hexQ]
  rcases le_total 0 b with hb | hb
  · have h1 : min (R : ℤ) (R - b) = R - b := by omega
    have h2 : ((b.natAbs : ℕ) : ℝ) = b := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb]
    rw [h1, h2]
    push_cast
    ring
  · have h1 : min (R : ℤ) (R - b) = R := by omega
    have h2 : ((b.natAbs : ℕ) : ℝ) = -b := by
      have h3 : ((b.natAbs : ℕ) : ℤ) = -b := by omega
      rw [← Int.cast_natCast, h3, Int.cast_neg]
    rw [h1, h2]
    push_cast
    ring

/-- A sum over `−R ≤ b ≤ R` of a function of `|b|`. -/
theorem sum_Icc_natAbs (h : ℕ → ℝ) (R : ℕ) :
    ∑ b ∈ Finset.Icc (-(R : ℤ)) R, h b.natAbs = h 0 + 2 * ∑ t ∈ Finset.range R, h (t + 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have e : Finset.Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ) =
        insert (-((R + 1 : ℕ) : ℤ)) (insert ((R + 1 : ℕ) : ℤ) (Finset.Icc (-(R : ℤ)) R)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    rw [e, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; push_cast; omega), ih, Finset.sum_range_succ]
    have h1 : (-((R + 1 : ℕ) : ℤ)).natAbs = R + 1 := by omega
    have h2 : (((R + 1 : ℕ) : ℤ)).natAbs = R + 1 := by omega
    rw [h1, h2]
    ring

theorem hexQ_zero_right (R : ℕ) : hexQ R 0 = (R : ℝ) ^ 2 := by
  simp [hexQ]

theorem hexQ_self (R : ℕ) : hexQ R R = (R : ℝ) ^ 2 := by
  simp only [hexQ]
  ring

theorem sum_range_log_hexQ_succ (R : ℕ) : ∑ t ∈ Finset.range R, Real.log (hexQ R (t + 1)) = hexP R := by
  have h1 := Finset.sum_range_succ (fun t => Real.log (hexQ R t)) R
  have h2 := Finset.sum_range_succ' (fun t => Real.log (hexQ R t)) R
  simp only [hexQ_zero_right, hexQ_self] at h1 h2
  simp only [hexP]
  linarith

theorem sum_range_log_hexQ_succ' (R : ℕ) :
    ∑ t ∈ Finset.range R, Real.log (hexQ (R + 1) (t + 1)) = hexP (R + 1) - 2 * Real.log (R + 1) := by
  have h2 := Finset.sum_range_succ' (fun t => Real.log (hexQ (R + 1) t)) R
  simp only [hexQ_zero_right, Real.log_pow] at h2
  simp only [hexP]
  push_cast at h2 ⊢
  linarith

/-- The sum for `e_0`, row by row. -/
theorem sum_latBall_ell_sub (R : ℕ) :
    ∑ z ∈ latBall 0 R, (ell z - ell (z + ustep 0)) =
      (Real.log R + Real.log (R + 1) - hexP (R + 1) + hexP R) / 4 := by
  have hrow : ∀ b ∈ Finset.Icc (-(R : ℤ)) R,
      ∑ a ∈ Finset.Icc (max (-(R : ℤ)) (-R - b)) (min (R : ℤ) (R - b)), (ell (a, b) - ell ((a, b) + ustep 0)) =
        (Real.log (hexQ R b.natAbs) - Real.log (hexQ (R + 1) b.natAbs)) / 8 := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    have e : ∀ a : ℤ, (a, b) + ustep 0 = (a + 1, b) := fun a => by simp [ustep]
    simp only [e]
    rw [sum_Icc_sub_add_one (fun a => ell (a, b)) (lo := max (-(R : ℤ)) (-R - b)) (hi := min (R : ℤ) (R - b))
      (by omega)]
    rw [ell_row_lo, ell_row_hi]
    ring
  rw [sum_latBall_rows, Finset.sum_congr rfl hrow, ← Finset.sum_div, Finset.sum_sub_distrib,
    sum_Icc_natAbs (fun t => Real.log (hexQ R t)), sum_Icc_natAbs (fun t => Real.log (hexQ (R + 1) t))]
  simp only [sum_range_log_hexQ_succ, sum_range_log_hexQ_succ', hexQ_zero_right, Real.log_pow]
  push_cast
  ring

theorem log_mul_add_one (R : ℕ) : Real.log (R * (R + 1)) = Real.log R + Real.log (R + 1) := by
  rcases Nat.eq_zero_or_pos R with h | h
  · subst h
    simp
  · exact Real.log_mul (by exact_mod_cast h.ne') (by positivity)

/-- The flux, the plan's `F(R) = (3w₀/2)[log(R(R + 1)) − P(R + 1) + P(R)]`. -/
theorem latFlux_eq (R : ℕ) :
    latFlux R = 3 * latW₀ / 2 * (Real.log (R * (R + 1)) - hexP (R + 1) + hexP R) := by
  rw [latFlux_eq_mul, sum_latBall_ell_sub, log_mul_add_one]
  ring

/-! ## The Cesàro means -/

theorem sum_latBall_rho (R : ℕ) : ∑ z ∈ latBall 0 R, rho z = latFlux R + π := by
  have h0 : (0 : ℤ × ℤ) ∈ latBall 0 R := by
    rw [mem_latBall, sub_self, latNorm_zero]
    exact Nat.zero_le _
  simp only [rho, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos h0, latFlux]

theorem tendsto_latFlux : Tendsto latFlux atTop (𝓝 (∑' z, rho z - π)) := by
  have h : Tendsto (fun R : ℕ => latW₀ / (R : ℝ) ^ 4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop 1] with R hR
  have h1 := abs_tsum_rho_sub_le hR
  rw [sum_latBall_rho] at h1
  rw [Real.norm_eq_abs, abs_sub_comm]
  convert h1 using 2
  ring

theorem hexP_zero : hexP 0 = 0 := by
  simp [hexP]

/-- The Cesàro sums of the flux telescope. -/
theorem sum_range_latFlux (n : ℕ) : ∑ R ∈ Finset.range n, latFlux R =
    3 * latW₀ / 2 * (∑ R ∈ Finset.range n, (Real.log R + Real.log (R + 1)) - hexP n) := by
  have h := Finset.sum_range_sub' hexP n
  rw [hexP_zero] at h
  have e : ∀ R ∈ Finset.range n, latFlux R =
      3 * latW₀ / 2 * ((Real.log R + Real.log (R + 1)) + (hexP R - hexP (R + 1))) := fun R _ => by
    rw [latFlux_eq, log_mul_add_one]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_add_distrib, h]
  ring

/-! ## The Riemann sums of `φ` -/

/-- `φ(s) = log(1 − s + s²)`. -/
def latPhi (s : ℝ) : ℝ := Real.log (1 - s + s ^ 2)

theorem latPhi_arg_pos (s : ℝ) : 0 < 1 - s + s ^ 2 := by
  nlinarith [sq_nonneg (s - 1 / 2)]

theorem hexP_eq {n : ℕ} (hn : 1 ≤ n) :
    hexP n = 2 * n * Real.log n + ∑ t ∈ Finset.range n, latPhi (t / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  have e : ∀ t ∈ Finset.range n, Real.log (hexQ n t) = 2 * Real.log n + latPhi (t / n) := fun t _ => by
    have h1 : hexQ n t = (n : ℝ) ^ 2 * (1 - t / n + (t / n) ^ 2) := by
      simp only [hexQ]
      field_simp
    rw [h1, Real.log_mul (pow_pos hn' 2).ne' (latPhi_arg_pos _).ne', Real.log_pow]
    simp only [latPhi]
    push_cast
    ring
  rw [hexP, Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem continuous_latPhi : Continuous latPhi := by
  unfold latPhi
  exact Continuous.log (by fun_prop) fun s => (latPhi_arg_pos s).ne'

theorem latPhi_sub_le {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    latPhi x - latPhi y ≤ 4 / 3 * |x - y| := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  have hqx := latPhi_arg_pos x
  have hqy := latPhi_arg_pos y
  have hqy' : 3 / 4 ≤ 1 - y + y ^ 2 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have hb : |x + y - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd : (1 - x + x ^ 2) - (1 - y + y ^ 2) ≤ |x - y| :=
    calc (1 - x + x ^ 2) - (1 - y + y ^ 2) = (x - y) * (x + y - 1) := by ring
      _ ≤ |(x - y) * (x + y - 1)| := le_abs_self _
      _ = |x - y| * |x + y - 1| := abs_mul _ _
      _ ≤ |x - y| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = |x - y| := mul_one _
  unfold latPhi
  rw [← Real.log_div hqx.ne' hqy.ne']
  have h1 := Real.log_le_sub_one_of_pos (div_pos hqx hqy)
  have h2 : (1 - x + x ^ 2) / (1 - y + y ^ 2) - 1 ≤ 4 / 3 * |x - y| := by
    rw [div_sub_one hqy.ne', div_le_iff₀ hqy]
    nlinarith [abs_nonneg (x - y)]
  linarith

/-- `φ` is `4/3`-Lipschitz on `[0, 1]`. -/
theorem abs_latPhi_sub_le {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |latPhi x - latPhi y| ≤ 4 / 3 * |x - y| := by
  rw [abs_sub_le_iff]
  exact ⟨latPhi_sub_le hx hy, by rw [abs_sub_comm]; exact latPhi_sub_le hy hx⟩

theorem abs_integral_sub_sum_le {n : ℕ} (hn : 1 ≤ n) :
    |(∫ s in (0 : ℝ)..1, latPhi s) - (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, latPhi (t / n)| ≤ 4 / 3 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  have hc := continuous_latPhi
  have hsplit : ∫ s in (0 : ℝ)..1, latPhi s =
      ∑ t ∈ Finset.range n, ∫ s in ((t : ℕ) : ℝ) / n..((t + 1 : ℕ) : ℝ) / n, latPhi s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) / n)
      fun k _ => hc.intervalIntegrable _ _]
    simp [hn0]
  have hterm : ∀ t ∈ Finset.range n, |(∫ s in ((t : ℕ) : ℝ) / n..((t + 1 : ℕ) : ℝ) / n, latPhi s) -
      (n : ℝ)⁻¹ * latPhi (t / n)| ≤ 4 / 3 / n * (n : ℝ)⁻¹ := by
    intro t ht
    have htn : (t : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp ht
    have hlen : ((t + 1 : ℕ) : ℝ) / n - (t : ℝ) / n = (n : ℝ)⁻¹ := by
      push_cast
      field_simp
      ring
    have hconst : (n : ℝ)⁻¹ * latPhi (t / n) =
        ∫ _ in ((t : ℕ) : ℝ) / n..((t + 1 : ℕ) : ℝ) / n, latPhi ((t : ℝ) / n) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
    rw [hconst, ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      ← Real.norm_eq_abs]
    have hinv := inv_pos.mpr hn'
    have hle : (t : ℝ) / n ≤ ((t + 1 : ℕ) : ℝ) / n := by linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 / 3 / n) fun x hx => ?_).trans_eq ?_
    · rw [Set.uIoc_of_le hle, Set.mem_Ioc] at hx
      obtain ⟨hxa, hxb⟩ := hx
      have h1 : ((t + 1 : ℕ) : ℝ) / n ≤ 1 := by
        rw [div_le_one hn']
        push_cast
        exact htn
      have h0 : (0 : ℝ) ≤ t / n := by positivity
      rw [Real.norm_eq_abs]
      calc |latPhi x - latPhi (t / n)| ≤ 4 / 3 * |x - t / n| :=
            abs_latPhi_sub_le ⟨by linarith, by linarith⟩ ⟨h0, by linarith⟩
        _ ≤ 4 / 3 * (n : ℝ)⁻¹ := by
            gcongr
            rw [abs_of_pos (by linarith)]
            linarith
        _ = 4 / 3 / n := by ring
    · rw [hlen, abs_of_pos hinv]
  rw [hsplit, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- The Riemann sums of `φ` tend to `∫₀¹ φ`. -/
theorem tendsto_sum_latPhi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, latPhi (t / n)) atTop
    (𝓝 (∫ s in (0 : ℝ)..1, latPhi s)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun n : ℕ => 4 / 3 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact abs_integral_sub_sum_le hn

/-! ## `∫₀¹ φ` -/

theorem hasDerivAt_latPhi (s : ℝ) : HasDerivAt latPhi ((2 * s - 1) / (1 - s + s ^ 2)) s := by
  have hq : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2) (2 * s - 1) s :=
    (((hasDerivAt_id' (x := s)).const_sub 1).add ((hasDerivAt_id' (x := s)).pow 2)).congr_deriv
      (by norm_num; ring)
  exact hq.log (latPhi_arg_pos s).ne'

/-- `(s − ½)φ(s) − 2s + √3 arctan((2s − 1)/√3)` is a primitive of `φ`. -/
theorem hasDerivAt_latPhi_prim (s : ℝ) :
    HasDerivAt (fun s => (s - 1 / 2) * latPhi s - 2 * s + √3 * Real.arctan ((2 * s - 1) / √3)) (latPhi s) s := by
  have h3 : √3 ≠ 0 := by positivity
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq := (latPhi_arg_pos s).ne'
  have h1 : HasDerivAt (fun s : ℝ => s - 1 / 2) 1 s := (hasDerivAt_id' (x := s)).sub_const (1 / 2)
  have h4 : HasDerivAt (fun s : ℝ => (2 * s - 1) / √3) (2 / √3) s :=
    ((((hasDerivAt_id' (x := s)).const_mul 2).sub_const 1).div_const √3).congr_deriv (by ring)
  have h6 := ((h1.mul (hasDerivAt_latPhi s)).sub ((hasDerivAt_id' (x := s)).const_mul 2)).add
    (h4.arctan.const_mul √3)
  have e1 : 1 + ((2 * s - 1) / √3) ^ 2 = 4 * (1 - s + s ^ 2) / 3 := by
    rw [div_pow, hs3]
    ring
  convert h6 using 1
  rw [e1]
  field_simp
  ring

theorem latPhi_zero : latPhi 0 = 0 := by
  simp [latPhi]

theorem latPhi_one : latPhi 1 = 0 := by
  simp [latPhi]

/-- `∫₀¹ φ = π/√3 − 2`. -/
theorem integral_latPhi : ∫ s in (0 : ℝ)..1, latPhi s = π / √3 - 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_latPhi_prim s)
    (continuous_latPhi.intervalIntegrable _ _)]
  have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3 : √3 ≠ 0 := by positivity
  have h1 : (2 * (1 : ℝ) - 1) / √3 = (√3)⁻¹ := by ring
  have h0 : (2 * (0 : ℝ) - 1) / √3 = -(√3)⁻¹ := by ring
  have e : π / √3 = √3 * π / 3 := by
    rw [eq_div_iff (by norm_num : (3 : ℝ) ≠ 0), div_mul_eq_mul_div, div_eq_iff h3]
    linear_combination (-π) * hs3
  rw [latPhi_one, latPhi_zero, h1, h0, Real.arctan_neg, Real.arctan_inv_sqrt_three, e]
  ring

/-! ## `log n!` -/

theorem log_factorial_eq (n : ℕ) : Real.log (n.factorial : ℝ) = ∑ k ∈ Finset.range n, Real.log (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih, Finset.sum_range_succ]
    push_cast
    ring

theorem tendsto_log_div_nat : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  refine h.congr fun n => ?_
  simp

/-- By Stirling, `(log n!)/n − log n → −1`. -/
theorem tendsto_log_factorial :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (n.factorial : ℝ) - Real.log n) atTop (𝓝 (-1)) := by
  have hS : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n)) atTop (𝓝 (Real.log √π)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have h := (((hS.add_const (1 / 2 * Real.log 2)).div_atTop tendsto_natCast_atTop_atTop).add
    (tendsto_log_div_nat.const_mul (1 / 2))).sub_const 1
  rw [show (0 : ℝ) + 1 / 2 * 0 - 1 = -1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  have hf := Stirling.log_stirlingSeq_formula n
  rw [Real.log_div hn0 (Real.exp_pos 1).ne', Real.log_exp, Real.log_mul two_ne_zero hn0] at hf
  have hfac : Real.log (n.factorial : ℝ) = Real.log (Stirling.stirlingSeq n) + 1 / 2 * Real.log 2 +
      1 / 2 * Real.log n + n * Real.log n - n := by
    linarith
  rw [hfac]
  field_simp
  ring

theorem sum_range_log_add (n : ℕ) :
    ∑ R ∈ Finset.range n, (Real.log R + Real.log (R + 1)) = 2 * Real.log (n.factorial : ℝ) - Real.log n := by
  have h1 := Finset.sum_range_succ' (fun R : ℕ => Real.log R) n
  have h2 := Finset.sum_range_succ (fun R : ℕ => Real.log R) n
  rw [Finset.sum_add_distrib, log_factorial_eq]
  push_cast at h1 h2 ⊢
  simp only [Real.log_zero, add_zero] at h1
  linarith

/-! ## (Σ) -/

/-- The Cesàro means of the flux tend to `−π`. -/
theorem tendsto_cesaro_latFlux :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ R ∈ Finset.range n, latFlux R) atTop (𝓝 (-π)) := by
  have hR := tendsto_sum_latPhi
  rw [integral_latPhi] at hR
  have h := (((tendsto_log_factorial.const_mul 2).sub tendsto_log_div_nat).sub hR).const_mul (3 * latW₀ / 2)
  have e : 3 * latW₀ / 2 * (2 * (-1) - 0 - (π / √3 - 2)) = -π := by
    have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h3 : √3 ≠ 0 := by positivity
    unfold latW₀
    rw [show 3 * (2 / √3) / 2 * (2 * (-1) - 0 - (π / √3 - 2)) = -(3 * π) / (√3 * √3) by
      field_simp; ring, hs3]
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  rw [sum_range_latFlux, hexP_eq hn, sum_range_log_add]
  field_simp
  ring

/-- (Σ): `Σ_z ρ(z) = 0`. -/
theorem tsum_rho : ∑' z, rho z = 0 := by
  have h := tendsto_nhds_unique tendsto_latFlux.cesaro tendsto_cesaro_latFlux
  linarith

end

end FixedSep.LatMass
