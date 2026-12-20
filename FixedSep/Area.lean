import Mathlib

/-!
# Grönwall's area theorem (blueprint node C1)

G1 spec `notes/g1-specs/2026-10-18-fixedsep-area.md` (APPROVE WITH FIXES; the fixes in its §7).

If `F` is complex differentiable on the open unit disc and `G(w) = w + F(1/w)` is injective on `|w| > 1`, then
`Σ n |aₙ|² ≤ 1`, where `aₙ = F⁽ⁿ⁾(0)/n!` is the coefficient of `w^{−n}` in `G` (`area_theorem`). The omitted set is
never measured: the image of an annulus `r < |w| < R` lies in the star region of the curve `G(Re^{it})`; both are
images of boxes, so the change of variables formula computes the first area (by injectivity) and bounds the second.

* §1: Parseval's identity for absolutely convergent trigonometric series (`integral_norm_sq_tsum`,
  `integral_im_conj_mul_tsum`).
* §2–§7: Jacobians on boxes `s ×ℂ t`, the Taylor coefficients `coeff F n`, and the Fourier series on circles of
  `t ↦ G(ρe^{it})` and of its derivative (`hasSum_cG`, `hasSum_aG`), with their coefficient sums.
* §8: the image of the annulus has area at least `annSum` (`annulus_area_ge`, which uses the injectivity).
* §9–§10: for `R ≥ max(2, 4M)` the curve is star-shaped about `0` (`starDens_pos`, and the angle lift `bθ` turns once,
  `strictMono_bθ`), and the image of the annulus lies in the star region (`extMap_mem_star`, by the open mapping
  theorem and a connectedness argument).
* §11: the star region has area at most `π(R² − Σ (n+1)|a_{n+1}|² R^{−2(n+1)})` (`star_area_le`).
* §12: comparing the two, `Σ_{n<N} (n+1)|a_{n+1}|² r^{−2(n+1)} ≤ r²` for every `r > 1` (`area_sum_le_sq`), then
  `r → 1` (`area_sum_le_one`); `area_theorem` applies it to `F − F(0)`, so it needs no `F(0) = 0`.
-/

section Area

set_option autoImplicit false

open Complex Metric Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate ENNReal

namespace FixedSep.Area

/-! ## 1. Parseval's identity for absolutely convergent trigonometric series -/

/-- The exponential `t ↦ e^{ikt}`. -/
noncomputable def ex (k : ℤ) (t : ℝ) : ℂ := exp (k * t * I)

theorem continuous_ex (k : ℤ) : Continuous (ex k) := by
  unfold ex; fun_prop

theorem norm_ex (k : ℤ) (t : ℝ) : ‖ex k t‖ = 1 := by
  unfold ex
  rw [norm_exp]
  simp

theorem ex_mul (j k : ℤ) (t : ℝ) : ex j t * ex k t = ex (j + k) t := by
  unfold ex; rw [← exp_add]; push_cast; ring_nf

theorem conj_ex (k : ℤ) (t : ℝ) : conj (ex k t) = ex (-k) t := by
  unfold ex; rw [← exp_conj]; congr 1; simp [conj_ofReal]

theorem integral_ex (k : ℤ) :
    ∫ t in (0:ℝ)..2 * π, ex k t = if k = 0 then ((2 * π : ℝ) : ℂ) else 0 := by
  unfold ex
  split_ifs with hk
  · subst hk; simp only [Int.cast_zero, zero_mul, exp_zero, intervalIntegral.integral_const,
      sub_zero]
    exact Complex.real_smul.trans (mul_one _)
  · have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    have e : ∀ t : ℝ, exp ((k : ℂ) * t * I) = exp ((k * I) * t) := fun t => by ring_nf
    simp only [e]
    rw [integral_exp_mul_complex hc]
    have h1 : exp ((k : ℂ) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I k
      rw [← this]; congr 1; push_cast; ring
    rw [h1]; simp

variable {ι : Type*} [Countable ι] {φ : ι → ℤ}

omit [Countable ι] in
theorem summable_mul_ex {c : ι → ℂ} (hc : Summable fun j => ‖c j‖) (t : ℝ) :
    Summable fun j => c j * ex (φ j) t :=
  Summable.of_norm (hc.congr fun j => by rw [norm_mul, norm_ex, mul_one])

omit [Countable ι] in
theorem norm_tsum_mul_ex_le {c : ι → ℂ} (hc : Summable fun j => ‖c j‖) (t : ℝ) :
    ‖∑' j, c j * ex (φ j) t‖ ≤ ∑' j, ‖c j‖ := by
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · exact hc.congr fun j => by rw [norm_mul, norm_ex, mul_one]
  · exact tsum_congr fun j => by rw [norm_mul, norm_ex, mul_one]

omit [Countable ι] in
theorem continuous_tsum_mul_ex {c : ι → ℂ} (hc : Summable fun j => ‖c j‖) :
    Continuous fun t => ∑' j, c j * ex (φ j) t :=
  continuous_tsum (fun j => continuous_const.mul (continuous_ex (φ j))) hc
    (fun j t => by rw [norm_mul, norm_ex, mul_one])

/-- The coefficient of `e^{iφ(i)t}` in an absolutely convergent trigonometric series with
distinct frequencies, by termwise integration. -/
theorem integral_ex_mul_tsum (hφ : Function.Injective φ) {c : ι → ℂ}
    (hc : Summable fun j => ‖c j‖) (i : ι) :
    ∫ t in (0:ℝ)..2 * π, ex (-φ i) t * ∑' j, c j * ex (φ j) t = ((2 * π : ℝ) : ℂ) * c i := by
  classical
  have hs : ∀ t, HasSum (fun j => c j * ex (φ j - φ i) t)
      (ex (-φ i) t * ∑' j, c j * ex (φ j) t) := by
    intro t
    convert (summable_mul_ex hc t).hasSum.mul_left (ex (-φ i) t) using 1
    funext j
    rw [mul_left_comm, ex_mul, neg_add_eq_sub]
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 2 * π) (F := fun j t => c j * ex (φ j - φ i) t)
    (f := fun t => ex (-φ i) t * ∑' j, c j * ex (φ j) t)
    (fun j _ => ‖c j‖) (fun j => (continuous_const.mul (continuous_ex _)).aestronglyMeasurable)
    (fun j => ae_of_all _ fun t _ => by rw [norm_mul, norm_ex, mul_one])
    (ae_of_all _ fun _ _ => hc) intervalIntegrable_const (ae_of_all _ fun t _ => hs t)
  refine hint.unique ?_
  have e : (fun j => ∫ t in (0:ℝ)..2 * π, c j * ex (φ j - φ i) t) =
      fun j => if j = i then ((2 * π : ℝ) : ℂ) * c i else 0 := by
    funext j
    rw [show (∫ t in (0:ℝ)..2 * π, c j * ex (φ j - φ i) t) =
        c j * ∫ t in (0:ℝ)..2 * π, ex (φ j - φ i) t
      from intervalIntegral.integral_const_mul _ _, integral_ex]
    by_cases h : j = i
    · subst h; simp [mul_comm]
    · have h' : φ j - φ i ≠ 0 := sub_ne_zero.2 (hφ.ne h)
      simp [h, h']
  rw [e]
  exact hasSum_ite_eq i _

/-- Parseval's identity for absolutely convergent trigonometric series with distinct
frequencies. -/
theorem integral_conj_tsum_mul_tsum (hφ : Function.Injective φ) {a c : ι → ℂ}
    (ha : Summable fun k => ‖a k‖) (hc : Summable fun k => ‖c k‖) :
    ∫ t in (0:ℝ)..2 * π, conj (∑' k, a k * ex (φ k) t) * ∑' k, c k * ex (φ k) t =
      ((2 * π : ℝ) : ℂ) * ∑' k, conj (a k) * c k := by
  set C : ℝ → ℂ := fun t => ∑' k, c k * ex (φ k) t with hC
  have hs : ∀ t, HasSum (fun k => conj (a k) * (ex (-φ k) t * C t))
      (conj (∑' k, a k * ex (φ k) t) * C t) := by
    intro t
    have h1 := (Complex.hasSum_conj' (f := fun k => a k * ex (φ k) t)).2
      (summable_mul_ex ha t).hasSum
    convert h1.mul_right (C t) using 1
    funext k
    rw [map_mul, conj_ex, mul_assoc]
  have hbd : ∀ k t, ‖conj (a k) * (ex (-φ k) t * C t)‖ ≤ ‖a k‖ * ∑' j, ‖c j‖ := fun k t => by
    rw [norm_mul, norm_mul, norm_ex, one_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (norm_tsum_mul_ex_le hc t) (norm_nonneg _)
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 2 * π) (F := fun k t => conj (a k) * (ex (-φ k) t * C t))
    (f := fun t => conj (∑' k, a k * ex (φ k) t) * C t)
    (fun k _ => ‖a k‖ * ∑' j, ‖c j‖)
    (fun k => (continuous_const.mul ((continuous_ex _).mul
      (continuous_tsum_mul_ex hc))).aestronglyMeasurable)
    (fun k => ae_of_all _ fun t _ => hbd k t)
    (ae_of_all _ fun _ _ => ha.mul_right _) intervalIntegrable_const
    (ae_of_all _ fun t _ => hs t)
  refine hint.unique ?_
  have e : (fun k => ∫ t in (0:ℝ)..2 * π, conj (a k) * (ex (-φ k) t * C t)) =
      fun k => ((2 * π : ℝ) : ℂ) * (conj (a k) * c k) := by
    funext k
    rw [show (∫ t in (0:ℝ)..2 * π, conj (a k) * (ex (-φ k) t * C t)) =
        conj (a k) * ∫ t in (0:ℝ)..2 * π, ex (-φ k) t * C t
      from intervalIntegral.integral_const_mul _ _, hC, integral_ex_mul_tsum hφ hc k]
    ring
  rw [e]
  have hsum : Summable fun k => conj (a k) * c k := by
    refine Summable.of_norm_bounded (g := fun k => ‖a k‖ * ∑' j, ‖c j‖)
      (ha.mul_right _) fun k => ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hc.le_tsum k fun j _ => norm_nonneg _) (norm_nonneg _)
  exact hsum.hasSum.mul_left _

omit [Countable ι] in
theorem summable_conj_mul {a c : ι → ℂ} (ha : Summable fun k => ‖a k‖)
    (hc : Summable fun k => ‖c k‖) : Summable fun k => conj (a k) * c k := by
  refine Summable.of_norm_bounded (g := fun k => ‖a k‖ * ∑' j, ‖c j‖)
    (ha.mul_right _) fun k => ?_
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (hc.le_tsum k fun j _ => norm_nonneg _) (norm_nonneg _)

/-- Parseval's identity, the real form for one series. -/
theorem integral_norm_sq_tsum (hφ : Function.Injective φ) {a : ι → ℂ}
    (ha : Summable fun k => ‖a k‖) :
    ∫ t in (0:ℝ)..2 * π, ‖∑' k, a k * ex (φ k) t‖ ^ 2 = 2 * π * ∑' k, ‖a k‖ ^ 2 := by
  have h := integral_conj_tsum_mul_tsum hφ ha ha
  simp only [Complex.conj_mul'] at h
  have h2 : (∑' k, ((‖a k‖ : ℂ) ^ 2)) = ((∑' k, ‖a k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; push_cast; rfl
  rw [h2] at h
  have h3 : (∫ t in (0:ℝ)..2 * π, ((‖∑' k, a k * ex (φ k) t‖ : ℂ) ^ 2)) =
      ((∫ t in (0:ℝ)..2 * π, ‖∑' k, a k * ex (φ k) t‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]; push_cast; rfl
  rw [h3] at h
  exact_mod_cast h

/-- Parseval's identity, the imaginary part of a cross term. -/
theorem integral_im_conj_mul_tsum (hφ : Function.Injective φ) {a c : ι → ℂ}
    (ha : Summable fun k => ‖a k‖) (hc : Summable fun k => ‖c k‖) :
    ∫ t in (0:ℝ)..2 * π, (conj (∑' k, a k * ex (φ k) t) * ∑' k, c k * ex (φ k) t).im =
      2 * π * (∑' k, conj (a k) * c k).im := by
  have hcont : Continuous fun t => conj (∑' k, a k * ex (φ k) t) * ∑' k, c k * ex (φ k) t :=
    (Complex.continuous_conj.comp (continuous_tsum_mul_ex ha)).mul (continuous_tsum_mul_ex hc)
  have h := imCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 (2 * π))
  simp only [imCLM_apply] at h
  rw [h, integral_conj_tsum_mul_tsum hφ ha hc]
  simp

/-! ## 2. The Jacobian of a map of the plane given by two partial derivatives -/

/-- The real-linear map `v ↦ v.re • a + v.im • b` of the plane. -/
noncomputable def reImCLM (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight a + imCLM.smulRight b

@[simp] theorem reImCLM_apply (a b v : ℂ) : reImCLM a b v = v.re • a + v.im • b := rfl

/-- Its determinant is `Im (conj a * b)`. -/
theorem det_reImCLM (a b : ℂ) : (reImCLM a b).det = (conj a * b).im := by
  have h1 : (reImCLM a b : ℂ →ₗ[ℝ] ℂ) 1 = a := by
    change reImCLM a b 1 = a; simp
  have hI : (reImCLM a b : ℂ →ₗ[ℝ] ℂ) I = b := by
    change reImCLM a b I = b; simp
  refine (LinearMap.det_toMatrix Complex.basisOneI (reImCLM a b : ℂ →ₗ[ℝ] ℂ)).symm.trans ?_
  rw [Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, coe_basisOneI_repr, coe_basisOneI, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  erw [h1, hI]
  simp
  ring

/-! ## 3. Integrals over boxes in the plane -/

/-- Integrals over a box `s ×ℂ t` are iterated integrals. -/
theorem lintegral_reProdIm {s t : Set ℝ} {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in s ×ℂ t, f z = ∫⁻ x in s, ∫⁻ y in t, f (x + y * I) := by
  have e : s ×ℂ t = measurableEquivRealProd ⁻¹' (s ×ˢ t) := rfl
  have h := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    measurableEquivRealProd.measurableEmbedding (fun p => f (measurableEquivRealProd.symm p))
    (s ×ˢ t)
  simp only [MeasurableEquiv.symm_apply_apply] at h
  rw [e, h, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun b => f (measurableEquivRealProd.symm b))
      (hf.comp measurableEquivRealProd.symm.measurable).aemeasurable]
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  congr 1
  apply Complex.ext <;> simp [Complex.measurableEquivRealProd]

/-! ## 4. Taylor coefficients -/

/-- The `n`-th Taylor coefficient of `F` at `0`. -/
noncomputable def coeff (F : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n F 0 / n.factorial

variable {F : ℂ → ℂ}

theorem hasSum_coeff (hF : DifferentiableOn ℂ F (ball 0 1)) {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun n => coeff F n * u ^ n) (F u) := by
  have h := Complex.hasSum_taylorSeries_on_ball hF (z := u) (by simpa using hu)
  convert h using 2 with n
  simp only [coeff, sub_zero, smul_eq_mul]
  ring

/-- Absolute summability of the Taylor series inside the disc, with polynomial weights. -/
theorem summable_coeff_weighted (hF : DifferentiableOn ℂ F (ball 0 1)) (k : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) : Summable fun n : ℕ => (n : ℝ) ^ k * ‖coeff F n‖ * r ^ n := by
  obtain ⟨r', hrr', hr'1⟩ := exists_between hr
  have hr'0 : 0 < r' := hr0.trans_lt hrr'
  have hlim := (hasSum_coeff hF (u := (r' : ℂ))
    (by rw [Complex.norm_real, Real.norm_of_nonneg hr'0.le]; exact hr'1)).summable.tendsto_atTop_zero
  have hev : ∀ᶠ n in atTop, ‖coeff F n * (r' : ℂ) ^ n‖ ≤ 1 :=
    (hlim.norm.eventually (ge_mem_nhds (by norm_num : ‖(0:ℂ)‖ < 1))).mono fun n hn => by
      simpa using hn
  have hq : ‖r / r'‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hr0 hr'0.le), div_lt_one hr'0]; exact hrr'
  refine Summable.of_norm_bounded_eventually_nat
    (summable_pow_mul_geometric_of_norm_lt_one k hq) ?_
  filter_upwards [hev] with n hn
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr'0.le] at hn
  rw [Real.norm_of_nonneg (by positivity), div_pow]
  have hpos : 0 < r' ^ n := pow_pos hr'0 n
  have : ‖coeff F n‖ * r ^ n = (‖coeff F n‖ * r' ^ n) * (r ^ n / r' ^ n) := by
    field_simp
  rw [mul_assoc, this]
  gcongr
  calc ‖coeff F n‖ * r' ^ n * (r ^ n / r' ^ n) ≤ 1 * (r ^ n / r' ^ n) := by
        gcongr
    _ = r ^ n / r' ^ n := one_mul _

/-! ## 5. Real derivatives of maps of the plane -/

/-- The map `z ↦ Re z · g (Im z)` has partial derivatives `g` and `Re z · g'`. -/
theorem hasFDerivAt_reMulIm {g : ℝ → ℂ} {g' : ℂ} {z : ℂ} (hg : HasDerivAt g g' z.im) :
    HasFDerivAt (fun z : ℂ => (z.re : ℂ) * g z.im) (reImCLM (g z.im) (z.re * g')) z := by
  have h1 : HasFDerivAt (fun z : ℂ => (z.re : ℂ)) (ofRealCLM.comp reCLM) z :=
    (ofRealCLM.comp reCLM).hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℂ => g z.im)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g').comp imCLM) z :=
    hg.hasFDerivAt.comp z imCLM.hasFDerivAt
  refine (h1.mul h2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.add_apply]
  erw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, reCLM_apply, imCLM_apply, ofRealCLM_apply, smul_eq_mul]
  change _ = v.re • g z.im + v.im • ((z.re : ℂ) * g')
  rw [Complex.real_smul, Complex.real_smul]
  erw [Complex.real_smul]
  ring

/-- Composition with a complex-differentiable map multiplies both partial derivatives. -/
theorem hasFDerivAt_comp_reImCLM {G : ℂ → ℂ} {G' : ℂ} {P : ℂ → ℂ} {z a b : ℂ}
    (hG : HasDerivAt G G' (P z)) (hP : HasFDerivAt P (reImCLM a b) z) :
    HasFDerivAt (fun z => G (P z)) (reImCLM (G' * a) (G' * b)) z := by
  refine (hG.comp_hasFDerivAt z hP).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  erw [ContinuousLinearMap.smul_apply]
  simp only [reImCLM_apply, Complex.real_smul, smul_eq_mul]
  change _ = v.re • (G' * a) + v.im • (G' * b)
  rw [Complex.real_smul, Complex.real_smul]
  ring

/-! ## 6. The exterior map and its Fourier series on circles -/

/-- The exterior map `w ↦ w + F (1/w)`. -/
noncomputable def extMap (F : ℂ → ℂ) (w : ℂ) : ℂ := w + F w⁻¹

/-- The frequencies `1, −1, −2, …`. -/
def freq : ℕ → ℤ
  | 0 => 1
  | n + 1 => -(n + 1 : ℤ)

theorem freq_injective : Function.Injective freq := by
  intro m n h
  cases m <;> cases n <;> simp [freq] at h ⊢ <;> omega

/-- The point `ρ e^{it}`. -/
noncomputable def pol (ρ t : ℝ) : ℂ := (ρ : ℂ) * ex 1 t

theorem ex_one (t : ℝ) : ex 1 t = exp (t * I) := by simp [ex]

theorem norm_pol {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) : ‖pol ρ t‖ = ρ := by
  rw [pol, norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ]

theorem inv_pol_pow {ρ : ℝ} (t : ℝ) (m : ℕ) :
    (pol ρ t)⁻¹ ^ m = (ρ : ℂ)⁻¹ ^ m * ex (-(m : ℤ)) t := by
  have h : ∀ k : ℕ, ex 1 t ^ k = ex k t := fun k => by
    induction k with
    | zero => simp [ex]
    | succ k ih => rw [pow_succ, ih, ex_mul]; push_cast; ring_nf
  have hinv : (ex 1 t)⁻¹ = ex (-1) t := by
    rw [← conj_ex]; unfold ex; rw [← exp_conj, ← exp_neg]; congr 1; simp [conj_ofReal]
  rw [pol, mul_inv, mul_pow, hinv]
  congr 1
  rw [show ex (-1) t ^ m = ex (-(m : ℤ)) t by
    induction m with
    | zero => simp [ex]
    | succ k ih => rw [pow_succ, ih, ex_mul]; push_cast; ring_nf]

/-- The Fourier coefficients of `t ↦ G (ρ e^{it})`, when `F 0 = 0`. -/
noncomputable def cG (F : ℂ → ℂ) (ρ : ℝ) : ℕ → ℂ
  | 0 => ρ
  | n + 1 => coeff F (n + 1) * (ρ : ℂ)⁻¹ ^ (n + 1)

/-- The Fourier coefficients of `t ↦ e^{it} G' (ρ e^{it})`. -/
noncomputable def aG (F : ℂ → ℂ) (ρ : ℝ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => -((n + 1 : ℂ) * coeff F (n + 1) * (ρ : ℂ)⁻¹ ^ (n + 2))

theorem coeff_zero : coeff F 0 = F 0 := by simp [coeff]

theorem hasSum_coeff_succ (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0) {u : ℂ}
    (hu : ‖u‖ < 1) : HasSum (fun n => coeff F (n + 1) * u ^ (n + 1)) (F u) := by
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_coeff hF hu)
  simpa [coeff_zero, hF0] using h

/-- The Taylor series of `F'`. -/
theorem hasSum_deriv_coeff (hF : DifferentiableOn ℂ F (ball 0 1)) {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun n : ℕ => ((n : ℂ) + 1) * coeff F (n + 1) * u ^ n) (deriv F u) := by
  have hF' : DifferentiableOn ℂ (deriv F) (ball 0 1) := hF.deriv isOpen_ball
  convert hasSum_coeff hF' hu using 2 with n
  simp only [coeff, iteratedDeriv_succ']
  rw [Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

theorem hasDerivAt_extMap (hF : DifferentiableOn ℂ F (ball 0 1)) {w : ℂ} (hw : 1 < ‖w‖) :
    HasDerivAt (extMap F) (1 - deriv F w⁻¹ * (w ^ 2)⁻¹) w := by
  have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have hu : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hw
  have hd : HasDerivAt F (deriv F w⁻¹) w⁻¹ :=
    (hF.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
  have := (hasDerivAt_id w).add (hd.comp w (hasDerivAt_inv hw0))
  convert this using 1
  ring

theorem summable_cG (hF : DifferentiableOn ℂ F (ball 0 1)) {ρ : ℝ} (hρ : 1 < ρ) :
    Summable fun m => ‖cG F ρ m‖ := by
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.2 (by linarith)
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  rw [← summable_nat_add_iff 1]
  refine ((summable_nat_add_iff 1).2 (summable_coeff_weighted hF 0 hr0 hr1)).congr fun n => ?_
  simp [cG, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ ρ)]

theorem summable_aG (hF : DifferentiableOn ℂ F (ball 0 1)) {ρ : ℝ} (hρ : 1 < ρ) :
    Summable fun m => ‖aG F ρ m‖ := by
  have hr0 : 0 ≤ ρ⁻¹ := inv_nonneg.2 (by linarith)
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  rw [← summable_nat_add_iff 1]
  refine (((summable_nat_add_iff 1).2 (summable_coeff_weighted hF 1 hr0 hr1)).mul_left
    ρ⁻¹).congr fun n => ?_
  have hρ0 : (0:ℝ) ≤ ρ := by linarith
  simp only [aG, norm_neg, norm_mul, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hρ0, pow_one]
  rw [show ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 by norm_cast]
  push_cast
  ring

theorem hasSum_cG (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0) {ρ : ℝ} (hρ : 1 < ρ)
    (t : ℝ) : HasSum (fun m => cG F ρ m * ex (freq m) t) (extMap F (pol ρ t)) := by
  have hρ0 : (0:ℝ) ≤ ρ := by linarith
  have hu : ‖(pol ρ t)⁻¹‖ < 1 := by
    rw [norm_inv, norm_pol hρ0]; exact inv_lt_one_of_one_lt₀ hρ
  refine (hasSum_nat_add_iff' 1).1 ?_
  have h := hasSum_coeff_succ hF hF0 hu
  simp only [Finset.range_one, Finset.sum_singleton, cG, freq, extMap]
  convert h using 1
  · funext n
    rw [inv_pol_pow]; push_cast; ring
  · simp [pol]

theorem hasSum_aG (hF : DifferentiableOn ℂ F (ball 0 1)) {ρ : ℝ} (hρ : 1 < ρ) (t : ℝ) :
    HasSum (fun m => aG F ρ m * ex (freq m) t)
      (ex 1 t * (1 - deriv F (pol ρ t)⁻¹ * ((pol ρ t) ^ 2)⁻¹)) := by
  have hρ0 : (0:ℝ) ≤ ρ := by linarith
  have hu : ‖(pol ρ t)⁻¹‖ < 1 := by
    rw [norm_inv, norm_pol hρ0]; exact inv_lt_one_of_one_lt₀ hρ
  refine (hasSum_nat_add_iff' 1).1 ?_
  have h := ((hasSum_deriv_coeff hF hu).mul_right ((pol ρ t)⁻¹ ^ 2 * ex 1 t)).neg
  simp only [Finset.range_one, Finset.sum_singleton, aG, freq]
  convert h using 1
  · funext n
    rw [mul_assoc _ ((pol ρ t)⁻¹ ^ n), ← mul_assoc ((pol ρ t)⁻¹ ^ n), ← pow_add, inv_pol_pow,
      mul_assoc _ (ex _ t), ex_mul]
    push_cast; ring_nf
  · rw [inv_pow]; simp [ex]; ring

/-! ## 7. The two coefficient sums -/

omit [Countable ι] in
theorem summable_norm_sq {a : ι → ℂ} (ha : Summable fun k => ‖a k‖) :
    Summable fun k => ‖a k‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) (ha.mul_right (∑' j, ‖a j‖))
  rw [sq]
  exact mul_le_mul_of_nonneg_left (ha.le_tsum k fun j _ => norm_nonneg _) (norm_nonneg _)

theorem norm_sq_aG_succ (ρ : ℝ) (hρ : 0 ≤ ρ) (n : ℕ) :
    ‖aG F ρ (n + 1)‖ ^ 2 = ((n : ℝ) + 1) ^ 2 * ‖coeff F (n + 1)‖ ^ 2 * (ρ⁻¹) ^ (2 * (n + 2)) := by
  simp only [aG, norm_neg, norm_mul, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hρ]
  rw [show ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 by norm_cast]
  ring

/-- The annulus sum, from below by its partial sums. -/
theorem tsum_norm_sq_aG_ge (hF : DifferentiableOn ℂ F (ball 0 1)) {ρ : ℝ} (hρ : 1 < ρ) (N : ℕ) :
    1 + ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ 2 * ‖coeff F (n + 1)‖ ^ 2 * (ρ⁻¹) ^ (2 * (n + 2)) ≤
      ∑' m, ‖aG F ρ m‖ ^ 2 := by
  have hs := summable_norm_sq (summable_aG hF hρ)
  refine le_trans (le_of_eq ?_) (hs.sum_le_tsum (Finset.range (N + 1)) fun _ _ => sq_nonneg _)
  rw [Finset.sum_range_succ']
  simp only [norm_sq_aG_succ ρ (by linarith)]
  simp [aG, add_comm]

theorem im_conj_cG_mul_aG_succ (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    (conj (cG F R (n + 1)) * (I * R * aG F R (n + 1))).im =
      -(((n : ℝ) + 1) * ‖coeff F (n + 1)‖ ^ 2 * (R⁻¹) ^ (2 * (n + 1))) := by
  have hR' : (R : ℂ) ≠ 0 ∨ R = 0 := by
    by_cases h : R = 0
    · exact Or.inr h
    · exact Or.inl (by exact_mod_cast h)
  simp only [cG, aG, map_mul, map_pow, map_inv₀, Complex.conj_ofReal]
  have e : conj (coeff F (n + 1)) * ((R : ℂ)⁻¹ ^ (n + 1)) *
      (I * R * -((n + 1 : ℂ) * coeff F (n + 1) * (R : ℂ)⁻¹ ^ (n + 2))) =
      -I * (((n : ℝ) + 1) * (R * R⁻¹ ^ (2 * (n + 1) + 1)) : ℝ) * (conj (coeff F (n + 1)) * coeff F (n + 1)) := by
    push_cast; ring
  rw [e, Complex.conj_mul']
  rcases hR' with hR' | hR'
  · have hR0 : R ≠ 0 := by exact_mod_cast hR'
    have : R * R⁻¹ ^ (2 * (n + 1) + 1) = R⁻¹ ^ (2 * (n + 1)) := by
      rw [pow_succ]; field_simp
    rw [this]
    simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    norm_cast
    simp
    ring
  · subst hR'; simp

/-- The star-region sum, from above by its partial sums. -/
theorem im_tsum_cG_aG_le (hF : DifferentiableOn ℂ F (ball 0 1)) {R : ℝ} (hR : 1 < R) (N : ℕ) :
    (∑' m, conj (cG F R m) * (I * R * aG F R m)).im ≤
      R ^ 2 - ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * ‖coeff F (n + 1)‖ ^ 2 * (R⁻¹) ^ (2 * (n + 1)) := by
  have hR0 : (0:ℝ) ≤ R := by linarith
  have hsc : Summable fun m => ‖I * R * aG F R m‖ :=
    ((summable_aG hF hR).mul_left (‖I * (R : ℂ)‖)).congr fun m => (norm_mul _ _).symm
  have hs := summable_conj_mul (summable_cG hF hR) hsc
  have hh := imCLM.hasSum hs.hasSum
  simp only [imCLM_apply] at hh
  rw [← hh.tsum_eq, hh.summable.tsum_eq_zero_add]
  have h0 : (conj (cG F R 0) * (I * R * aG F R 0)).im = R ^ 2 := by
    simp [cG, aG, Complex.conj_ofReal, sq]
  rw [h0]
  simp only [im_conj_cG_mul_aG_succ R hR0]
  have htail := (summable_nat_add_iff 1).2 hh.summable
  simp only [im_conj_cG_mul_aG_succ R hR0] at htail
  rw [← htail.sum_add_tsum_nat_add N]
  have hnp : ∑' i, -(((((i + N : ℕ) : ℝ) + 1) * ‖coeff F (i + N + 1)‖ ^ 2 *
      (R⁻¹) ^ (2 * (i + N + 1)))) ≤ 0 :=
    tsum_nonpos fun i => neg_nonpos.2 (by positivity)
  simp only [Finset.sum_neg_distrib]
  linarith

/-! ## 8. The parametrized annulus -/

/-- The radial derivative `e^{it} G'(ρ e^{it})`. -/
noncomputable def dA (F : ℂ → ℂ) (ρ t : ℝ) : ℂ :=
  ex 1 t * (1 - deriv F (pol ρ t)⁻¹ * ((pol ρ t) ^ 2)⁻¹)

theorem continuous_pol_reIm : Continuous fun z : ℂ => pol z.re z.im := by
  unfold pol ex; fun_prop

theorem measurable_dA (F : ℂ → ℂ) : Measurable fun z : ℂ => dA F z.re z.im := by
  unfold dA
  have hp := continuous_pol_reIm
  refine ((continuous_ex 1).comp continuous_im).measurable.mul (measurable_const.sub ?_)
  exact ((measurable_deriv F).comp hp.measurable.inv).mul (hp.measurable.pow_const 2).inv

theorem hasDerivAt_ex_one (t : ℝ) : HasDerivAt (ex 1) (I * ex 1 t) t := by
  have h := (((hasDerivAt_id (t : ℂ)).mul_const I).cexp).comp_ofReal
  have e : ex 1 = fun y : ℝ => exp (id (y : ℂ) * I) := by funext y; simp [ex]
  rw [e]
  convert h using 1
  simp; ring

/-- The annulus, parametrized by `z ↦ G (Re z · e^{i Im z})`. -/
noncomputable def annMap (F : ℂ → ℂ) (z : ℂ) : ℂ := extMap F (pol z.re z.im)

theorem hasFDerivAt_annMap (hF : DifferentiableOn ℂ F (ball 0 1)) {z : ℂ} (hz : 1 < z.re) :
    HasFDerivAt (annMap F) (reImCLM (dA F z.re z.im) (z.re * I * dA F z.re z.im)) z := by
  have hp : HasFDerivAt (fun z : ℂ => (z.re : ℂ) * ex 1 z.im)
      (reImCLM (ex 1 z.im) (z.re * (I * ex 1 z.im))) z :=
    hasFDerivAt_reMulIm (hasDerivAt_ex_one z.im)
  have hG := hasDerivAt_extMap hF (w := pol z.re z.im)
    (by rw [norm_pol (by linarith)]; exact hz)
  have h := hasFDerivAt_comp_reImCLM (P := fun z : ℂ => (z.re : ℂ) * ex 1 z.im) (z := z) hG hp
  have e : reImCLM (dA F z.re z.im) (z.re * I * dA F z.re z.im) =
      reImCLM ((1 - deriv F (pol z.re z.im)⁻¹ * ((pol z.re z.im) ^ 2)⁻¹) * ex 1 z.im)
        ((1 - deriv F (pol z.re z.im)⁻¹ * ((pol z.re z.im) ^ 2)⁻¹) * (z.re * (I * ex 1 z.im))) := by
    unfold dA; congr 1 <;> ring
  rw [e]
  exact h

theorem det_annMap (ρ : ℝ) (d : ℂ) : (reImCLM d (ρ * I * d)).det = ρ * ‖d‖ ^ 2 := by
  rw [det_reImCLM]
  have : conj d * (ρ * I * d) = (ρ * ‖d‖ ^ 2 : ℝ) * I := by
    rw [show conj d * (ρ * I * d) = ρ * I * (conj d * d) by ring, Complex.conj_mul']
    push_cast; ring
  rw [this, Complex.mul_I_im, Complex.ofReal_re]

theorem measurableSet_reProdIm {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s ×ℂ t) :=
  (Complex.measurable_re hs).inter (Complex.measurable_im ht)

theorem injOn_annMap (hinj : InjOn (extMap F) {w | 1 < ‖w‖}) {r R : ℝ} (hr : 1 < r) :
    InjOn (annMap F) (Ioo r R ×ℂ Ioo 0 (2 * π)) := by
  intro z₁ h₁ z₂ h₂ he
  have hn : ∀ z ∈ Ioo r R ×ℂ Ioo 0 (2 * π), 1 < ‖pol z.re z.im‖ := fun z hz => by
    rw [norm_pol (by linarith [hz.1.1])]; linarith [hz.1.1]
  have hp : pol z₁.re z₁.im = pol z₂.re z₂.im := hinj (hn z₁ h₁) (hn z₂ h₂) he
  have hre : z₁.re = z₂.re := by
    have := congrArg norm hp
    rwa [norm_pol (by linarith [h₁.1.1]), norm_pol (by linarith [h₂.1.1])] at this
  have hex : ex 1 z₁.im = ex 1 z₂.im := by
    rw [pol, pol, hre] at hp
    exact mul_left_cancel₀ (ofReal_ne_zero.2 (by linarith [h₂.1.1])) hp
  rw [ex_one, ex_one, Complex.exp_eq_exp_iff_exists_int] at hex
  obtain ⟨n, hn⟩ := hex
  have him : z₁.im = z₂.im + n * (2 * π) := by
    have h' : ((z₁.im : ℂ)) * I = ((z₂.im + n * (2 * π) : ℝ) : ℂ) * I := by
      rw [hn]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ I_ne_zero h'
  have hb1 : z₁.im ∈ Ioo 0 (2 * π) := h₁.2
  have hb2 : z₂.im ∈ Ioo 0 (2 * π) := h₂.2
  obtain ⟨hb1l, hb1r⟩ := hb1
  obtain ⟨hb2l, hb2r⟩ := hb2
  have h2π : (0:ℝ) ≤ 2 * π := by positivity
  have hlt : (n : ℝ) < 1 := by
    refine lt_of_not_ge fun hc => ?_
    have := mul_le_mul_of_nonneg_right hc h2π
    linarith
  have hgt : (-1 : ℝ) < n := by
    refine lt_of_not_ge fun hc => ?_
    have := mul_le_mul_of_nonneg_right hc h2π
    linarith
  have hn0 : n = 0 := by
    have : n < 1 := by exact_mod_cast hlt
    have : -1 < n := by exact_mod_cast hgt
    omega
  subst hn0
  exact Complex.ext hre (by simpa using him)

/-- The radial integral of the annulus density, with finitely many terms. -/
theorem integral_annulus_density (N : ℕ) (b : ℕ → ℝ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∫ x in r..R, 2 * π * x * (1 + ∑ n ∈ Finset.range N, ((n:ℝ) + 1) ^ 2 * b n * (x⁻¹) ^ (2 * (n + 2))) =
      π * (R ^ 2 - r ^ 2) +
        π * ∑ n ∈ Finset.range N, ((n:ℝ) + 1) * b n * ((r⁻¹) ^ (2 * (n + 1)) - (R⁻¹) ^ (2 * (n + 1))) := by
  have hderiv : ∀ x ∈ uIcc r R, HasDerivAt
      (fun y => π * y ^ 2 + ∑ n ∈ Finset.range N, -(π * (((n:ℝ) + 1) * b n * (y⁻¹) ^ (2 * (n + 1)))))
      (2 * π * x * (1 + ∑ n ∈ Finset.range N, ((n:ℝ) + 1) ^ 2 * b n * (x⁻¹) ^ (2 * (n + 2)))) x := by
    intro x hx
    rw [uIcc_of_le hrR] at hx
    have hx0 : x ≠ 0 := (hr.trans_le hx.1).ne'
    have h1 : HasDerivAt (fun y : ℝ => π * y ^ 2) (π * (2 * x)) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul π)
    have h2 : ∀ n ∈ Finset.range N, HasDerivAt
        (fun y : ℝ => -(π * (((n:ℝ) + 1) * b n * (y⁻¹) ^ (2 * (n + 1)))))
        (2 * π * x * (((n:ℝ) + 1) ^ 2 * b n * (x⁻¹) ^ (2 * (n + 2)))) x := by
      intro n _
      have h := (((hasDerivAt_inv hx0).pow (2 * (n + 1))).const_mul (((n:ℝ) + 1) * b n)).const_mul π
      convert h.neg using 1
      have e : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      rw [e]
      simp only [inv_pow]
      field_simp
      push_cast
      ring
    convert h1.add (HasDerivAt.fun_sum h2) using 1
    rw [mul_add, mul_one, Finset.mul_sum]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp only [Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hrR]
    refine ContinuousOn.mul (by fun_prop) (continuousOn_const.add
      (continuousOn_finset_sum _ fun n _ => ContinuousOn.mul continuousOn_const ?_))
    exact (continuousOn_inv₀.mono fun x hx => (hr.trans_le hx.1).ne').pow _

/-- The partial annulus sum. -/
noncomputable def annSum (F : ℂ → ℂ) (N : ℕ) (r R : ℝ) : ℝ :=
  π * (R ^ 2 - r ^ 2) + π * ∑ n ∈ Finset.range N,
    ((n:ℝ) + 1) * ‖coeff F (n + 1)‖ ^ 2 * ((r⁻¹) ^ (2 * (n + 1)) - (R⁻¹) ^ (2 * (n + 1)))

/-- The annulus density with finitely many terms. -/
noncomputable def annDens (F : ℂ → ℂ) (N : ℕ) (x : ℝ) : ℝ :=
  2 * π * x * (1 + ∑ n ∈ Finset.range N, ((n:ℝ) + 1) ^ 2 * ‖coeff F (n + 1)‖ ^ 2 * (x⁻¹) ^ (2 * (n + 2)))

theorem annDens_nonneg (F : ℂ → ℂ) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ annDens F N x := by
  unfold annDens
  refine mul_nonneg (by positivity) (add_nonneg zero_le_one (Finset.sum_nonneg fun n _ => ?_))
  have : 0 ≤ x⁻¹ := inv_nonneg.2 hx
  positivity

/-- The area of the image of the annulus `r < |w| < R`, from below. -/
theorem annulus_area_ge (hF : DifferentiableOn ℂ F (ball 0 1))
    (hinj : InjOn (extMap F) {w | 1 < ‖w‖}) {r R : ℝ} (hr : 1 < r) (hrR : r < R) (N : ℕ) :
    ENNReal.ofReal (annSum F N r R) ≤ volume (annMap F '' (Ioo r R ×ℂ Ioo 0 (2 * π))) := by
  have hbox : MeasurableSet (Ioo r R ×ℂ Ioo 0 (2 * π)) :=
    measurableSet_reProdIm measurableSet_Ioo measurableSet_Ioo
  have hD : ∀ z ∈ Ioo r R ×ℂ Ioo 0 (2 * π), HasFDerivWithinAt (annMap F)
      (reImCLM (dA F z.re z.im) (z.re * I * dA F z.re z.im)) (Ioo r R ×ℂ Ioo 0 (2 * π)) z :=
    fun z hz => (hasFDerivAt_annMap hF (by linarith [hz.1.1])).hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hbox hD (injOn_annMap hinj hr)]
  have hdet : ∀ z ∈ Ioo r R ×ℂ Ioo 0 (2 * π),
      ENNReal.ofReal |(reImCLM (dA F z.re z.im) (z.re * I * dA F z.re z.im)).det| =
        ENNReal.ofReal (z.re * ‖dA F z.re z.im‖ ^ 2) := fun z hz => by
    have hz0 : 0 ≤ z.re := by linarith [hz.1.1]
    rw [det_annMap, abs_of_nonneg (mul_nonneg hz0 (sq_nonneg _))]
  rw [setLIntegral_congr_fun hbox hdet]
  have hmeas : Measurable fun z : ℂ => ENNReal.ofReal (z.re * ‖dA F z.re z.im‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp (Complex.measurable_re.mul ((measurable_dA F).norm.pow_const 2))
  rw [lintegral_reProdIm hmeas]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  have hP : ∀ x ∈ Ioo r R, ENNReal.ofReal (annDens F N x) ≤
      ∫⁻ y in Ioo 0 (2 * π), ENNReal.ofReal (x * ‖dA F x y‖ ^ 2) := by
    intro x hx
    have hx1 : 1 < x := hr.trans hx.1
    have hx0 : 0 ≤ x := by linarith
    have hT : ∀ y, dA F x y = ∑' m, aG F x m * ex (freq m) y := fun y =>
      (hasSum_aG hF hx1 y).tsum_eq.symm
    simp only [hT]
    have hcont : Continuous fun y => x * ‖∑' m, aG F x m * ex (freq m) y‖ ^ 2 :=
      continuous_const.mul ((continuous_tsum_mul_ex (summable_aG hF hx1)).norm.pow 2)
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      (ae_of_all _ fun y => mul_nonneg hx0 (sq_nonneg _)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_const_mul, integral_norm_sq_tsum freq_injective (summable_aG hF hx1)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := tsum_norm_sq_aG_ge hF hx1 N
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * π * x)
    unfold annDens
    linarith
  have hPc : ContinuousOn (annDens F N) (Icc r R) := by
    unfold annDens
    refine ContinuousOn.mul (by fun_prop) (continuousOn_const.add
      (continuousOn_finset_sum _ fun n _ => ContinuousOn.mul continuousOn_const ?_))
    exact (continuousOn_inv₀.mono fun x hx => (by linarith [hx.1] : (0:ℝ) < x).ne').pow _
  calc ENNReal.ofReal (annSum F N r R)
      = ∫⁻ x in Ioo r R, ENNReal.ofReal (annDens F N x) := by
        rw [← ofReal_integral_eq_lintegral_ofReal ((hPc.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
          ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx =>
            annDens_nonneg F N (by linarith [hx.1]))),
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrR.le]
        unfold annDens annSum
        rw [integral_annulus_density N _ (by linarith) hrR.le]
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioo hP

/-! ## 9. The image of a large circle -/

/-- The curve `t ↦ G (R e^{it})`. -/
noncomputable def bdry (F : ℂ → ℂ) (R t : ℝ) : ℂ := extMap F (pol R t)

/-- The density `Im (conj g · g')` of the star region of the curve `g = bdry F R`. -/
noncomputable def starDens (F : ℂ → ℂ) (R t : ℝ) : ℝ := (conj (bdry F R t) * (I * R * dA F R t)).im

theorem conj_ex_mul_ex (t : ℝ) : conj (ex 1 t) * ex 1 t = 1 := by
  rw [conj_ex, ex_mul]; simp [ex]

theorem ex_one_add_two_pi (t : ℝ) : ex 1 (t + 2 * π) = ex 1 t := by
  rw [ex_one, ex_one]; push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem pol_add_two_pi (R t : ℝ) : pol R (t + 2 * π) = pol R t := by
  simp only [pol, ex_one_add_two_pi]

theorem bdry_add_two_pi (F : ℂ → ℂ) (R t : ℝ) : bdry F R (t + 2 * π) = bdry F R t := by
  simp only [bdry, pol_add_two_pi]

theorem hasDerivAt_pol (R t : ℝ) : HasDerivAt (pol R) (I * pol R t) t := by
  have h := (hasDerivAt_ex_one t).const_mul (R : ℂ)
  show HasDerivAt (fun y => (R : ℂ) * ex 1 y) (I * ((R : ℂ) * ex 1 t)) t
  convert h using 1
  ring

theorem pol_ne_zero {R : ℝ} (hR : 0 < R) (t : ℝ) : pol R t ≠ 0 := by
  intro h
  have := norm_pol hR.le t
  rw [h, norm_zero] at this
  linarith

theorem hasDerivAt_bdry (hF : DifferentiableOn ℂ F (ball 0 1)) {R : ℝ} (hR : 1 < R) (t : ℝ) :
    HasDerivAt (bdry F R) (I * R * dA F R t) t := by
  have hG := hasDerivAt_extMap hF (w := pol R t) (by rw [norm_pol (by linarith)]; exact hR)
  have h := hG.comp t (hasDerivAt_pol R t)
  show HasDerivAt (extMap F ∘ pol R) _ t
  convert h using 1
  simp only [dA, pol]; ring

theorem continuous_bdry (hF : DifferentiableOn ℂ F (ball 0 1)) {R : ℝ} (hR : 1 < R) :
    Continuous (bdry F R) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_bdry hF hR t).continuousAt

theorem continuous_starDens (hF : DifferentiableOn ℂ F (ball 0 1)) {R : ℝ} (hR : 1 < R) :
    Continuous (starDens F R) := by
  have hdA : Continuous (dA F R) := by
    have : ∀ t, dA F R t = ∑' m, aG F R m * ex (freq m) t := fun t =>
      (hasSum_aG hF hR t).tsum_eq.symm
    rw [funext this]
    exact continuous_tsum_mul_ex (summable_aG hF hR)
  unfold starDens
  exact Complex.continuous_im.comp
    ((Complex.continuous_conj.comp (continuous_bdry hF hR)).mul (continuous_const.mul hdA))

/-- Bounds for `F` and `F'` on the disc of radius `1/2`. -/
theorem exists_bound (hF : DifferentiableOn ℂ F (ball 0 1)) :
    ∃ M, 0 ≤ M ∧ ∀ u ∈ closedBall (0:ℂ) (1/2), ‖F u‖ ≤ M ∧ ‖deriv F u‖ ≤ M := by
  have hsub : closedBall (0:ℂ) (1/2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0:ℂ) (1/2)).exists_bound_of_continuousOn
    (hF.continuousOn.mono hsub)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0:ℂ) (1/2)).exists_bound_of_continuousOn
    ((hF.deriv isOpen_ball).continuousOn.mono hsub)
  refine ⟨max M₀ M₁, (norm_nonneg _).trans ((hM₀ 0 (mem_closedBall_self (by norm_num))).trans
    (le_max_left _ _)), fun u hu => ⟨(hM₀ u hu).trans (le_max_left _ _),
      (hM₁ u hu).trans (le_max_right _ _)⟩⟩

theorem starDens_eq {R : ℝ} (hR : 0 < R) (t : ℝ) :
    starDens F R t = R ^ 2 * ((1 + conj (F (pol R t)⁻¹ * (pol R t)⁻¹)) *
      (1 - deriv F (pol R t)⁻¹ * ((pol R t)⁻¹) ^ 2)).re := by
  have he : conj (ex 1 t) * ex 1 t = 1 := conj_ex_mul_ex t
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have he0 : ex 1 t ≠ 0 := by intro h; simp [h] at he
  have hce : conj (ex 1 t) = (ex 1 t)⁻¹ := eq_inv_of_mul_eq_one_left he
  have key : conj (bdry F R t) * (I * R * dA F R t) =
      ((R ^ 2 : ℝ) : ℂ) * (I * ((1 + conj (F (pol R t)⁻¹ * (pol R t)⁻¹)) *
        (1 - deriv F (pol R t)⁻¹ * ((pol R t)⁻¹) ^ 2))) := by
    simp only [bdry, extMap, dA, map_add, map_mul, map_inv₀]
    generalize F (pol R t)⁻¹ = A
    generalize deriv F (pol R t)⁻¹ = B
    simp only [pol, map_mul, Complex.conj_ofReal, hce]
    push_cast
    field_simp
  rw [starDens, key, Complex.im_ofReal_mul, Complex.I_mul_im]

/-- For a large radius the curve is star-shaped about `0`. -/
theorem starDens_pos {M R : ℝ} (hM : ∀ u ∈ closedBall (0:ℂ) (1/2), ‖F u‖ ≤ M ∧ ‖deriv F u‖ ≤ M)
    (hR2 : 2 ≤ R) (hRM : 4 * M ≤ R) (t : ℝ) : 0 < starDens F R t := by
  have hR : 0 < R := by linarith
  rw [starDens_eq hR]
  refine mul_pos (by positivity) ?_
  set u := (pol R t)⁻¹ with hu
  have hun : ‖u‖ = R⁻¹ := by rw [hu, norm_inv, norm_pol hR.le]
  have hRi : R⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hR (by norm_num)]; linarith
  have humem : u ∈ closedBall (0:ℂ) (1/2) := by rw [mem_closedBall_zero_iff, hun]; exact hRi
  obtain ⟨h1, h2⟩ := hM u humem
  have hM0 : 0 ≤ M := (norm_nonneg _).trans h1
  have hRM' : M * R⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hR]; linarith
  set ε := conj (F u * u) with hε_def
  set δ := -(deriv F u * u ^ 2) with hδ_def
  have hε : ‖ε‖ ≤ 1 / 4 := by
    rw [hε_def, Complex.norm_conj, norm_mul, hun]
    calc ‖F u‖ * R⁻¹ ≤ M * R⁻¹ := by gcongr
    _ ≤ 1 / 4 := hRM'
  have hδ : ‖δ‖ ≤ 1 / 4 := by
    rw [hδ_def, norm_neg, norm_mul, norm_pow, hun]
    calc ‖deriv F u‖ * R⁻¹ ^ 2 ≤ M * R⁻¹ ^ 2 := by gcongr
    _ ≤ M * R⁻¹ := by
        gcongr
        exact pow_le_of_le_one (inv_nonneg.2 hR.le) (by linarith) two_ne_zero
    _ ≤ 1 / 4 := hRM'
  have key : (1 + ε) * (1 - deriv F u * u ^ 2) = 1 + (ε + δ + ε * δ) := by
    rw [hδ_def]; ring
  rw [key, Complex.add_re, Complex.one_re]
  have hb : ‖ε + δ + ε * δ‖ ≤ 9 / 16 := by
    calc ‖ε + δ + ε * δ‖ ≤ ‖ε‖ + ‖δ‖ + ‖ε‖ * ‖δ‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
          gcongr
          exact norm_add_le _ _
    _ ≤ 1 / 4 + 1 / 4 + 1 / 4 * (1 / 4) := by gcongr
    _ = 9 / 16 := by norm_num
  have := Complex.abs_re_le_norm (ε + δ + ε * δ)
  linarith [neg_abs_le (ε + δ + ε * δ).re]

theorem norm_F_mul_le {M R : ℝ} (hM : ∀ u ∈ closedBall (0:ℂ) (1/2), ‖F u‖ ≤ M ∧ ‖deriv F u‖ ≤ M)
    (hR2 : 2 ≤ R) (hRM : 4 * M ≤ R) (t : ℝ) : ‖F (pol R t)⁻¹ * (pol R t)⁻¹‖ ≤ 1 / 4 := by
  have hR : 0 < R := by linarith
  have hun : ‖(pol R t)⁻¹‖ = R⁻¹ := by rw [norm_inv, norm_pol hR.le]
  have hRi : R⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hR (by norm_num)]; linarith
  have h1 := (hM (pol R t)⁻¹ (by rw [mem_closedBall_zero_iff, hun]; exact hRi)).1
  have hM0 : 0 ≤ M := (norm_nonneg _).trans h1
  rw [norm_mul, hun]
  calc ‖F (pol R t)⁻¹‖ * R⁻¹ ≤ M * R⁻¹ := by gcongr
  _ ≤ 1 / 4 := by rw [← div_eq_mul_inv, div_le_iff₀ hR]; linarith

/-- The curve divided by the circle, `1 + F (1/w) / w`. -/
noncomputable def bq (F : ℂ → ℂ) (R t : ℝ) : ℂ := bdry F R t * (pol R t)⁻¹

/-- A continuous argument `t + arg (bq t)` of the curve. -/
noncomputable def bθ (F : ℂ → ℂ) (R t : ℝ) : ℝ := t + arg (bq F R t)

theorem bq_eq {R : ℝ} (hR : 0 < R) (t : ℝ) : bq F R t = 1 + F (pol R t)⁻¹ * (pol R t)⁻¹ := by
  have h0 := pol_ne_zero hR t
  simp only [bq, bdry, extMap]
  field_simp

theorem bq_add_two_pi (F : ℂ → ℂ) (R t : ℝ) : bq F R (t + 2 * π) = bq F R t := by
  simp only [bq, bdry_add_two_pi, pol_add_two_pi]

theorem bθ_add_two_pi (F : ℂ → ℂ) (R t : ℝ) : bθ F R (t + 2 * π) = bθ F R t + 2 * π := by
  simp only [bθ, bq_add_two_pi]; ring

section Lift

variable {M R : ℝ} (hM : ∀ u ∈ closedBall (0:ℂ) (1/2), ‖F u‖ ≤ M ∧ ‖deriv F u‖ ≤ M)
  (hR2 : 2 ≤ R) (hRM : 4 * M ≤ R)
include hM hR2 hRM

theorem bq_mem_slitPlane (t : ℝ) : bq F R t ∈ slitPlane := by
  rw [bq_eq (by linarith)]
  exact mem_slitPlane_of_norm_lt_one (by linarith [norm_F_mul_le hM hR2 hRM t])

theorem bdry_ne_zero (t : ℝ) : bdry F R t ≠ 0 := by
  have hw0 := pol_ne_zero (by linarith : (0:ℝ) < R) t
  have hq := slitPlane_ne_zero (bq_mem_slitPlane hM hR2 hRM t)
  intro h
  apply hq
  simp [bq, h]

omit hM hR2 hRM in
theorem bdry_eq_lift (hR : 0 < R) (t : ℝ) : bdry F R t = ‖bdry F R t‖ * exp (bθ F R t * I) := by
  have hw0 := pol_ne_zero hR t
  have hb : bdry F R t = pol R t * bq F R t := by simp only [bq]; field_simp
  have hq := norm_mul_exp_arg_mul_I (bq F R t)
  rw [hb, norm_mul, norm_pol hR.le, bθ]
  push_cast
  rw [add_mul, Complex.exp_add]
  simp only [pol, ex_one]
  linear_combination (-(R:ℂ) * exp (t * I)) * hq

omit hM hR2 hRM in
theorem hasDerivAt_bq (hF : DifferentiableOn ℂ F (ball 0 1)) {R : ℝ} (hR : 1 < R) (t : ℝ) :
    HasDerivAt (bq F R) ((I * R * dA F R t - I * bdry F R t) * (pol R t)⁻¹) t := by
  have hw0 := pol_ne_zero (by linarith : (0:ℝ) < R) t
  have hinv : HasDerivAt (fun t => (pol R t)⁻¹) (-((pol R t) ^ 2)⁻¹ * (I * pol R t)) t :=
    (hasDerivAt_inv hw0).comp t (hasDerivAt_pol R t)
  have h := (hasDerivAt_bdry hF hR t).mul hinv
  convert h using 1
  field_simp
  ring

theorem hasDerivAt_bθ (hF : DifferentiableOn ℂ F (ball 0 1)) (t : ℝ) :
    HasDerivAt (bθ F R) (starDens F R t / normSq (bdry F R t)) t := by
  have hR : 1 < R := by linarith
  have hw0 := pol_ne_zero (by linarith : (0:ℝ) < R) t
  have hb0 := bdry_ne_zero hM hR2 hRM t
  have hlog := (hasDerivAt_bq hF hR t).clog_real (bq_mem_slitPlane hM hR2 hRM t)
  have him := (imCLM.hasFDerivAt (x := log (bq F R t))).comp_hasDerivAt t hlog
  have h := (hasDerivAt_id t).add him
  show HasDerivAt (fun t => t + arg (bq F R t)) _ t
  convert h using 1
  · funext y; simp [Complex.log_im]
  · have e1 : (I * R * dA F R t - I * bdry F R t) * (pol R t)⁻¹ / bq F R t =
        I * R * dA F R t / bdry F R t - I := by
      simp only [bq]; field_simp
    simp only [imCLM_apply]
    rw [e1, Complex.sub_im, Complex.I_im, Complex.div_im, starDens, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring

theorem strictMono_bθ (hF : DifferentiableOn ℂ F (ball 0 1)) : StrictMono (bθ F R) :=
  strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_bθ hM hR2 hRM hF t).deriv]
    exact div_pos (starDens_pos hM hR2 hRM t) (Complex.normSq_pos.2 (bdry_ne_zero hM hR2 hRM t))

theorem continuous_bθ (hF : DifferentiableOn ℂ F (ball 0 1)) : Continuous (bθ F R) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_bθ hM hR2 hRM hF t).continuousAt

end Lift

/-- Two points of a closed curve with a strictly increasing argument lie on different rays from `0`
unless they coincide: no point of the curve is `s` times another for `s > 1`. -/
theorem lift_dir_inj {b : ℝ → ℂ} {θ : ℝ → ℝ} (hθ : StrictMono θ)
    (hper : ∀ t, θ (t + 2 * π) = θ t + 2 * π) (hbper : ∀ t, b (t + 2 * π) = b t)
    (hb : ∀ t, b t = ‖b t‖ * exp (θ t * I)) (hb0 : ∀ t, b t ≠ 0)
    {s : ℝ} (hs : 1 < s) (t t' : ℝ) : (s : ℂ) * b t ≠ b t' := by
  intro h
  have hp : Function.Periodic b (2 * π) := hbper
  set t'' := toIcoMod Real.two_pi_pos t t' with ht''
  have hmem : t'' ∈ Ico t (t + 2 * π) := toIcoMod_mem_Ico _ _ _
  have hbt'' : b t'' = b t' := by
    rw [ht'', ← self_sub_toIcoDiv_zsmul]; exact hp.sub_zsmul_eq _
  rw [← hbt''] at h
  have hn : ‖b t''‖ = s * ‖b t‖ := by
    rw [← h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hbt : ‖b t‖ ≠ 0 := norm_ne_zero_iff.2 (hb0 t)
  have hexp : exp (θ t * I) = exp (θ t'' * I) := by
    have h2 := h
    rw [hb t, hb t'', hn] at h2
    have hne : (s : ℂ) * ‖b t‖ ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (by linarith : s ≠ 0)) (by exact_mod_cast hbt)
    push_cast at h2
    exact mul_left_cancel₀ hne (by linear_combination h2)
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hre : θ t = θ t'' + n * (2 * π) := by
    have := congrArg Complex.im hn'
    simp at this
    linarith
  have h1 : θ t ≤ θ t'' := hθ.monotone hmem.1
  have h2 : θ t'' < θ t + 2 * π := by rw [← hper]; exact hθ hmem.2
  have p : 0 < 2 * π := Real.two_pi_pos
  have hn0 : n = 0 := by
    have b1 : (n : ℝ) ≤ 0 := by nlinarith
    have b2 : (-1 : ℝ) < n := by nlinarith
    have c1 : n ≤ 0 := by exact_mod_cast b1
    have c2 : -1 < n := by exact_mod_cast b2
    omega
  rw [hn0] at hre
  simp only [Int.cast_zero, zero_mul, add_zero] at hre
  have htt : t = t'' := hθ.injective hre
  rw [← htt] at hn
  have : (s - 1) * ‖b t‖ = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact hbt h

/-- Every ray from `0` meets a closed curve with a continuous argument that gains `2π` per turn. -/
theorem lift_dir_surj {b : ℝ → ℂ} {θ : ℝ → ℝ} (hθc : Continuous θ)
    (hper : ∀ t, θ (t + 2 * π) = θ t + 2 * π)
    (hb : ∀ t, b t = ‖b t‖ * exp (θ t * I)) (hb0 : ∀ t, b t ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    ∃ t ∈ Icc 0 (2 * π), ∃ s : ℝ, 0 < s ∧ z = s * b t := by
  set φ := toIcoMod Real.two_pi_pos (θ 0) (arg z) with hφ
  have hmem : φ ∈ Ico (θ 0) (θ 0 + 2 * π) := toIcoMod_mem_Ico _ _ _
  have h2 : θ (2 * π) = θ 0 + 2 * π := by simpa using hper 0
  obtain ⟨t, ht, hθt⟩ := intermediate_value_Icc Real.two_pi_pos.le hθc.continuousOn
    ⟨hmem.1, by rw [h2]; exact hmem.2.le⟩
  refine ⟨t, ht, ‖z‖ / ‖b t‖, div_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 (hb0 t)), ?_⟩
  have hφ' : φ = arg z - toIcoDiv Real.two_pi_pos (θ 0) (arg z) • (2 * π) :=
    (self_sub_toIcoDiv_zsmul _ _ _).symm
  have hexp : exp (θ t * I) = exp (arg z * I) := by
    rw [hθt, hφ']
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-toIcoDiv Real.two_pi_pos (θ 0) (arg z), ?_⟩
    push_cast [zsmul_eq_mul]
    ring
  have hbt : (‖b t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hb0 t)
  calc z = ‖z‖ * exp (arg z * I) := (norm_mul_exp_arg_mul_I z).symm
  _ = ‖z‖ * exp (θ t * I) := by rw [hexp]
  _ = ((‖z‖ / ‖b t‖ : ℝ) : ℂ) * (‖b t‖ * exp (θ t * I)) := by push_cast; field_simp
  _ = ((‖z‖ / ‖b t‖ : ℝ) : ℂ) * b t := by rw [← hb t]

/-! ## 10. The image of the annulus lies in the star region of a large circle -/

/-- The star map `z ↦ Re z · bdry F R (Im z)`. -/
noncomputable def starMap (F : ℂ → ℂ) (R : ℝ) (z : ℂ) : ℂ := (z.re : ℂ) * bdry F R z.im

theorem mem_starMap_image {R s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc 0 (2 * π)) :
    (s : ℂ) * bdry F R t ∈ starMap F R '' (Icc 0 1 ×ℂ Icc 0 (2 * π)) :=
  ⟨s + t * I, by simp [Complex.mem_reProdIm, hs, ht], by simp [starMap]⟩

theorem norm_extMap_sub_le {M : ℝ} (hM : ∀ u ∈ closedBall (0:ℂ) (1/2), ‖F u‖ ≤ M ∧ ‖deriv F u‖ ≤ M)
    {w : ℂ} (hw : 2 ≤ ‖w‖) : ‖extMap F w - w‖ ≤ M := by
  have hw0 : 0 < ‖w‖ := by linarith
  refine (show extMap F w - w = F w⁻¹ by simp [extMap]) ▸ (hM w⁻¹ ?_).1
  rw [mem_closedBall_zero_iff, norm_inv, inv_le_comm₀ hw0 (by norm_num)]
  linarith

theorem isOpen_extMap_image (hF : DifferentiableOn ℂ F (ball 0 1))
    (hinj : InjOn (extMap F) {w | 1 < ‖w‖}) {R : ℝ} (hR : 1 ≤ R) :
    IsOpen (extMap F '' {w | R < ‖w‖}) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w₀, hw₀, rfl⟩
  have hw₀' : 1 < ‖w₀‖ := lt_of_le_of_lt hR hw₀
  have hopen : IsOpen {w : ℂ | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hopen1 : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hdiff : DifferentiableOn ℂ (extMap F) {w : ℂ | 1 < ‖w‖} := fun w hw =>
    (hasDerivAt_extMap hF hw).differentiableAt.differentiableWithinAt
  have han : AnalyticAt ℂ (extMap F) w₀ := hdiff.analyticAt (hopen1.mem_nhds hw₀')
  rcases han.eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h.and (hopen1.mem_nhds hw₀'))
    have hd : dist (w₀ + ((ε / 2 : ℝ) : ℂ)) w₀ < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    obtain ⟨h1, h2⟩ := hball hd
    have := hinj h2 hw₀' h1
    rw [add_eq_left, Complex.ofReal_eq_zero] at this
    linarith
  · exact h (Filter.image_mem_map (hopen.mem_nhds hw₀))

theorem closure_extMap_image_subset (hF : DifferentiableOn ℂ F (ball 0 1)) {M R : ℝ}
    (hM : ∀ u ∈ closedBall (0:ℂ) (1/2), ‖F u‖ ≤ M ∧ ‖deriv F u‖ ≤ M) (hR2 : 2 ≤ R) :
    closure (extMap F '' {w | R < ‖w‖}) ⊆ extMap F '' {w | R ≤ ‖w‖} := by
  intro z hz
  have hK : IsCompact ({w : ℂ | R ≤ ‖w‖} ∩ closedBall 0 (‖z‖ + 1 + M + R)) :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  have hcont : ContinuousOn (extMap F) ({w : ℂ | R ≤ ‖w‖} ∩ closedBall 0 (‖z‖ + 1 + M + R)) :=
    fun w hw => by
      have hw1 : R ≤ ‖w‖ := hw.1
      exact (hasDerivAt_extMap hF (by linarith)).continuousAt.continuousWithinAt
  have hKc := (hK.image_of_continuousOn hcont).isClosed
  have hzK : z ∈ closure (extMap F '' ({w : ℂ | R ≤ ‖w‖} ∩ closedBall 0 (‖z‖ + 1 + M + R))) := by
    rw [_root_.mem_closure_iff] at hz ⊢
    intro o ho hzo
    obtain ⟨ζ, ⟨hζo, hζb⟩, w, hw, rfl⟩ :=
      hz (o ∩ ball z 1) (ho.inter isOpen_ball) ⟨hzo, mem_ball_self one_pos⟩
    have hw' : R < ‖w‖ := hw
    refine ⟨extMap F w, hζo, w, ⟨hw'.le, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    have h1 := norm_extMap_sub_le hM (by linarith : 2 ≤ ‖w‖)
    have h2 : ‖extMap F w - z‖ < 1 := by rw [← dist_eq_norm]; exact hζb
    have h3 : ‖w‖ ≤ ‖extMap F w‖ + ‖extMap F w - w‖ := by
      calc ‖w‖ = ‖extMap F w - (extMap F w - w)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
    have h4 : ‖extMap F w‖ ≤ ‖z‖ + ‖extMap F w - z‖ := by
      calc ‖extMap F w‖ = ‖z + (extMap F w - z)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
    linarith
  rw [hKc.closure_eq] at hzK
  obtain ⟨w, hw, rfl⟩ := hzK
  exact ⟨w, hw.1, rfl⟩

/-- For a large radius `R`, the image of `1 < |w| < R` lies in the star region
`{s · G (R e^{it}) : 0 ≤ s ≤ 1}`. -/
theorem extMap_mem_star (hF : DifferentiableOn ℂ F (ball 0 1))
    (hinj : InjOn (extMap F) {w | 1 < ‖w‖}) {M R : ℝ}
    (hM : ∀ u ∈ closedBall (0:ℂ) (1/2), ‖F u‖ ≤ M ∧ ‖deriv F u‖ ≤ M)
    (hR2 : 2 ≤ R) (hRM : 4 * M ≤ R) {w : ℂ} (hw1 : 1 < ‖w‖) (hwR : ‖w‖ < R) :
    extMap F w ∈ starMap F R '' (Icc 0 1 ×ℂ Icc 0 (2 * π)) := by
  have hR : 1 < R := by linarith
  have hR0 : 0 < R := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self (by norm_num))).1
  have hθ := strictMono_bθ hM hR2 hRM hF
  have hθc := continuous_bθ hM hR2 hRM hF
  have hlift := bdry_eq_lift (F := F) hR0
  have hb0 := bdry_ne_zero hM hR2 hRM
  -- every point is in the star region or on a ray beyond the curve
  have hSW : ∀ z, z ∈ starMap F R '' (Icc 0 1 ×ℂ Icc 0 (2 * π)) ∨
      z ∈ (fun p : ℝ × ℝ => (p.1 : ℂ) * bdry F R p.2) '' (Ioi 1 ×ˢ univ) := by
    intro z
    by_cases hz : z = 0
    · left
      have := mem_starMap_image (F := F) (R := R) (s := 0) (t := 0) ⟨le_rfl, zero_le_one⟩
        ⟨le_rfl, Real.two_pi_pos.le⟩
      rw [hz]
      simpa using this
    obtain ⟨t, ht, s, hs, rfl⟩ := lift_dir_surj hθc (bθ_add_two_pi F R) hlift hb0 hz
    by_cases hs1 : s ≤ 1
    · exact Or.inl (mem_starMap_image ⟨hs.le, hs1⟩ ht)
    · exact Or.inr ⟨(s, t), ⟨lt_of_not_ge hs1, mem_univ _⟩, rfl⟩
  have hWU : (fun p : ℝ × ℝ => (p.1 : ℂ) * bdry F R p.2) '' (Ioi 1 ×ˢ univ) ⊆
      extMap F '' {w | R < ‖w‖} := by
    have hcl := closure_extMap_image_subset hF hM hR2
    refine IsPreconnected.subset_left_of_subset_union (isOpen_extMap_image hF hinj hR.le)
      isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.2 subset_closure) ?_ ?_ ?_
    · intro z hz
      by_cases hzc : z ∈ closure (extMap F '' {w | R < ‖w‖})
      · left
        obtain ⟨w', hw', rfl⟩ := hcl hzc
        have hw'' : R ≤ ‖w'‖ := hw'
        rcases hw''.lt_or_eq with h | h
        · exact ⟨w', h, rfl⟩
        · exfalso
          have hpol : w' = pol R (arg w') := by
            rw [pol, ex_one, h, norm_mul_exp_arg_mul_I]
          obtain ⟨⟨s, t'⟩, ⟨hs, -⟩, hst⟩ := hz
          refine lift_dir_inj hθ (bθ_add_two_pi F R) (bdry_add_two_pi F R) hlift hb0 hs t' (arg w') ?_
          have hbw : bdry F R (arg w') = extMap F w' := by
            show extMap F (pol R (arg w')) = extMap F w'
            rw [← hpol]
          rw [hbw]
          exact hst
      · exact Or.inr hzc
    · refine ⟨extMap F ((R + 2 * M + 1 : ℝ) : ℂ), ?_, ⟨((R + 2 * M + 1 : ℝ) : ℂ), ?_, rfl⟩⟩
      · rcases hSW (extMap F ((R + 2 * M + 1 : ℝ) : ℂ)) with h | h
        · exfalso
          obtain ⟨z, hz, hzC⟩ := h
          have hz1 := (Complex.mem_reProdIm.1 hz).1
          have e1 : ‖starMap F R z‖ ≤ R + M := by
            rw [starMap, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz1.1]
            have h1 := norm_extMap_sub_le hM (w := pol R z.im) (by rw [norm_pol hR0.le]; exact hR2)
            have h2 : ‖bdry F R z.im‖ ≤ R + M := by
              calc ‖bdry F R z.im‖ = ‖pol R z.im + (extMap F (pol R z.im) - pol R z.im)‖ := by
                    rw [bdry]; congr 1; ring
              _ ≤ ‖pol R z.im‖ + ‖extMap F (pol R z.im) - pol R z.im‖ := norm_add_le _ _
              _ ≤ R + M := by rw [norm_pol hR0.le]; linarith
            calc z.re * ‖bdry F R z.im‖ ≤ 1 * (R + M) :=
                  mul_le_mul hz1.2 h2 (norm_nonneg _) zero_le_one
            _ = R + M := one_mul _
          have hC : ‖(((R + 2 * M + 1 : ℝ)) : ℂ)‖ = R + 2 * M + 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          have e2 := norm_extMap_sub_le hM (w := (((R + 2 * M + 1 : ℝ)) : ℂ)) (by rw [hC]; linarith)
          have e3 : ‖(((R + 2 * M + 1 : ℝ)) : ℂ)‖ ≤ ‖extMap F (((R + 2 * M + 1 : ℝ)) : ℂ)‖ +
              ‖extMap F (((R + 2 * M + 1 : ℝ)) : ℂ) - (((R + 2 * M + 1 : ℝ)) : ℂ)‖ := by
            calc ‖(((R + 2 * M + 1 : ℝ)) : ℂ)‖ = ‖extMap F (((R + 2 * M + 1 : ℝ)) : ℂ) -
                (extMap F (((R + 2 * M + 1 : ℝ)) : ℂ) - (((R + 2 * M + 1 : ℝ)) : ℂ))‖ := by
                  congr 1; ring
            _ ≤ _ := norm_sub_le _ _
          rw [hzC] at e1
          rw [hC] at e3
          linarith
        · exact h
      · show R < ‖(((R + 2 * M + 1 : ℝ)) : ℂ)‖
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
    · exact (isPreconnected_Ioi.prod isPreconnected_univ).image _
        ((continuous_ofReal.comp continuous_fst).mul
          ((continuous_bdry hF hR).comp continuous_snd)).continuousOn
  rcases hSW (extMap F w) with h | h
  · exact h
  · exfalso
    obtain ⟨w', hw', he⟩ := hWU h
    have hw'' : R < ‖w'‖ := hw'
    have := hinj (show 1 < ‖w'‖ by linarith) hw1 he
    rw [this] at hw''
    linarith

/-! ## 11. The area of the star region -/

theorem det_starMap (a b : ℂ) (x : ℝ) : (reImCLM a (x * b)).det = x * (conj a * b).im := by
  rw [det_reImCLM, mul_left_comm, Complex.im_ofReal_mul]

theorem hasSum_IR_aG (hF : DifferentiableOn ℂ F (ball 0 1)) {R : ℝ} (hR : 1 < R) (t : ℝ) :
    HasSum (fun m => I * R * aG F R m * ex (freq m) t) (I * R * dA F R t) := by
  unfold dA
  convert (hasSum_aG hF hR t).mul_left (I * (R : ℂ)) using 1
  funext m; ring

/-- The area of the star region of a curve with positive density. -/
theorem star_area_le (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0) {R : ℝ} (hR : 1 < R)
    (hpos : ∀ t, 0 ≤ starDens F R t) (N : ℕ) :
    volume (starMap F R '' (Icc 0 1 ×ℂ Icc 0 (2 * π))) ≤
      ENNReal.ofReal (π * (R ^ 2 - ∑ n ∈ Finset.range N,
        ((n:ℝ) + 1) * ‖coeff F (n + 1)‖ ^ 2 * (R⁻¹) ^ (2 * (n + 1)))) := by
  have hbox : MeasurableSet (Icc (0:ℝ) 1 ×ℂ Icc 0 (2 * π)) :=
    measurableSet_reProdIm measurableSet_Icc measurableSet_Icc
  have hD : ∀ z ∈ Icc (0:ℝ) 1 ×ℂ Icc 0 (2 * π), HasFDerivWithinAt (starMap F R)
      (reImCLM (bdry F R z.im) (z.re * (I * R * dA F R z.im))) (Icc (0:ℝ) 1 ×ℂ Icc 0 (2 * π)) z :=
    fun z _ => (hasFDerivAt_reMulIm (hasDerivAt_bdry hF hR z.im)).hasFDerivWithinAt
  refine (addHaar_image_le_lintegral_abs_det_fderiv volume hbox hD).trans ?_
  have hdet : ∀ z ∈ Icc (0:ℝ) 1 ×ℂ Icc 0 (2 * π),
      ENNReal.ofReal |(reImCLM (bdry F R z.im) (z.re * (I * R * dA F R z.im))).det| =
        ENNReal.ofReal (z.re * starDens F R z.im) := fun z hz => by
    have hz0 : 0 ≤ z.re := ((Complex.mem_reProdIm.1 hz).1).1
    rw [det_starMap]
    show ENNReal.ofReal |z.re * starDens F R z.im| = _
    rw [abs_of_nonneg (mul_nonneg hz0 (hpos _))]
  rw [setLIntegral_congr_fun hbox hdet]
  have hcd := continuous_starDens hF hR
  have hmeas : Measurable fun z : ℂ => ENNReal.ofReal (z.re * starDens F R z.im) :=
    ENNReal.measurable_ofReal.comp (Complex.measurable_re.mul (hcd.measurable.comp Complex.measurable_im))
  rw [lintegral_reProdIm hmeas]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  have hJ0 : 0 ≤ ∫ t in (0:ℝ)..2 * π, starDens F R t :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun t _ => hpos t
  have hin : ∀ x ∈ Icc (0:ℝ) 1, ∫⁻ y in Icc 0 (2 * π), ENNReal.ofReal (x * starDens F R y) =
      ENNReal.ofReal (x * ∫ t in (0:ℝ)..2 * π, starDens F R t) := by
    intro x hx
    rw [← ofReal_integral_eq_lintegral_ofReal ((hcd.const_mul x).integrableOn_Icc)
      (ae_of_all _ fun y => mul_nonneg hx.1 (hpos y)), integral_const_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [setLIntegral_congr_fun measurableSet_Icc hin]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((continuous_mul_const (∫ t in (0:ℝ)..2 * π, starDens F R t)).integrableOn_Icc)
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => mul_nonneg hx.1 hJ0)),
    integral_mul_const, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_id]
  apply ENNReal.ofReal_le_ofReal
  have hsc : Summable fun m => ‖I * R * aG F R m‖ :=
    ((summable_aG hF hR).mul_left (‖I * (R : ℂ)‖)).congr fun m => (norm_mul _ _).symm
  have hT : ∀ t, starDens F R t = (conj (∑' m, cG F R m * ex (freq m) t) *
      ∑' m, I * R * aG F R m * ex (freq m) t).im := by
    intro t
    rw [starDens, bdry, ← (hasSum_cG hF hF0 hR t).tsum_eq, ← (hasSum_IR_aG hF hR t).tsum_eq]
  simp only [hT]
  rw [integral_im_conj_mul_tsum freq_injective (summable_cG hF hR) hsc]
  have h := im_tsum_cG_aG_le hF hR N
  have hpi : 0 < π := Real.pi_pos
  nlinarith

/-! ## 12. The area theorem -/

/-- Partial sums of the area theorem for `F (0) = 0`, at radius `r > 1`. -/
theorem area_sum_le_sq (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0)
    (hinj : InjOn (extMap F) {w | 1 < ‖w‖}) (N : ℕ) {r : ℝ} (hr : 1 < r) :
    ∑ n ∈ Finset.range N, ((n:ℝ) + 1) * ‖coeff F (n + 1)‖ ^ 2 * (r⁻¹) ^ (2 * (n + 1)) ≤ r ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := exists_bound hF
  set R := max (max 2 (4 * M)) (r + 1) with hRdef
  have hR2 : 2 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRM : 4 * M ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hrR : r < R := by linarith [le_max_right (max 2 (4 * M)) (r + 1)]
  have hR : 1 < R := by linarith
  have hA := annulus_area_ge hF hinj hr hrR N
  have hsub : annMap F '' (Ioo r R ×ℂ Ioo 0 (2 * π)) ⊆ starMap F R '' (Icc 0 1 ×ℂ Icc 0 (2 * π)) := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' := (Complex.mem_reProdIm.1 hz).1
    have hn : ‖pol z.re z.im‖ = z.re := norm_pol (by linarith [hz'.1]) _
    exact extMap_mem_star hF hinj hM hR2 hRM (by rw [hn]; linarith [hz'.1]) (by rw [hn]; exact hz'.2)
  have hS := star_area_le hF hF0 hR (fun t => (starDens_pos hM hR2 hRM t).le) N
  have hle := hA.trans ((measure_mono hsub).trans hS)
  have hpi : 0 < π := Real.pi_pos
  have hr0 : 0 < r := by linarith
  have hterm : ∀ n ∈ Finset.range N, 0 ≤ ((n:ℝ) + 1) * ‖coeff F (n + 1)‖ ^ 2 *
      ((r⁻¹) ^ (2 * (n + 1)) - (R⁻¹) ^ (2 * (n + 1))) := fun n _ => by
    have : (R⁻¹) ^ (2 * (n + 1)) ≤ (r⁻¹) ^ (2 * (n + 1)) :=
      pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (inv_anti₀ hr0 hrR.le) _
    have := sub_nonneg.2 this
    positivity
  have hpos : 0 < annSum F N r R := by
    unfold annSum
    have h1 : 0 < π * (R ^ 2 - r ^ 2) := mul_pos hpi (by nlinarith)
    have h2 := mul_nonneg hpi.le (Finset.sum_nonneg hterm)
    linarith
  rcases (ENNReal.ofReal_le_ofReal_iff'.1 hle) with h | h
  · unfold annSum at h
    simp only [mul_sub, Finset.sum_sub_distrib] at h
    nlinarith
  · linarith

/-- Partial sums of the area theorem for `F (0) = 0`. -/
theorem area_sum_le_one (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0)
    (hinj : InjOn (extMap F) {w | 1 < ‖w‖}) (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n:ℝ) + 1) * ‖coeff F (n + 1)‖ ^ 2 ≤ 1 := by
  have hc : ContinuousAt (fun r : ℝ => ∑ n ∈ Finset.range N,
      ((n:ℝ) + 1) * ‖coeff F (n + 1)‖ ^ 2 * (r⁻¹) ^ (2 * (n + 1))) 1 := by
    have : ContinuousAt (fun r : ℝ => r⁻¹) 1 := continuousAt_inv₀ one_ne_zero
    exact tendsto_finset_sum _ fun n _ => continuousAt_const.mul (this.pow _)
  have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  have h2 : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 1) (𝓝 (1 ^ 2)) :=
    ((continuous_pow 2).tendsto 1).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto h1 h2
    (eventually_nhdsWithin_of_forall fun r hr => area_sum_le_sq hF hF0 hinj N hr)
  simpa using this

/-- **Grönwall's area theorem.** If `F` is holomorphic on the unit disc and
`w ↦ w + F (1/w)` is injective on `|w| > 1`, then the Taylor coefficients `b n` of `F` at `0`
satisfy `∑ n |b n|² ≤ 1`. -/
theorem area_theorem {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hinj : InjOn (fun w : ℂ => w + F w⁻¹) {w | 1 < ‖w‖}) :
    Summable (fun n : ℕ => (n : ℝ) * ‖iteratedDeriv n F 0 / n.factorial‖ ^ 2) ∧
      ∑' n : ℕ, (n : ℝ) * ‖iteratedDeriv n F 0 / n.factorial‖ ^ 2 ≤ 1 := by
  set F₁ : ℂ → ℂ := fun u => F u - F 0 with hF₁
  have hF₁d : DifferentiableOn ℂ F₁ (ball 0 1) := hF.sub_const _
  have hF₁0 : F₁ 0 = 0 := sub_self _
  have hinj₁ : InjOn (extMap F₁) {w | 1 < ‖w‖} := fun a ha b hb hab => by
    apply hinj ha hb
    simp only [extMap, hF₁] at hab
    linear_combination hab
  have hderiv : deriv F₁ = deriv F := funext fun x => deriv_sub_const _
  have hcoeff : ∀ n : ℕ, coeff F₁ (n + 1) = coeff F (n + 1) := fun n => by
    simp only [coeff, iteratedDeriv_succ', hderiv]
  have hsum : ∀ N, ∑ n ∈ Finset.range N, (n : ℝ) * ‖iteratedDeriv n F 0 / n.factorial‖ ^ 2 ≤ 1 := by
    intro N
    cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_range_succ']
      have h := area_sum_le_one hF₁d hF₁0 hinj₁ N
      simp only [hcoeff] at h
      simp only [coeff] at h
      push_cast
      simpa using h
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) * ‖iteratedDeriv n F 0 / n.factorial‖ ^ 2 := fun n => by positivity
  exact ⟨summable_of_sum_range_le hnn hsum, Real.tsum_le_of_sum_range_le hnn hsum⟩

end FixedSep.Area

end Area
