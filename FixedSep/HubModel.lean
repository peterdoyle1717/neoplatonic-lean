import FixedSep.SeamLoad

/-!
# E4 packet 6a: the hub model on the lattice

The model of the E4-rest plan's packet 6 on the bare lattice, with no net: the map `P u = (latZ u)⁻¹` (the model
`1 / σ` at the hub, `σ = z`) with `q u = -log ‖latZ u‖`. For a vertex `v` and a unit step `k`, the corners
`v, v + uₖ, v + uₖ₊₁` of a lattice face have squared norms `A, B, C`.

* `corner_face_eq`: from any corner, a lattice face is `v, v + uₖ, v + uₖ₊₁`;
* (M1) `norm_inv_sub_inv_latZ`: a unit edge avoiding `0` has model chord `exp (q a + q b)`; so the model chord angles
  are the product-length angles of `q` (`chordAngle_inv_eq_rowAngle`) and the triangle angles of the side lengths
  `‖a‖, ‖b‖, ‖c‖` (`chordAngle_inv_eq_triAngle`, `chordAngle_inv_sector`);
* the identities `quad_three_mul` (`3BC − (B + C − A)² = (A − 1)(B + C − 1)`), `quad_add_one`
  (`B + C − A + 1 = ‖b + c − a‖²`), `im_quad` (`Im (ω b c̄) = (√3/6)(A + B + C − 2)`), `quad_opp_sum` and `quad_opp`;
* (M2) `triAngle_model_bounds`, `modelAngle_bounds`: a model angle at a corner of a face avoiding `0` lies in
  `[π/6, 2π/3]`, has sine at least `1/2`, is at most `π/2` unless `b + c − a = 0`, and is `π/6` at a unit corner;
* (M3) `modelAngle_opp`: the two model angles opposite an edge whose faces avoid `0` sum to `2π/3`; `modelAngle_pin`:
  at a unit vertex the model angles of its four faces avoiding `0` sum to `2π/3`;
* `ccw_inv`: the model's triangles at a vertex are positively oriented in every sector avoiding `0`;
* (M4) `chordExcess_inv`: the model's chord star is flat at every vertex other than `0` and the six unit vertices.
-/

set_option autoImplicit false

namespace FixedSep.HubModel

noncomputable section

open FixedSep Complex Fin.NatCast Seam LatChart LatDev SeamLoad
open scoped Real

/-! ## Lattice facts -/

/-- A nonzero lattice point has squared norm at least `1`. -/
theorem one_le_normSq_latZ {u : ℤ × ℤ} (hu : u ≠ 0) : 1 ≤ ‖latZ u‖ ^ 2 := by
  obtain ⟨a, b⟩ := u
  have h : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hc
    exact hu (Prod.ext (not_not.1 (not_or.1 hc).1) (not_not.1 (not_or.1 hc).2))
  have hq : (1 : ℤ) ≤ a ^ 2 + a * b + b ^ 2 := by
    rcases h with h | h <;> rcases lt_or_gt_of_ne h with h | h <;>
      nlinarith [sq_nonneg (2 * b + a), sq_nonneg (2 * a + b), mul_self_nonneg (a + 1),
        mul_self_nonneg (a - 1), mul_self_nonneg (b + 1), mul_self_nonneg (b - 1)]
  rw [show latZ (a, b) = latPt a b from rfl, norm_latPt_sq]
  exact_mod_cast hq

theorem one_le_norm_latZ {u : ℤ × ℤ} (hu : u ≠ 0) : 1 ≤ ‖latZ u‖ := by
  nlinarith [norm_nonneg (latZ u), one_le_normSq_latZ hu]

theorem latZ_ne_zero {u : ℤ × ℤ} (hu : u ≠ 0) : latZ u ≠ 0 :=
  norm_pos_iff.1 (norm_latZ_pos hu)

/-- The squared norm of a lattice point in coordinates. -/
theorem normSq_latZ (u : ℤ × ℤ) : ‖latZ u‖ ^ 2 = (u.1 : ℝ) ^ 2 + u.1 * u.2 + u.2 ^ 2 :=
  norm_latPt_sq u.1 u.2

theorem norm_latZ_ustep (k : Fin 6) : ‖latZ (ustep k)‖ = 1 := by
  rw [latZ_ustep, norm_ω_pow]

theorem ustep_ne_zero (k : Fin 6) : ustep k ≠ 0 := by
  fin_cases k <;> decide

/-- From any corner, the corners of a lattice face are a vertex and its neighbours along two consecutive unit
steps. -/
theorem corner_face_eq {F : LatFace} (hF : IsLatFace F) (j : Fin 3) :
    ∃ k : Fin 6, corner F (j + 1) = corner F j + ustep k ∧ corner F (j + 2) = corner F j + ustep (k + 1) := by
  obtain ⟨p, r, rfl | rfl⟩ := hF <;> fin_cases j
  · exact ⟨0, by simp [upFace, ustep], by simp [upFace, ustep]⟩
  · exact ⟨2, by simp [upFace, ustep], by simp [upFace, ustep]⟩
  · exact ⟨4, by simp [upFace, ustep], by simp [upFace, ustep]⟩
  · exact ⟨1, by simp [downFace, ustep], by simp [downFace, ustep]⟩
  · exact ⟨3, by simp [downFace, ustep], by simp [downFace, ustep]⟩
  · exact ⟨5, by simp [downFace, ustep], by simp [downFace, ustep]⟩

/-- The third corner of a sector is the second turned by `ω` about the first. -/
theorem latZ_sector_rot (v : ℤ × ℤ) (k : Fin 6) :
    latZ (v + ustep (k + 1)) - latZ v = ω * (latZ (v + ustep k) - latZ v) := by
  rw [latZ_add, latZ_add, latZ_ustep_succ, latZ_ustep, add_sub_cancel_left, add_sub_cancel_left, pow_succ']

theorem norm_latZ_corner_sub {F : LatFace} (hF : IsLatFace F) (j : Fin 3) :
    ‖latZ (corner F (j + 1)) - latZ (corner F j)‖ = 1 := by
  obtain ⟨k, hk, -⟩ := corner_face_eq hF j
  rw [hk, latZ_add, add_sub_cancel_left, norm_latZ_ustep]

/-! ## (M1): model chords and angles -/

/-- (M1): a unit lattice edge avoiding `0` has model chord `exp (q a + q b)`, `q = -log ‖z‖`. -/
theorem norm_inv_sub_inv_latZ {u v : ℤ × ℤ} (hu : u ≠ 0) (hv : v ≠ 0) (h : ‖latZ u - latZ v‖ = 1) :
    ‖(latZ u)⁻¹ - (latZ v)⁻¹‖ = Real.exp (-Real.log ‖latZ u‖ + -Real.log ‖latZ v‖) := by
  rw [inv_sub_inv (latZ_ne_zero hu) (latZ_ne_zero hv), norm_div, norm_mul, norm_sub_rev (latZ v), h,
    Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (norm_latZ_pos hu), Real.exp_log (norm_latZ_pos hv),
    one_div, mul_inv]

/-- (M1), the angles: on a lattice face avoiding `0`, the model's chord angles are the product-length angles of
`q = -log ‖z‖`. -/
theorem chordAngle_inv_eq_rowAngle {F : LatFace} (hF : IsLatFace F) (h0 : ∀ i, corner F i ≠ 0) (j : Fin 3) :
    chordAngle (fun u => (latZ u)⁻¹) F j = rowAngle (fun u => -Real.log ‖latZ u‖) F j := by
  have hs : ∀ i : Fin 3, ‖(latZ (corner F i))⁻¹ - (latZ (corner F (i + 1)))⁻¹‖ =
      1 * Real.exp (-Real.log ‖latZ (corner F i)‖ + -Real.log ‖latZ (corner F (i + 1))‖) := by
    intro i
    rw [one_mul]
    exact norm_inv_sub_inv_latZ (h0 i) (h0 (i + 1)) (by rw [norm_sub_rev]; exact norm_latZ_corner_sub hF i)
  exact chordAngle_eq_rowAngle_of_sides _ _ one_pos F (hs 0) (hs 1) (hs 2) j

theorem norm_inv_sub_inv_corner {F : LatFace} (hF : IsLatFace F) {i : Fin 3} (ha : corner F i ≠ 0)
    (hb : corner F (i + 1) ≠ 0) :
    ‖(latZ (corner F i))⁻¹ - (latZ (corner F (i + 1)))⁻¹‖ =
      (‖latZ (corner F i)‖ * ‖latZ (corner F (i + 1))‖)⁻¹ := by
  rw [inv_sub_inv (latZ_ne_zero ha) (latZ_ne_zero hb), norm_div, norm_mul, norm_latZ_corner_sub hF i, one_div]

/-- (M1), the triangle form: the model angle at corner `j` of a lattice face avoiding `0` is the angle opposite
`‖a‖` in a triangle with sides `‖a‖, ‖b‖, ‖c‖`, for the corners `a, b, c` from `j`. -/
theorem chordAngle_inv_eq_triAngle {F : LatFace} (hF : IsLatFace F) {j : Fin 3} (h0 : corner F j ≠ 0)
    (h1 : corner F (j + 1) ≠ 0) (h2 : corner F (j + 2) ≠ 0) :
    chordAngle (fun u => (latZ u)⁻¹) F j =
      triAngle ‖latZ (corner F j)‖ ‖latZ (corner F (j + 1))‖ ‖latZ (corner F (j + 2))‖ := by
  have e1 := norm_inv_sub_inv_corner hF (i := j + 1) h1 (by rwa [fin3_add_one_add_one])
  have e2 := norm_inv_sub_inv_corner hF (i := j + 2) h2 (by rwa [fin3_add_two_add_one])
  have e3 := norm_inv_sub_inv_corner hF h0 h1
  rw [fin3_add_one_add_one] at e1
  rw [fin3_add_two_add_one] at e2
  have ha := norm_latZ_pos h0
  have hb := norm_latZ_pos h1
  have hc := norm_latZ_pos h2
  simp only [chordAngle]
  rw [e1, e2, e3]
  set a := ‖latZ (corner F j)‖
  set b := ‖latZ (corner F (j + 1))‖
  set c := ‖latZ (corner F (j + 2))‖
  have ha' := ha.ne'
  have hb' := hb.ne'
  have hc' := hc.ne'
  rw [show (b * c)⁻¹ = (a * b * c)⁻¹ * a by field_simp, show (c * a)⁻¹ = (a * b * c)⁻¹ * b by field_simp,
    show (a * b)⁻¹ = (a * b * c)⁻¹ * c by field_simp, triAngle_smul (inv_pos.2 (mul_pos (mul_pos ha hb) hc))]

/-- The model angle in sector `k` at `v`, for `v, v + uₖ, v + uₖ₊₁ ≠ 0`. -/
theorem chordAngle_inv_sector {v : ℤ × ℤ} {k : Fin 6} (h0 : v ≠ 0) (h1 : v + ustep k ≠ 0)
    (h2 : v + ustep (k + 1) ≠ 0) :
    chordAngle (fun u => (latZ u)⁻¹) (sector v k).1 (sector v k).2 =
      triAngle ‖latZ v‖ ‖latZ (v + ustep k)‖ ‖latZ (v + ustep (k + 1))‖ := by
  obtain ⟨e0, e1, e2⟩ := corner_sector v k
  rw [chordAngle_inv_eq_triAngle (isLatFace_sector v k) (by rwa [e0]) (by rwa [e1]) (by rwa [e2]), e0, e1, e2]

/-! ## The face identities -/

/-- `3BC − (B + C − A)² = (A − 1)(B + C − 1)`. -/
theorem quad_three_mul (v : ℤ × ℤ) (k : Fin 6) :
    3 * (‖latZ (v + ustep k)‖ ^ 2 * ‖latZ (v + ustep (k + 1))‖ ^ 2) -
        (‖latZ (v + ustep k)‖ ^ 2 + ‖latZ (v + ustep (k + 1))‖ ^ 2 - ‖latZ v‖ ^ 2) ^ 2 =
      (‖latZ v‖ ^ 2 - 1) * (‖latZ (v + ustep k)‖ ^ 2 + ‖latZ (v + ustep (k + 1))‖ ^ 2 - 1) := by
  simp only [normSq_latZ, Prod.fst_add, Prod.snd_add, Int.cast_add]
  obtain ⟨m, n⟩ := v
  fin_cases k <;> simp [ustep] <;> ring

/-- `B + C − A + 1 = ‖b + c − a‖²`. -/
theorem quad_add_one (v : ℤ × ℤ) (k : Fin 6) :
    ‖latZ (v + ustep k)‖ ^ 2 + ‖latZ (v + ustep (k + 1))‖ ^ 2 - ‖latZ v‖ ^ 2 + 1 =
      ‖latZ (v + ustep k + (v + ustep (k + 1)) - v)‖ ^ 2 := by
  simp only [normSq_latZ, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Int.cast_add, Int.cast_sub]
  obtain ⟨m, n⟩ := v
  fin_cases k <;> simp [ustep] <;> ring

theorem im_ω_mul_latZ_mul_conj (b c : ℤ × ℤ) :
    (ω * latZ b * (starRingEnd ℂ) (latZ c)).im = √3 / 2 * (b.1 * c.1 + b.2 * c.2 + b.2 * c.1) := by
  simp only [latZ, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, latPt_re, latPt_im, ω_re,
    ω_im]
  linear_combination (√3 * b.2 * c.2 / 8) * sqrt3_mul_self

/-- `Im (ω b c̄) = (√3/6)(A + B + C − 2)`. -/
theorem im_quad (v : ℤ × ℤ) (k : Fin 6) :
    (ω * latZ (v + ustep k) * (starRingEnd ℂ) (latZ (v + ustep (k + 1)))).im =
      √3 / 6 * (‖latZ v‖ ^ 2 + ‖latZ (v + ustep k)‖ ^ 2 + ‖latZ (v + ustep (k + 1))‖ ^ 2 - 2) := by
  rw [im_ω_mul_latZ_mul_conj]
  simp only [normSq_latZ, Prod.fst_add, Prod.snd_add, Int.cast_add]
  obtain ⟨m, n⟩ := v
  fin_cases k <;> simp [ustep] <;> ring

/-- The two far corners of the faces on the edge from `u` to `u + uₙ`: `W + W' = U + V + 1`. -/
theorem quad_opp_sum (u : ℤ × ℤ) (n : Fin 6) :
    ‖latZ (u + ustep (n + 1))‖ ^ 2 + ‖latZ (u + ustep (n + 5))‖ ^ 2 =
      ‖latZ u‖ ^ 2 + ‖latZ (u + ustep n)‖ ^ 2 + 1 := by
  simp only [normSq_latZ, Prod.fst_add, Prod.snd_add, Int.cast_add]
  obtain ⟨a, b⟩ := u
  fin_cases n <;> simp [ustep] <;> ring

/-- With `x = U + V − W` and `y = U + V − W'`: `x² + xy + y² = 3UV`. -/
theorem quad_opp (u : ℤ × ℤ) (n : Fin 6) :
    (‖latZ u‖ ^ 2 + ‖latZ (u + ustep n)‖ ^ 2 - ‖latZ (u + ustep (n + 1))‖ ^ 2) ^ 2 +
        (‖latZ u‖ ^ 2 + ‖latZ (u + ustep n)‖ ^ 2 - ‖latZ (u + ustep (n + 1))‖ ^ 2) *
          (‖latZ u‖ ^ 2 + ‖latZ (u + ustep n)‖ ^ 2 - ‖latZ (u + ustep (n + 5))‖ ^ 2) +
        (‖latZ u‖ ^ 2 + ‖latZ (u + ustep n)‖ ^ 2 - ‖latZ (u + ustep (n + 5))‖ ^ 2) ^ 2 =
      3 * (‖latZ u‖ ^ 2 * ‖latZ (u + ustep n)‖ ^ 2) := by
  simp only [normSq_latZ, Prod.fst_add, Prod.snd_add, Int.cast_add]
  obtain ⟨a, b⟩ := u
  fin_cases n <;> simp [ustep] <;> ring

/-! ## (M2): the model angles -/

theorem arccos_sqrt3_half : Real.arccos (√3 / 2) = π / 6 := by
  rw [← Real.cos_pi_div_six, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

theorem arccos_neg_half : Real.arccos (-(1 / 2)) = 2 * π / 3 := by
  rw [Real.arccos_neg, ← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  ring

/-- (M2), at a vertex: the model angle at `v` in its sector `k`, for `v, v + uₖ, v + uₖ₊₁ ≠ 0`. -/
theorem triAngle_model_bounds {v : ℤ × ℤ} {k : Fin 6} (h0 : v ≠ 0) (h1 : v + ustep k ≠ 0)
    (h2 : v + ustep (k + 1) ≠ 0) :
    π / 6 ≤ triAngle ‖latZ v‖ ‖latZ (v + ustep k)‖ ‖latZ (v + ustep (k + 1))‖ ∧
      triAngle ‖latZ v‖ ‖latZ (v + ustep k)‖ ‖latZ (v + ustep (k + 1))‖ ≤ 2 * π / 3 ∧
      1 / 2 ≤ Real.sin (triAngle ‖latZ v‖ ‖latZ (v + ustep k)‖ ‖latZ (v + ustep (k + 1))‖) ∧
      (v + ustep k + (v + ustep (k + 1)) - v ≠ 0 →
        triAngle ‖latZ v‖ ‖latZ (v + ustep k)‖ ‖latZ (v + ustep (k + 1))‖ ≤ π / 2) ∧
      (‖latZ v‖ = 1 → triAngle ‖latZ v‖ ‖latZ (v + ustep k)‖ ‖latZ (v + ustep (k + 1))‖ = π / 6) := by
  have hI1 := quad_three_mul v k
  have hI2 := quad_add_one v k
  have hA := one_le_normSq_latZ h0
  have hB := one_le_normSq_latZ h1
  have hC := one_le_normSq_latZ h2
  have hb := one_le_norm_latZ h1
  have hc := one_le_norm_latZ h2
  have hd2 := sq_nonneg ‖latZ (v + ustep k + (v + ustep (k + 1)) - v)‖
  have hd : v + ustep k + (v + ustep (k + 1)) - v ≠ 0 →
      1 ≤ ‖latZ (v + ustep k + (v + ustep (k + 1)) - v)‖ ^ 2 := one_le_normSq_latZ
  set a := ‖latZ v‖ with ha_def
  set b := ‖latZ (v + ustep k)‖ with hb_def
  set c := ‖latZ (v + ustep (k + 1))‖ with hc_def
  set d := ‖latZ (v + ustep k + (v + ustep (k + 1)) - v)‖ with hd_def
  have hbc : 0 < 2 * b * c := by
    have := mul_pos (by linarith : (0 : ℝ) < b) (by linarith : (0 : ℝ) < c)
    linarith
  have hbc1 : 1 ≤ b * c := by nlinarith
  have s3 := sqrt3_pos
  have hsq : (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 ≤ (√3 * (b * c)) ^ 2 := by
    rw [mul_pow, sqrt3_sq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a ^ 2 - 1) (by linarith : (0 : ℝ) ≤ b ^ 2 + c ^ 2 - 1)]
  have hup := (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hx1 : (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) ≤ √3 / 2 := by
    rw [div_le_iff₀ hbc]
    linarith
  have hx2 : -(1 / 2) ≤ (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) := by
    rw [le_div_iff₀ hbc]
    linarith
  have tri : triAngle a b c = Real.arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)) := rfl
  rw [tri]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← arccos_sqrt3_half]
    exact Real.arccos_le_arccos hx1
  · rw [← arccos_neg_half]
    exact Real.arccos_le_arccos hx2
  · rw [Real.sin_arccos]
    have h34 : ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)) ^ 2 ≤ 3 / 4 := by
      have hs1 : 0 ≤ √3 / 2 - (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) := by linarith
      have hs2 : 0 ≤ √3 / 2 + (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) := by
        have : (1 : ℝ) ≤ √3 := by
          rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      nlinarith [mul_nonneg hs1 hs2, sqrt3_sq]
    calc (1 / 2 : ℝ) = √((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √(1 - ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)) ^ 2) := Real.sqrt_le_sqrt (by linarith)
  · intro hne
    apply Real.arccos_le_pi_div_two.2
    apply div_nonneg _ hbc.le
    linarith [hd hne]
  · intro ha1
    have hA1 : a ^ 2 = 1 := by rw [ha1]; norm_num
    rw [hA1] at hI1 ⊢
    have hs : b ^ 2 + c ^ 2 - 1 = √3 * (b * c) := by
      have e : (b ^ 2 + c ^ 2 - 1) ^ 2 = (√3 * (b * c)) ^ 2 := by
        rw [mul_pow, sqrt3_sq]
        linarith
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ b ^ 2 + c ^ 2 - 1), e, Real.sqrt_sq (by positivity)]
    rw [hs, show √3 * (b * c) / (2 * b * c) = √3 / 2 by field_simp, arccos_sqrt3_half]

/-- (M2): the model angle at corner `j` of a lattice face avoiding `0` lies in `[π/6, 2π/3]`, has sine at least
`1/2`, is at most `π/2` unless the corners `a, b, c` from `j` have `b + c − a = 0`, and is `π/6` at a unit
corner. -/
theorem modelAngle_bounds {F : LatFace} (hF : IsLatFace F) {j : Fin 3} (h0 : corner F j ≠ 0)
    (h1 : corner F (j + 1) ≠ 0) (h2 : corner F (j + 2) ≠ 0) :
    π / 6 ≤ chordAngle (fun u => (latZ u)⁻¹) F j ∧ chordAngle (fun u => (latZ u)⁻¹) F j ≤ 2 * π / 3 ∧
      1 / 2 ≤ Real.sin (chordAngle (fun u => (latZ u)⁻¹) F j) ∧
      (corner F (j + 1) + corner F (j + 2) - corner F j ≠ 0 → chordAngle (fun u => (latZ u)⁻¹) F j ≤ π / 2) ∧
      (‖latZ (corner F j)‖ = 1 → chordAngle (fun u => (latZ u)⁻¹) F j = π / 6) := by
  rw [chordAngle_inv_eq_triAngle hF h0 h1 h2]
  obtain ⟨k, hk1, hk2⟩ := corner_face_eq hF j
  rw [hk1] at h1 ⊢
  rw [hk2] at h2 ⊢
  exact triAngle_model_bounds h0 h1 h2

/-! ## (M3): opposite angles and pins -/

/-- Two angles in `[0, π/2]` with cosines `a, b`, `a² + ab + b² = 3/4`, sum to `2π/3`. -/
theorem arccos_add_arccos_of_quad {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 + a * b + b ^ 2 = 3 / 4) :
    Real.arccos a + Real.arccos b = 2 * π / 3 := by
  have ha1 : a ≤ 1 := by nlinarith [mul_nonneg ha hb, sq_nonneg b]
  have hb1 : b ≤ 1 := by nlinarith [mul_nonneg ha hb, sq_nonneg a]
  have s3 := sqrt3_pos
  have sa : Real.sin (Real.arccos a) = (a + 2 * b) * √3 / 3 := by
    rw [Real.sin_arccos, show 1 - a ^ 2 = ((a + 2 * b) * √3 / 3) ^ 2 by
      linear_combination (-4 / 3 : ℝ) * h - ((a + 2 * b) ^ 2 / 9) * sqrt3_sq]
    exact Real.sqrt_sq (by positivity)
  have sb : Real.sin (Real.arccos b) = (2 * a + b) * √3 / 3 := by
    rw [Real.sin_arccos, show 1 - b ^ 2 = ((2 * a + b) * √3 / 3) ^ 2 by
      linear_combination (-4 / 3 : ℝ) * h - ((2 * a + b) ^ 2 / 9) * sqrt3_sq]
    exact Real.sqrt_sq (by positivity)
  have hcos : Real.cos (Real.arccos a + Real.arccos b) = -(1 / 2) := by
    rw [Real.cos_add, Real.cos_arccos (by linarith) ha1, Real.cos_arccos (by linarith) hb1, sa, sb]
    linear_combination (-2 / 3 : ℝ) * h - ((a + 2 * b) * (2 * a + b) / 9) * sqrt3_sq
  have r0 : 0 ≤ Real.arccos a + Real.arccos b := add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)
  have r1 : Real.arccos a + Real.arccos b ≤ π := by
    have := Real.arccos_le_pi_div_two.2 ha
    have := Real.arccos_le_pi_div_two.2 hb
    linarith
  rw [← Real.arccos_cos r0 r1, hcos, arccos_neg_half]

/-- (M3): the two model angles opposite the edge from `u` to `u + uₙ`, in its faces `u, u + uₙ, u + uₙ₊₁`
(sector `n`, at the corner `u + uₙ₊₁`) and `u, u + uₙ₋₁, u + uₙ` (sector `n − 1`, at the corner `u + uₙ₋₁`), sum to
`2π/3` when the four vertices are not `0`. -/
theorem modelAngle_opp {u : ℤ × ℤ} {n : Fin 6} (h0 : u ≠ 0) (h1 : u + ustep n ≠ 0) (h2 : u + ustep (n + 1) ≠ 0)
    (h5 : u + ustep (n + 5) ≠ 0) :
    chordAngle (fun u => (latZ u)⁻¹) (sector u n).1 ((sector u n).2 + 2) +
      chordAngle (fun u => (latZ u)⁻¹) (sector u (n + 5)).1 ((sector u (n + 5)).2 + 1) = 2 * π / 3 := by
  obtain ⟨e0, e1, e2⟩ := corner_sector u n
  obtain ⟨f0, f1, f2⟩ := corner_sector u (n + 5)
  have h56 : ∀ m : Fin 6, m + 5 + 1 = m := by decide
  rw [h56] at f2
  rw [chordAngle_inv_eq_triAngle (isLatFace_sector u n) (by rwa [e2]) (by rwa [fin3_add_two_add_one, e0])
      (by rwa [fin3_add_two_add_two, e1]), fin3_add_two_add_one, fin3_add_two_add_two, e0, e1, e2,
    chordAngle_inv_eq_triAngle (isLatFace_sector u (n + 5)) (by rwa [f1]) (by rwa [fin3_add_one_add_one, f2])
      (by rwa [fin3_add_one_add_two, f0]), fin3_add_one_add_one, fin3_add_one_add_two, f0, f1, f2]
  have I5 := quad_opp_sum u n
  have I6 := quad_opp u n
  have hU := norm_latZ_pos h0
  have hV := norm_latZ_pos h1
  have hW := one_le_normSq_latZ h2
  have hW' := one_le_normSq_latZ h5
  set U := ‖latZ u‖
  set V := ‖latZ (u + ustep n)‖
  set W := ‖latZ (u + ustep (n + 1))‖
  set W' := ‖latZ (u + ustep (n + 5))‖
  have hD : 0 < 2 * U * V := by positivity
  unfold triAngle
  rw [show V ^ 2 + U ^ 2 - W' ^ 2 = U ^ 2 + V ^ 2 - W' ^ 2 by ring, show 2 * V * U = 2 * U * V by ring]
  apply arccos_add_arccos_of_quad (div_nonneg (by linarith) hD.le) (div_nonneg (by linarith) hD.le)
  rw [show ((U ^ 2 + V ^ 2 - W ^ 2) / (2 * U * V)) ^ 2 +
      (U ^ 2 + V ^ 2 - W ^ 2) / (2 * U * V) * ((U ^ 2 + V ^ 2 - W' ^ 2) / (2 * U * V)) +
      ((U ^ 2 + V ^ 2 - W' ^ 2) / (2 * U * V)) ^ 2 =
      ((U ^ 2 + V ^ 2 - W ^ 2) ^ 2 + (U ^ 2 + V ^ 2 - W ^ 2) * (U ^ 2 + V ^ 2 - W' ^ 2) +
        (U ^ 2 + V ^ 2 - W' ^ 2) ^ 2) / (2 * U * V) ^ 2 by ring, I6, div_eq_iff (by positivity)]
  ring

/-- (M3), the pins: at a unit vertex the model angles of its four faces avoiding `0` sum to `2π/3`. -/
theorem modelAngle_pin (i : Fin 6) :
    ∑ k : Fin 6, (if ustep i + ustep k = 0 ∨ ustep i + ustep (k + 1) = 0 then 0
      else chordAngle (fun u => (latZ u)⁻¹) (sector (ustep i) k).1 (sector (ustep i) k).2) = 2 * π / 3 := by
  have e : ∀ k : Fin 6, (if ustep i + ustep k = 0 ∨ ustep i + ustep (k + 1) = 0 then 0
      else chordAngle (fun u => (latZ u)⁻¹) (sector (ustep i) k).1 (sector (ustep i) k).2) =
      if ustep i + ustep k = 0 ∨ ustep i + ustep (k + 1) = 0 then 0 else π / 6 := by
    intro k
    split_ifs with h
    · rfl
    · rw [chordAngle_inv_sector (ustep_ne_zero i) (not_or.1 h).1 (not_or.1 h).2]
      exact (triAngle_model_bounds (ustep_ne_zero i) (not_or.1 h).1 (not_or.1 h).2).2.2.2.2 (norm_latZ_ustep i)
  simp only [e]
  fin_cases i <;> simp [Fin.sum_univ_six, ustep] <;> ring

/-! ## Orientation and (M4) -/

theorem inv_ratio {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : b - a ≠ 0) (h : c - a = ω * (b - a)) :
    (c⁻¹ - a⁻¹) / (b⁻¹ - a⁻¹) = ω * b / c := by
  rw [inv_sub_inv hc ha, inv_sub_inv hb ha, show a - c = -(ω * (b - a)) by rw [← h]; ring,
    show a - b = -(b - a) by ring]
  field_simp

/-- The model's triangle at `v` in sector `k` is positively oriented when `v, v + uₖ, v + uₖ₊₁ ≠ 0`. -/
theorem ccw_inv {v : ℤ × ℤ} {k : Fin 6} (h0 : v ≠ 0) (h1 : v + ustep k ≠ 0) (h2 : v + ustep (k + 1) ≠ 0) :
    Ccw (fun u => (latZ u)⁻¹) v k := by
  have hab : latZ (v + ustep k) - latZ v ≠ 0 := by
    rw [latZ_add, add_sub_cancel_left]
    exact latZ_ne_zero (ustep_ne_zero k)
  show 0 < (((latZ (v + ustep (k + 1)))⁻¹ - (latZ v)⁻¹) / ((latZ (v + ustep k))⁻¹ - (latZ v)⁻¹)).im
  rw [inv_ratio (latZ_ne_zero h0) (latZ_ne_zero h1) (latZ_ne_zero h2) hab (latZ_sector_rot v k)]
  apply im_div_pos_of
  rw [im_quad]
  have := one_le_normSq_latZ h0
  have := one_le_normSq_latZ h1
  have := one_le_normSq_latZ h2
  exact mul_pos (by positivity) (by linarith)

/-- (M4): the model's chord star is flat at every vertex other than `0` and the six unit vertices. -/
theorem chordExcess_inv {v : ℤ × ℤ} (hv0 : v ≠ 0) (hv1 : ∀ k, v ≠ ustep k) :
    chordExcess (fun u => (latZ u)⁻¹) v = 0 := by
  have hne : ∀ k, v + ustep k ≠ 0 := by
    intro k h
    apply hv1 (k + 3)
    have h3 := ustep_add_ustep_add_three k
    calc v = v + ustep k + ustep (k + 3) - (ustep k + ustep (k + 3)) := by abel
      _ = ustep (k + 3) := by rw [h, h3]; abel
  apply chordExcess_eq_zero_of_ccw (fun k => ccw_inv hv0 (hne k) (hne (k + 1)))
  have hb : ∀ k, π / 6 ≤ chordAngle (fun u => (latZ u)⁻¹) (sector v k).1 (sector v k).2 ∧
      chordAngle (fun u => (latZ u)⁻¹) (sector v k).1 (sector v k).2 ≤ 2 * π / 3 := fun k => by
    rw [chordAngle_inv_sector hv0 (hne k) (hne (k + 1))]
    exact ⟨(triAngle_model_bounds hv0 (hne k) (hne (k + 1))).1, (triAngle_model_bounds hv0 (hne k) (hne (k + 1))).2.1⟩
  have hhalf : chordAngle (fun u => (latZ u)⁻¹) (sector v 0).1 (sector v 0).2 ≤ π / 2 ∨
      chordAngle (fun u => (latZ u)⁻¹) (sector v 1).1 (sector v 1).2 ≤ π / 2 := by
    by_cases h : v + ustep 0 + (v + ustep (0 + 1)) - v = 0
    · right
      rw [chordAngle_inv_sector hv0 (hne 1) (hne (1 + 1))]
      apply (triAngle_model_bounds hv0 (hne 1) (hne (1 + 1))).2.2.2.1
      obtain ⟨a, b⟩ := v
      simp [ustep, Prod.ext_iff] at h ⊢
      omega
    · left
      rw [chordAngle_inv_sector hv0 (hne 0) (hne (0 + 1))]
      exact (triAngle_model_bounds hv0 (hne 0) (hne (0 + 1))).2.2.2.1 h
  rw [chordExcess, starSum_eq_sum_sector, Fin.sum_univ_six, abs_lt]
  have := Real.pi_pos
  obtain ⟨a0, b0⟩ := hb 0
  obtain ⟨a1, b1⟩ := hb 1
  obtain ⟨a2, b2⟩ := hb 2
  obtain ⟨a3, b3⟩ := hb 3
  obtain ⟨a4, b4⟩ := hb 4
  obtain ⟨a5, b5⟩ := hb 5
  constructor <;> rcases hhalf with h | h <;> linarith

end

end FixedSep.HubModel
