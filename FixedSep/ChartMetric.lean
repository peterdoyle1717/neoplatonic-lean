import FixedSep.Chart

/-!
# The flat metric in a vertex chart (blueprint node B1c, part 2, §1.5)

G1 spec `notes/g1-specs/2026-10-17-fixedsep-charts.md` (round 1 APPROVE WITH FIXES, fixes in its
§7). In the chart at a vertex of degree `d` the flat metric is the metric `coneDist d` of the
Euclidean cone of angle `dπ/3`: radii `‖ζ‖^{d/6}`, angles `(d/6) ∠`, truncated at `π`.

* `coneDist` is a metric on the chart plane up to the vertex (`coneDist_triangle`; the truncated
  angle satisfies the triangle inequality, and a configuration in the plane realizes the bound);
  degree six gives the Euclidean distance (`coneDist_six`).
* On one face at `v` it is the Euclidean distance (`coneDist_sectorVal`).
* Upper bound (`edist_le_coneDist`): through the vertex when the truncated angle is `π`; otherwise
  the straight segment of the developed sector is a path in the star, on each closed chart sector a
  rotation followed by a face map (the branch of the power is forced: `norm_sub_cpow_of_mem_sec`),
  and a continuous induction over a finite closed cover bounds the flat distance by its length
  (`edist_le_of_cover`).
* Lower bound (`min_le_edist`): the universal property of the flat metric applied to
  `min (coneDist (chart x) (chart q)) (√3/2 − r(q))`, constant on the faces away from `v`.
* So the flat metric is the cone metric on the flat ball of radius `√3/6` about `v`
  (`edist_eq_coneDist_on_ball`), and at a degree-six vertex the chart is an isometry there
  (`isometry_vertexChart_ball`).
-/

set_option autoImplicit false

open scoped ENNReal Real Topology
open Complex InnerProductGeometry

namespace Net

/-- The metric of the Euclidean cone of angle `dπ/3`, in the chart coordinate. -/
noncomputable def coneDist (d : ℕ) (z w : ℂ) : ℝ :=
  let r := ‖z‖ ^ ((d : ℝ) / 6); let s := ‖w‖ ^ ((d : ℝ) / 6)
  √(r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (min ((d : ℝ) / 6 * InnerProductGeometry.angle z w) π))

end Net

namespace FixedSep

open Net

variable {N : Net}

/-! ## The law of cosines -/

/-- The distance between points at radii `r`, `s` and angle `θ` in the plane. -/
noncomputable def lawCos (r s θ : ℝ) : ℝ := √(r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ)

theorem coneDist_eq_lawCos (d : ℕ) (z w : ℂ) :
    coneDist d z w = lawCos (‖z‖ ^ ((d : ℝ) / 6)) (‖w‖ ^ ((d : ℝ) / 6))
      (min ((d : ℝ) / 6 * angle z w) π) := rfl

theorem lawCos_polar (r s α β : ℝ) :
    lawCos r s (α - β) = ‖(r : ℂ) * cexp (↑α * I) - (s : ℂ) * cexp (↑β * I)‖ := by
  rw [lawCos, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im]
  rw [Real.cos_sub]
  linear_combination (-(r ^ 2)) * Real.sin_sq_add_cos_sq α - s ^ 2 * Real.sin_sq_add_cos_sq β

theorem lawCos_neg (r s θ : ℝ) : lawCos r s (-θ) = lawCos r s θ := by
  rw [lawCos, lawCos, Real.cos_neg]

theorem lawCos_abs (r s θ : ℝ) : lawCos r s |θ| = lawCos r s θ := by
  rw [lawCos, lawCos, Real.cos_abs]

theorem lawCos_comm (r s θ : ℝ) : lawCos r s θ = lawCos s r θ := by
  rw [lawCos, lawCos]
  ring_nf

theorem lawCos_nonneg (r s θ : ℝ) : 0 ≤ lawCos r s θ := Real.sqrt_nonneg _

theorem lawCos_zero_left {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) : lawCos 0 s θ = s := by
  rw [lawCos]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_zero,
    zero_mul, sub_zero]
  exact Real.sqrt_sq hs

theorem lawCos_self_zero (r : ℝ) : lawCos r r 0 = 0 := by
  rw [lawCos, Real.cos_zero]
  ring_nf
  exact Real.sqrt_zero

theorem lawCos_mono {r s θ θ' : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h0 : 0 ≤ θ) (hθ : θ ≤ θ')
    (hπ : θ' ≤ π) : lawCos r s θ ≤ lawCos r s θ' := by
  apply Real.sqrt_le_sqrt
  have hc : Real.cos θ' ≤ Real.cos θ := Real.cos_le_cos_of_nonneg_of_le_pi h0 hπ hθ
  nlinarith [mul_nonneg hr hs]

theorem lawCos_pi {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : lawCos r s π = r + s := by
  rw [lawCos, Real.cos_pi, ← Real.sqrt_sq (add_nonneg hr hs)]
  congr 1
  ring

theorem abs_sub_le_lawCos {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (θ : ℝ) : |r - s| ≤ lawCos r s θ := by
  apply Real.abs_le_sqrt
  nlinarith [Real.cos_le_one θ, mul_nonneg hr hs]

theorem lawCos_le_add {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (θ : ℝ) : lawCos r s θ ≤ r + s := by
  rw [← lawCos_pi hr hs]
  apply Real.sqrt_le_sqrt
  rw [Real.cos_pi]
  nlinarith [Real.neg_one_le_cos θ, mul_nonneg hr hs]

/-- The triangle inequality of the law of cosines, for `a ≤ π`, `b, c ∈ [0, π]`, `c ≤ a + b`: put
`r₁`, `r₂ e^{ia}`, `r₃ e^{i(a + b')}` in the plane, `b' = min b (π − a)`. -/
theorem lawCos_triangle {r₁ r₂ r₃ a b c : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (h₃ : 0 ≤ r₃)
    (haπ : a ≤ π) (hb : 0 ≤ b) (hbπ : b ≤ π) (hc : 0 ≤ c) (hcπ : c ≤ π)
    (hcab : c ≤ a + b) : lawCos r₁ r₃ c ≤ lawCos r₁ r₂ a + lawCos r₂ r₃ b := by
  set b' := min b (π - a) with hb'
  have hb'0 : 0 ≤ b' := le_min hb (by linarith)
  have hb'b : b' ≤ b := min_le_left _ _
  have hab' : a + b' ≤ π := by have := min_le_right b (π - a); linarith
  have hcab' : c ≤ a + b' := by
    rcases le_total b (π - a) with h | h
    · rw [hb', min_eq_left h]; exact hcab
    · rw [hb', min_eq_right h]; linarith
  have e13 : lawCos r₁ r₃ (a + b') = ‖(r₁ : ℂ) * cexp (↑(0 : ℝ) * I) -
      (r₃ : ℂ) * cexp (↑(a + b') * I)‖ := by
    rw [← lawCos_polar, zero_sub, lawCos_neg]
  have e12 : lawCos r₁ r₂ a = ‖(r₁ : ℂ) * cexp (↑(0 : ℝ) * I) - (r₂ : ℂ) * cexp (↑a * I)‖ := by
    rw [← lawCos_polar, zero_sub, lawCos_neg]
  have e23 : lawCos r₂ r₃ b' = ‖(r₂ : ℂ) * cexp (↑a * I) - (r₃ : ℂ) * cexp (↑(a + b') * I)‖ := by
    rw [← lawCos_polar, show a - (a + b') = -b' by ring, lawCos_neg]
  calc lawCos r₁ r₃ c ≤ lawCos r₁ r₃ (a + b') := lawCos_mono h₁ h₃ hc hcab' hab'
    _ ≤ lawCos r₁ r₂ a + lawCos r₂ r₃ b' := by
        rw [e13, e12, e23]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ lawCos r₁ r₂ a + lawCos r₂ r₃ b := by
        gcongr
        exact lawCos_mono h₂ h₃ hb'0 hb'b hbπ

/-! ## The cone metric -/

theorem coneDist_nonneg (d : ℕ) (z w : ℂ) : 0 ≤ coneDist d z w := Real.sqrt_nonneg _

theorem coneDist_comm (d : ℕ) (z w : ℂ) : coneDist d z w = coneDist d w z := by
  rw [coneDist_eq_lawCos, coneDist_eq_lawCos, angle_comm, lawCos_comm]

theorem coneDist_self (d : ℕ) (z : ℂ) : coneDist d z z = 0 := by
  rw [coneDist_eq_lawCos]
  rcases eq_or_ne z 0 with rfl | hz
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [Nat.cast_zero, zero_div, zero_mul, min_eq_left Real.pi_pos.le]
      exact lawCos_self_zero _
    · rw [norm_zero, Real.zero_rpow (by positivity), lawCos_zero_left le_rfl]
  · rw [angle_self hz, mul_zero, min_eq_left Real.pi_pos.le]
    exact lawCos_self_zero _

theorem truncAngle_nonneg (d : ℕ) (z w : ℂ) : 0 ≤ min ((d : ℝ) / 6 * angle z w) π :=
  le_min (mul_nonneg (by positivity) (angle_nonneg z w)) Real.pi_pos.le

/-- **The triangle inequality of the cone metric.** -/
theorem coneDist_triangle (d : ℕ) (x y z : ℂ) :
    coneDist d x z ≤ coneDist d x y + coneDist d y z := by
  simp only [coneDist_eq_lawCos]
  have hd : (0 : ℝ) ≤ (d : ℝ) / 6 := by positivity
  have hxz : (d : ℝ) / 6 * angle x z ≤ (d : ℝ) / 6 * angle x y + (d : ℝ) / 6 * angle y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (angle_le_angle_add_angle x y z) hd
  refine lawCos_triangle (by positivity) (by positivity) (by positivity) (min_le_right _ _) (truncAngle_nonneg d y z) (min_le_right _ _) (truncAngle_nonneg d x z)
    (min_le_right _ _) ?_
  have h1 := mul_nonneg hd (angle_nonneg x y)
  have h2 := mul_nonneg hd (angle_nonneg y z)
  simp only [min_def]
  split_ifs <;> linarith [Real.pi_pos]

theorem coneDist_zero_left {d : ℕ} (hd : 0 < d) (w : ℂ) : coneDist d 0 w = ‖w‖ ^ ((d : ℝ) / 6) := by
  rw [coneDist_eq_lawCos, norm_zero, Real.zero_rpow (by positivity),
    lawCos_zero_left (by positivity)]

theorem coneDist_zero_right {d : ℕ} (hd : 0 < d) (z : ℂ) : coneDist d z 0 = ‖z‖ ^ ((d : ℝ) / 6) := by
  rw [coneDist_comm, coneDist_zero_left hd]

theorem abs_sub_le_coneDist (d : ℕ) (z w : ℂ) :
    |‖z‖ ^ ((d : ℝ) / 6) - ‖w‖ ^ ((d : ℝ) / 6)| ≤ coneDist d z w :=
  abs_sub_le_lawCos (by positivity) (by positivity) _

theorem coneDist_le_add (d : ℕ) (z w : ℂ) :
    coneDist d z w ≤ ‖z‖ ^ ((d : ℝ) / 6) + ‖w‖ ^ ((d : ℝ) / 6) :=
  lawCos_le_add (by positivity) (by positivity) _

theorem coneDist_of_pi_le {d : ℕ} {z w : ℂ} (h : π ≤ (d : ℝ) / 6 * angle z w) :
    coneDist d z w = ‖z‖ ^ ((d : ℝ) / 6) + ‖w‖ ^ ((d : ℝ) / 6) := by
  rw [coneDist_eq_lawCos, min_eq_right h, lawCos_pi (by positivity) (by positivity)]

/-- At degree six the cone metric is the Euclidean distance (the law of cosines). -/
theorem coneDist_six (z w : ℂ) : coneDist 6 z w = ‖z - w‖ := by
  rw [coneDist_eq_lawCos, show ((6 : ℕ) : ℝ) / 6 = 1 by norm_num, Real.rpow_one, Real.rpow_one,
    one_mul, min_eq_left (angle_le_pi z w), lawCos, ← Real.sqrt_sq (norm_nonneg (z - w))]
  congr 1
  linear_combination (-1 : ℝ) *
    norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle z w

/-- The cone metric separates points (`0 < d`). -/
theorem coneDist_eq_zero_iff {d : ℕ} (hd : 0 < d) {z w : ℂ} : coneDist d z w = 0 ↔ z = w := by
  refine ⟨fun h => ?_, fun h => h ▸ coneDist_self d z⟩
  have hd6 : (0 : ℝ) < (d : ℝ) / 6 := by positivity
  set r := ‖z‖ ^ ((d : ℝ) / 6) with hr
  set s := ‖w‖ ^ ((d : ℝ) / 6) with hs
  set α := min ((d : ℝ) / 6 * angle z w) π with hα
  have hr0 : 0 ≤ r := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hα0 : 0 ≤ α := truncAngle_nonneg d z w
  have hαπ : α ≤ π := min_le_right _ _
  have hq : r ^ 2 + s ^ 2 - 2 * r * s * Real.cos α ≤ 0 := by
    rw [coneDist_eq_lawCos, lawCos] at h
    exact Real.sqrt_eq_zero'.1 h
  have hc1 := Real.cos_le_one α
  have hrs : r = s := by nlinarith [mul_nonneg hr0 hs0, sq_nonneg (r - s)]
  have hzw : ‖z‖ = ‖w‖ := by
    have := congrArg (fun x : ℝ => x ^ ((d : ℝ) / 6)⁻¹) hrs
    simp only [hr, hs] at this
    rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_inv_cancel₀ hd6.ne', Real.rpow_one, Real.rpow_one] at this
  rcases eq_or_ne z 0 with rfl | hz
  · rw [norm_zero, eq_comm, norm_eq_zero] at hzw
    exact hzw.symm
  have hr' : 0 < r := Real.rpow_pos_of_pos (norm_pos_iff.2 hz) _
  have hcos : Real.cos α = 1 := by
    rw [← hrs] at hq
    nlinarith [mul_pos hr' hr']
  have hα' : α = 0 := by
    rcases (Real.cos_eq_one_iff_of_lt_of_lt (x := α) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).1 hcos with h0
    exact h0
  have hang : angle z w = 0 := by
    have h1 : min ((d : ℝ) / 6 * angle z w) π = 0 := hα'
    rcases min_choice ((d : ℝ) / 6 * angle z w) π with h2 | h2
    · rw [h2] at h1
      exact (mul_eq_zero.1 h1).resolve_left hd6.ne'
    · rw [h2] at h1
      exact absurd h1 Real.pi_pos.ne'
  obtain ⟨-, c, hc, rfl⟩ := angle_eq_zero_iff.1 hang
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc] at hzw
  have hc1 : c = 1 := by
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    field_simp at hzw
    linarith
  rw [hc1, one_smul]

/-! ## Radii and one face -/

theorem rpow_coneExp_rpow (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    {x : ℝ} (hx : 0 ≤ x) : (x ^ N.coneExp v) ^ ((N.deg v : ℝ) / 6) = x := by
  rw [← Real.rpow_mul hx, ← coneExp_inv, mul_inv_cancel₀ (coneExp_pos hN hL).ne', Real.rpow_one]

theorem rpow_rpow_coneExp (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    {x : ℝ} (hx : 0 ≤ x) : (x ^ ((N.deg v : ℝ) / 6)) ^ N.coneExp v = x := by
  rw [← Real.rpow_mul hx, ← coneExp_inv, inv_mul_cancel₀ (coneExp_pos hN hL).ne', Real.rpow_one]

/-- The chart radius `‖ζ‖^{d/6}` of a point of the flat ball is its flat distance from `v`. -/
theorem norm_starChart_rpow (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (h3 : 3 ≤ N.deg v) {p : N.FlatPt} (hp : edist (N.vtxPt hN v) p < ENNReal.ofReal (√3 / 2)) :
    ‖N.starChart v p‖ ^ ((N.deg v : ℝ) / 6) = (edist (N.vtxPt hN v) p).toReal := by
  rw [norm_starChart hN hL h3 hp, rpow_coneExp_rpow hN hL ENNReal.toReal_nonneg]

theorem div_polar (A B α β : ℝ) (hB : B ≠ 0) :
    (↑A * cexp (↑α * I)) / (↑B * cexp (↑β * I)) = ↑(A / B) * cexp (↑(α - β) * I) := by
  have hB' : (B : ℂ) ≠ 0 := ofReal_ne_zero.2 hB
  rw [mul_div_mul_comm, ← exp_sub, ofReal_div, ofReal_sub, sub_mul]

/-- **On one face at `v` the cone metric is the Euclidean distance**: the cone angle between the
two chart values is `|arg u − arg u'| ≤ π/3`. -/
theorem coneDist_sectorVal (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (h3 : 3 ≤ N.deg v) {k : ℕ} {x y : N.Amb} (hx : x ∈ N.faceSet (N.starFace v k))
    (hy : y ∈ N.faceSet (N.starFace v k)) :
    coneDist (N.deg v) (N.sectorVal v k x) (N.sectorVal v k y) = dist x y := by
  obtain ⟨e1, e2, e3⟩ := lv_ne hN hL k
  have hdist : dist x y = ‖N.devPt v k x - N.devPt v k y‖ := by
    have := (faceMap_isometry (N := N) (f := N.starFace v k) e1 e2 e3).dist_eq
      (N.devPt v k x) (N.devPt v k y)
    rw [faceMap_devPt hN hL hx, faceMap_devPt hN hL hy] at this
    rw [this, dist_eq_norm]
  have hπ := Real.pi_pos
  have hc := coneExp_pos hN hL
  have hc2 := coneExp_le_two h3
  have hcd : (N.deg v : ℝ) / 6 * N.coneExp v = 1 := by
    rw [← coneExp_inv, inv_mul_cancel₀ hc.ne']
  obtain ⟨hx0, hx1⟩ := arg_mem_of_mem_stdTri (devPt_mem_stdTri hN hL hx)
  obtain ⟨hy0, hy1⟩ := arg_mem_of_mem_stdTri (devPt_mem_stdTri hN hL hy)
  rw [hdist, coneDist_eq_lawCos, norm_sectorVal, norm_sectorVal,
    rpow_coneExp_rpow hN hL (norm_nonneg _), rpow_coneExp_rpow hN hL (norm_nonneg _)]
  rcases eq_or_ne (N.devPt v k x) 0 with h0 | hu0
  · rw [h0, norm_zero, lawCos_zero_left (norm_nonneg _), zero_sub, norm_neg]
  rcases eq_or_ne (N.devPt v k y) 0 with h0 | hu0'
  · rw [h0, norm_zero, lawCos_comm, lawCos_zero_left (norm_nonneg _), sub_zero]
  have hux : N.coneExp v * arg (N.devPt v k x) ≤ 2 * (π / 3) := mul_le_mul hc2 hx1 hx0 (by norm_num)
  have huy : N.coneExp v * arg (N.devPt v k y) ≤ 2 * (π / 3) := mul_le_mul hc2 hy1 hy0 (by norm_num)
  have hux0 : 0 ≤ N.coneExp v * arg (N.devPt v k x) := mul_nonneg hc.le hx0
  have huy0 : 0 ≤ N.coneExp v * arg (N.devPt v k y) := mul_nonneg hc.le hy0
  have hang : (N.deg v : ℝ) / 6 * angle (N.sectorVal v k x) (N.sectorVal v k y) =
      |arg (N.devPt v k x) - arg (N.devPt v k y)| := by
    unfold Net.sectorVal
    rw [Complex.angle_mul_left (exp_ne_zero _), cpow_ofReal_eq_polar, cpow_ofReal_eq_polar]
    have hA : 0 < ‖N.devPt v k x‖ ^ N.coneExp v := Real.rpow_pos_of_pos (norm_pos_iff.2 hu0) _
    have hB : 0 < ‖N.devPt v k y‖ ^ N.coneExp v := Real.rpow_pos_of_pos (norm_pos_iff.2 hu0') _
    rw [Complex.angle_eq_abs_arg (mul_ne_zero (ofReal_ne_zero.2 hA.ne') (exp_ne_zero _))
      (mul_ne_zero (ofReal_ne_zero.2 hB.ne') (exp_ne_zero _)), div_polar _ _ _ _ hB.ne',
      arg_polar (div_pos hA hB) (by linarith) (by linarith), ← mul_sub, abs_mul,
      abs_of_pos hc, ← mul_assoc, hcd, one_mul]
  rw [hang, min_eq_left (abs_le.2 ⟨by linarith, by linarith⟩), lawCos_abs, lawCos_polar,
    norm_mul_exp_arg_mul_I, norm_mul_exp_arg_mul_I]

/-! ## The inverse chart on a closed sector -/

/-- The developed point of a value in a closed sector of the chart disc lies in `stdTri`. -/
theorem cpow_mem_stdTri_of_mem_sec {v : Fin N.V} (h3 : 3 ≤ N.deg v) {η : ℂ}
    (hη : η ∈ sec (2 * π / N.deg v)) (hn : ‖η‖ < (√3 / 2) ^ N.coneExp v) :
    η ^ ((N.deg v : ℂ) / 6) ∈ stdTri := by
  have hd : (3 : ℝ) ≤ N.deg v := by exact_mod_cast h3
  have hd0 : (0 : ℝ) < N.deg v := by linarith
  have hπ := Real.pi_pos
  have hc : ((N.deg v : ℂ) / 6) = (((N.deg v : ℝ) / 6 : ℝ) : ℂ) := by push_cast; ring
  have hc0 : (0 : ℝ) < (N.deg v : ℝ) / 6 := by positivity
  obtain ⟨harg0, harg1⟩ := arg_mem_of_mem_sec (by positivity) hη
  have hlt : ‖η‖ ^ ((N.deg v : ℝ) / 6) < √3 / 2 := by
    have h1 := Real.rpow_lt_rpow (norm_nonneg η) hn hc0
    rwa [← Real.rpow_mul (by positivity), Net.coneExp,
      show 6 / (N.deg v : ℝ) * (N.deg v / 6) = 1 by field_simp, Real.rpow_one] at h1
  have hnu : ‖η ^ ((N.deg v : ℂ) / 6)‖ = ‖η‖ ^ ((N.deg v : ℝ) / 6) := by
    rw [hc, norm_cpow_real]
  have harg_u : 0 ≤ arg (η ^ ((N.deg v : ℂ) / 6)) ∧ arg (η ^ ((N.deg v : ℂ) / 6)) ≤ π / 3 := by
    rcases eq_or_ne η 0 with rfl | hη0
    · rw [zero_cpow (by rw [hc]; exact ofReal_ne_zero.2 hc0.ne'), arg_zero]
      exact ⟨le_rfl, by positivity⟩
    have hb1 : (N.deg v : ℝ) / 6 * arg η ≤ π / 3 := by
      calc (N.deg v : ℝ) / 6 * arg η ≤ (N.deg v : ℝ) / 6 * (2 * π / N.deg v) :=
            mul_le_mul_of_nonneg_left harg1 hc0.le
        _ = π / 3 := by field_simp; ring
    rw [hc, cpow_ofReal_eq_polar, arg_polar (Real.rpow_pos_of_pos (norm_pos_iff.2 hη0) _)
      (by nlinarith) (by linarith)]
    exact ⟨mul_nonneg hc0.le harg0, hb1⟩
  exact mem_stdTri_of_arg harg_u.1 harg_u.2 (hnu ▸ hlt.le)

/-- On one closed sector the inverse chart is a rotation, a power and a face map, so the flat
distance is the Euclidean distance of the developed points. -/
theorem edist_chartInv_of_mem_chartSector (hN : N.ClosedOriented) {v : Fin N.V}
    (hL : N.linkCycleB v = true) (h3 : 3 ≤ N.deg v) {j : ℕ} (hj : j < N.deg v) {ζ₁ ζ₂ : ℂ}
    (h₁ : ‖ζ₁‖ < (√3 / 2) ^ N.coneExp v) (h₂ : ‖ζ₂‖ < (√3 / 2) ^ N.coneExp v)
    (hs₁ : ζ₁ ∈ N.chartSector v j) (hs₂ : ζ₂ ∈ N.chartSector v j) :
    edist (N.chartInv hN v ζ₁) (N.chartInv hN v ζ₂) = ENNReal.ofReal
      ‖(ζ₁ * cexp (-(↑(2 * π * j / N.deg v) * I))) ^ ((N.deg v : ℂ) / 6) -
        (ζ₂ * cexp (-(↑(2 * π * j / N.deg v) * I))) ^ ((N.deg v : ℂ) / 6)‖ := by
  have hn : ∀ ζ : ℂ, ‖ζ * cexp (-(↑(2 * π * j / N.deg v) * I))‖ = ‖ζ‖ := fun ζ => by
    rw [norm_mul, norm_exp_neg_ofReal_mul_I, mul_one]
  have hm₁ := cpow_mem_stdTri_of_mem_sec (η := ζ₁ * cexp (-(↑(2 * π * j / N.deg v) * I))) h3 hs₁
    (by rw [hn]; exact h₁)
  have hm₂ := cpow_mem_stdTri_of_mem_sec (η := ζ₂ * cexp (-(↑(2 * π * j / N.deg v) * I))) h3 hs₂
    (by rw [hn]; exact h₂)
  obtain ⟨e1, e2, e3⟩ := lv_ne hN hL j
  rw [FlatPt.edist_def, chartInv_pt hN hL h3 h₁, chartInv_pt hN hL h3 h₂,
    chartInvAmb_eq hN hL h3 hj hs₁, chartInvAmb_eq hN hL h3 hj hs₂,
    flatEDist_eq_edist (coFacial_of_starFace hN hL (faceMap_mem_faceSet _ hm₁)
      (faceMap_mem_faceSet _ hm₂)),
    (faceMap_isometry (N := N) (f := N.starFace v j) e1 e2 e3).edist_eq, edist_dist, dist_eq_norm]

/-! ## Continuous induction -/

/-- **Continuous induction.** A path on `[0, 1]` that moves at speed at most `L` on each set of a
finite closed cover has endpoints at distance at most `L`. -/
theorem edist_le_of_cover {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X} {L : ℝ} (hL : 0 ≤ L)
    (hγ : ContinuousOn γ (Set.Icc 0 1)) {ι : Type*} [Finite ι] (A : ι → Set ℝ)
    (hA : ∀ i, IsClosed (A i)) (hcov : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ i, t ∈ A i)
    (hloc : ∀ i, ∀ s ∈ A i, ∀ t ∈ A i, s ≤ t →
      edist (γ s) (γ t) ≤ ENNReal.ofReal (L * (t - s))) :
    edist (γ 0) (γ 1) ≤ ENNReal.ofReal L := by
  let S : Set ℝ := {t | edist (γ 0) (γ t) ≤ ENNReal.ofReal (L * t)}
  have hclosed : IsClosed (S ∩ Set.Icc 0 1) := by
    have hF : ContinuousOn (fun t => (edist (γ 0) (γ t), ENNReal.ofReal (L * t)))
        (Set.Icc 0 1) :=
      (continuous_edist.comp_continuousOn (continuousOn_const.prodMk hγ)).prodMk
        (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn
    have := hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_le_prod
    rwa [Set.inter_comm] at this
  have h0 : (0 : ℝ) ∈ S := by
    show edist (γ 0) (γ 0) ≤ _
    rw [edist_self]
    exact zero_le _
  have hstep : ∀ x ∈ S ∩ Set.Ico 0 1, S ∈ 𝓝[>] x := by
    rintro x ⟨hxS, hx0, hx1⟩
    have hev : ∀ᶠ t in 𝓝 x, ∀ i, t ∈ A i → x ∈ A i := by
      rw [Filter.eventually_all]
      intro i
      by_cases hxi : x ∈ A i
      · exact Filter.Eventually.of_forall fun _ _ => hxi
      · filter_upwards [(hA i).isOpen_compl.mem_nhds hxi] with t ht hti
        exact absurd hti ht
    filter_upwards [nhdsWithin_le_nhds hev, Ioo_mem_nhdsGT hx1] with t ht htI
    obtain ⟨i, hi⟩ := hcov t ⟨hx0.trans htI.1.le, htI.2.le⟩
    have hxi := ht i hi
    show edist (γ 0) (γ t) ≤ ENNReal.ofReal (L * t)
    calc edist (γ 0) (γ t) ≤ edist (γ 0) (γ x) + edist (γ x) (γ t) := edist_triangle _ _ _
      _ ≤ ENNReal.ofReal (L * x) + ENNReal.ofReal (L * (t - x)) :=
          add_le_add hxS (hloc i x hxi t hi htI.1.le)
      _ = ENNReal.ofReal (L * t) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hL hx0) (mul_nonneg hL (by linarith [htI.1]))]
          congr 1
          ring
  have h1 : (1 : ℝ) ∈ S :=
    hclosed.Icc_subset_of_forall_mem_nhdsWithin h0 hstep ⟨zero_le_one, le_rfl⟩
  have h1' : edist (γ 0) (γ 1) ≤ ENNReal.ofReal (L * 1) := h1
  rwa [mul_one] at h1'

/-! ## The upper bound -/

/-- The power `(e^{iφ} u^c)^{d/6}`, `c · d/6 = 1`, is `u` rotated, the rotation fixed by the branch
of the argument. -/
theorem cpow_branch {d : ℕ} {c : ℝ} (hcd : c * ((d : ℝ) / 6) = 1) (φ : ℝ) {u : ℂ} (hu : u ≠ 0) :
    ∃ n : ℤ, arg (cexp (↑φ * I) * u ^ (c : ℂ)) = φ + c * arg u - 2 * π * n ∧
      (cexp (↑φ * I) * u ^ (c : ℂ)) ^ ((d : ℂ) / 6) =
        u * cexp (↑((d : ℝ) / 6 * (φ - 2 * π * n)) * I) := by
  have hpol : cexp (↑φ * I) * u ^ (c : ℂ) = ↑(‖u‖ ^ c) * cexp (↑(φ + c * arg u) * I) := by
    rw [cpow_ofReal_eq_polar, mul_left_comm, ← exp_add]
    congr 2
    push_cast
    ring
  have hA : 0 < ‖u‖ ^ c := Real.rpow_pos_of_pos (norm_pos_iff.2 hu) _
  set η := cexp (↑φ * I) * u ^ (c : ℂ) with hη
  have hηn : ‖η‖ = ‖u‖ ^ c := by rw [hpol, norm_polar hA.le]
  have hexp : cexp (↑(φ + c * arg u) * I) = cexp (↑(arg η) * I) := by
    have h1 := norm_mul_exp_arg_mul_I η
    rw [hηn] at h1
    have h2 : (↑(‖u‖ ^ c) : ℂ) * cexp (↑(φ + c * arg u) * I) =
        ↑(‖u‖ ^ c) * cexp (↑(arg η) * I) := by
      rw [h1, hpol]
    exact mul_left_cancel₀ (ofReal_ne_zero.2 hA.ne') h2
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hexp
  have hn' : φ + c * arg u - arg η - 2 * π * n = 0 := by
    have h : ((φ + c * arg u - arg η - 2 * π * n : ℝ) : ℂ) * I = 0 := by
      push_cast at hn ⊢
      linear_combination hn
    exact ofReal_eq_zero.1 ((mul_eq_zero.1 h).resolve_right I_ne_zero)
  refine ⟨n, by linarith, ?_⟩
  have hcast : ((d : ℂ) / 6) = (((d : ℝ) / 6 : ℝ) : ℂ) := by push_cast; ring
  have harg : (d : ℝ) / 6 * arg η = arg u + (d : ℝ) / 6 * (φ - 2 * π * n) := by
    have e1 : arg η = φ + c * arg u - 2 * π * n := by linarith
    rw [e1]
    linear_combination (arg u) * hcd
  rw [hcast, cpow_ofReal_eq_polar, hηn, ← Real.rpow_mul (norm_nonneg _), hcd, Real.rpow_one,
    harg, ofReal_add, add_mul, exp_add, ← mul_assoc, norm_mul_exp_arg_mul_I]

/-- **The branch of the power is forced.** If `e^{iφ} u₁^c` and `e^{iφ} u₂^c` lie in the closed
sector of angle `2π/d` and `c arg uᵢ ∈ [0, π]` (`c · d/6 = 1`), their powers `(·)^{d/6}` are `u₁`,
`u₂` turned by one rotation. -/
theorem norm_sub_cpow_of_mem_sec {d : ℕ} (hd : 3 ≤ d) {c : ℝ} (hcd : c * ((d : ℝ) / 6) = 1)
    (φ : ℝ) {u₁ u₂ : ℂ} (h₁ : u₁ ≠ 0) (h₂ : u₂ ≠ 0) (ha₁ : 0 ≤ c * arg u₁)
    (ha₂ : 0 ≤ c * arg u₂) (hb₁ : c * arg u₁ ≤ π) (hb₂ : c * arg u₂ ≤ π)
    (hs₁ : cexp (↑φ * I) * u₁ ^ (c : ℂ) ∈ sec (2 * π / d))
    (hs₂ : cexp (↑φ * I) * u₂ ^ (c : ℂ) ∈ sec (2 * π / d)) :
    ‖(cexp (↑φ * I) * u₁ ^ (c : ℂ)) ^ ((d : ℂ) / 6) -
      (cexp (↑φ * I) * u₂ ^ (c : ℂ)) ^ ((d : ℂ) / 6)‖ = ‖u₁ - u₂‖ := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hπ := Real.pi_pos
  obtain ⟨n₁, e₁, p₁⟩ := cpow_branch hcd φ h₁
  obtain ⟨n₂, e₂, p₂⟩ := cpow_branch hcd φ h₂
  obtain ⟨g₁, g₁'⟩ := arg_mem_of_mem_sec (by positivity) hs₁
  obtain ⟨g₂, g₂'⟩ := arg_mem_of_mem_sec (by positivity) hs₂
  have hα : 2 * π / d ≤ 2 * π / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hd'
  have hlt : ((n₁ : ℝ) - n₂) < 1 := by
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  have hgt : -1 < ((n₁ : ℝ) - n₂) := by
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  have hn : n₁ = n₂ := by
    have h1 : n₁ - n₂ < 1 := by exact_mod_cast hlt
    have h2 : -1 < n₁ - n₂ := by exact_mod_cast hgt
    omega
  rw [p₁, p₂, hn, ← sub_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- The segment from `a > 0` to `b e^{iθ}`, `b > 0`, `0 ≤ θ < π`: it avoids `0`, its arguments lie
in `[0, θ]`, and it stays in the disc of radius `max a b`. -/
theorem segment_polar {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 ≤ θ) (hθ : θ < π) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (a : ℂ) + t * ((b : ℂ) * cexp (↑θ * I) - a) ≠ 0 ∧
      0 ≤ arg ((a : ℂ) + t * ((b : ℂ) * cexp (↑θ * I) - a)) ∧
      arg ((a : ℂ) + t * ((b : ℂ) * cexp (↑θ * I) - a)) ≤ θ ∧
      ‖(a : ℂ) + t * ((b : ℂ) * cexp (↑θ * I) - a)‖ ≤ max a b := by
  have hπ := Real.pi_pos
  have e : (a : ℂ) + t * ((b : ℂ) * cexp (↑θ * I) - a) =
      (1 - t) • (a : ℂ) + t • ((b : ℂ) * cexp (↑θ * I)) := by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have hnorm : ‖(a : ℂ) + t * ((b : ℂ) * cexp (↑θ * I) - a)‖ ≤ max a b := by
    have e' : (a : ℂ) + t * ((b : ℂ) * cexp (↑θ * I) - a) =
        ((1 - t : ℝ) : ℂ) * a + t * ((b : ℂ) * cexp (↑θ * I)) := by
      push_cast
      ring
    rw [e']
    calc ‖((1 - t : ℝ) : ℂ) * a + t * ((b : ℂ) * cexp (↑θ * I))‖
        ≤ ‖((1 - t : ℝ) : ℂ) * a‖ + ‖(t : ℂ) * ((b : ℂ) * cexp (↑θ * I))‖ := norm_add_le _ _
      _ = (1 - t) * a + t * b := by
          rw [norm_mul, norm_mul, norm_polar hb.le, Complex.norm_of_nonneg ha.le,
            Complex.norm_of_nonneg (show (0 : ℝ) ≤ 1 - t by linarith), Complex.norm_of_nonneg ht0]
      _ ≤ (1 - t) * max a b + t * max a b := by
          have h1 := mul_le_mul_of_nonneg_left (le_max_left a b) (by linarith : (0 : ℝ) ≤ 1 - t)
          have h2 := mul_le_mul_of_nonneg_left (le_max_right a b) ht0
          linarith
      _ = max a b := by ring
  rcases hθ0.eq_or_lt with rfl | hθp
  · have hu : (a : ℂ) + t * ((b : ℂ) * cexp (↑(0 : ℝ) * I) - a) = ((a + t * (b - a) : ℝ) : ℂ) := by
      push_cast
      simp
    have hpos : 0 < a + t * (b - a) := by
      rcases lt_or_ge a b with h | h <;> nlinarith
    rw [hu] at hnorm ⊢
    rw [arg_ofReal_of_nonneg hpos.le]
    exact ⟨ofReal_ne_zero.2 hpos.ne', le_rfl, le_rfl, hnorm⟩
  · have hP : (a : ℂ) ∈ sec θ :=
      mem_sec_of_arg_mem hθ.le (by rw [arg_ofReal_of_nonneg ha.le])
        (by rw [arg_ofReal_of_nonneg ha.le]; exact hθp.le)
    have hQ : (b : ℂ) * cexp (↑θ * I) ∈ sec θ := polar_mem_sec hb.le hθ.le hθp.le le_rfl
    have hmem : (a : ℂ) + t * ((b : ℂ) * cexp (↑θ * I) - a) ∈ sec θ := by
      rw [e]
      exact convex_sec θ hP hQ (by linarith) ht0 (by ring)
    obtain ⟨h0, h1⟩ := arg_mem_of_mem_sec hθp hmem
    have him : ((a : ℂ) + t * ((b : ℂ) * cexp (↑θ * I) - a)).im = t * (b * Real.sin θ) := by
      simp only [add_im, mul_im, sub_im, sub_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_re,
        exp_ofReal_mul_I_im]
      ring
    have hne : (a : ℂ) + t * ((b : ℂ) * cexp (↑θ * I) - a) ≠ 0 := by
      rcases ht0.eq_or_lt with rfl | htp
      · simp [ha.ne']
      · intro h0
        have h' := congrArg Complex.im h0
        rw [him, zero_im] at h'
        have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθp hθ
        have : 0 < t * (b * Real.sin θ) := by positivity
        linarith
    exact ⟨hne, h0, h1, hnorm⟩

/-- Of two nonzero points, one is counterclockwise from the other by their angle. -/
theorem ccw_or_ccw {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    w * ‖z‖ = z * ‖w‖ * cexp (↑(angle z w) * I) ∨
      z * ‖w‖ = w * ‖z‖ * cexp (↑(angle z w) * I) := by
  have hwn : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  have hzw : z * ‖w‖ = w * ‖z‖ * cexp (↑(arg (z / w)) * I) := by
    have hq := norm_mul_exp_arg_mul_I (z / w)
    rw [norm_div, ofReal_div] at hq
    have hz' : z = z / w * w := (div_mul_cancel₀ z hw).symm
    calc z * ‖w‖ = z / w * w * ‖w‖ := by rw [← hz']
      _ = ↑‖z‖ / ↑‖w‖ * cexp (↑(arg (z / w)) * I) * w * ‖w‖ := by rw [hq]
      _ = w * ‖z‖ * cexp (↑(arg (z / w)) * I) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hwn]
          ring
  rw [Complex.angle_eq_abs_arg hz hw]
  rcases le_or_gt 0 (arg (z / w)) with h | h
  · right
    rw [abs_of_nonneg h]
    exact hzw
  · left
    rw [abs_of_neg h]
    have he : cexp (↑(arg (z / w)) * I) * cexp (↑(-arg (z / w)) * I) = 1 := by
      rw [← exp_add, ofReal_neg, neg_mul, add_neg_cancel, exp_zero]
    calc w * ‖z‖ = w * ‖z‖ * (cexp (↑(arg (z / w)) * I) * cexp (↑(-arg (z / w)) * I)) := by
          rw [he, mul_one]
      _ = z * ‖w‖ * cexp (↑(-arg (z / w)) * I) := by rw [hzw]; ring

/-- The upper bound when both chart values are nonzero, the truncated angle is less than `π`, and
`w` is counterclockwise from `z`: develop the sector, follow the straight segment, and apply the
continuous induction to the cover by closed chart sectors. -/
theorem edist_le_coneDist_aux (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (h3 : 3 ≤ N.deg v) {p q : N.FlatPt}
    (hp : edist (N.vtxPt hN v) p < ENNReal.ofReal (√3 / 2))
    (hq : edist (N.vtxPt hN v) q < ENNReal.ofReal (√3 / 2)) {z w : ℂ}
    (hzp : N.starChart v p = z) (hwq : N.starChart v q = w) (hz : z ≠ 0) (hw : w ≠ 0)
    (hθ : (N.deg v : ℝ) / 6 * angle z w < π)
    (hccw : w * ‖z‖ = z * ‖w‖ * cexp (↑(angle z w) * I)) :
    edist p q ≤ ENNReal.ofReal (coneDist (N.deg v) z w) := by
  have hd : (3 : ℝ) ≤ N.deg v := by exact_mod_cast h3
  have hπ := Real.pi_pos
  have hc := coneExp_pos hN hL
  have hcd : N.coneExp v * ((N.deg v : ℝ) / 6) = 1 := by
    rw [← coneExp_inv, mul_inv_cancel₀ hc.ne']
  obtain ⟨θ, hθ_eq⟩ : ∃ θ, (N.deg v : ℝ) / 6 * angle z w = θ := ⟨_, rfl⟩
  obtain ⟨a, ha_eq⟩ : ∃ a, ‖z‖ ^ ((N.deg v : ℝ) / 6) = a := ⟨_, rfl⟩
  obtain ⟨b, hb_eq⟩ : ∃ b, ‖w‖ ^ ((N.deg v : ℝ) / 6) = b := ⟨_, rfl⟩
  rw [hθ_eq] at hθ
  have hθ0 : 0 ≤ θ := by rw [← hθ_eq]; exact mul_nonneg (by positivity) (angle_nonneg z w)
  have hcθ : N.coneExp v * θ = angle z w := by rw [← hθ_eq, ← mul_assoc, hcd, one_mul]
  have hang : angle z w ≤ π := angle_le_pi z w
  have ha : 0 < a := by rw [← ha_eq]; exact Real.rpow_pos_of_pos (norm_pos_iff.2 hz) _
  have hb : 0 < b := by rw [← hb_eq]; exact Real.rpow_pos_of_pos (norm_pos_iff.2 hw) _
  have ha1 : a < √3 / 2 := by
    rw [← ha_eq, ← hzp, norm_starChart_rpow hN hL h3 hp]
    exact ENNReal.toReal_lt_of_lt_ofReal hp
  have hb1 : b < √3 / 2 := by
    rw [← hb_eq, ← hwq, norm_starChart_rpow hN hL h3 hq]
    exact ENNReal.toReal_lt_of_lt_ofReal hq
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℂ, ∀ t, u t = ↑a + ↑t * ((b : ℂ) * cexp (↑θ * I) - a) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ → ℂ, ∀ t, ζ t = cexp (↑(arg z) * I) * u t ^ (N.coneExp v : ℂ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → N.FlatPt, ∀ t, γ t = N.chartInv hN v (ζ t) := ⟨_, fun _ => rfl⟩
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      u t ≠ 0 ∧ 0 ≤ arg (u t) ∧ arg (u t) ≤ θ ∧ ‖u t‖ ≤ max a b := by
    rintro t ⟨ht0, ht1⟩
    rw [hu]
    exact segment_polar ha hb hθ0 hθ ht0 ht1
  have hζn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ζ t‖ < (√3 / 2) ^ N.coneExp v := by
    intro t ht
    rw [hζ, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_cpow_real]
    exact (Real.rpow_le_rpow (norm_nonneg _) (hseg t ht).2.2.2 hc.le).trans_lt
      (Real.rpow_lt_rpow (le_max_of_le_left ha.le) (max_lt ha1 hb1) hc)
  have hucont : Continuous u := by
    have hfun : u = fun t : ℝ => (a : ℂ) + ↑t * ((b : ℂ) * cexp (↑θ * I) - a) := funext hu
    rw [hfun]
    fun_prop
  have hζcont : ContinuousOn ζ (Set.Icc 0 1) := by
    have hfun : ζ = fun t => cexp (↑(arg z) * I) * u t ^ (N.coneExp v : ℂ) := funext hζ
    rw [hfun]
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have hslit : 0 ≤ (u t).re ∨ (u t).im ≠ 0 :=
      arg_lt_pi_iff.1 (lt_of_le_of_lt (hseg t ht).2.2.1 hθ)
    have hre : 0 < (N.coneExp v : ℂ).re := by rw [ofReal_re]; exact hc
    exact continuousAt_const.mul (ContinuousAt.comp (g := fun x : ℂ => x ^ (N.coneExp v : ℂ))
      (f := u) (continuousAt_cpow_const_of_re_pos hslit hre) hucont.continuousAt)
  have hγcont : ContinuousOn γ (Set.Icc 0 1) := by
    have hfun : γ = N.chartInv hN v ∘ ζ := funext hγ
    rw [hfun]
    exact (continuousOn_chartInv hN hL h3).comp hζcont fun t ht => mem_ball_zero_iff.2 (hζn t ht)
  have hγ0 : γ 0 = p := by
    have h0 : ζ 0 = N.starChart v p := by
      rw [hζ, hu, ofReal_zero, zero_mul, add_zero, ← ofReal_cpow ha.le, ← ha_eq,
        rpow_rpow_coneExp hN hL (norm_nonneg _), hzp]
      exact (mul_comm _ _).trans (norm_mul_exp_arg_mul_I z)
    rw [hγ, h0, chartInv_starChart hN hL h3 hp]
  have hγ1 : γ 1 = q := by
    have h1 : ζ 1 = N.starChart v q := by
      have e1 : u 1 = (b : ℂ) * cexp (↑θ * I) := by rw [hu]; push_cast; ring
      rw [hζ, e1, polar_cpow hb.le (by linarith) hθ.le, ← hb_eq,
        rpow_rpow_coneExp hN hL (norm_nonneg _), hcθ, hwq]
      have hzn : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
      apply mul_left_cancel₀ hzn
      have hz' := norm_mul_exp_arg_mul_I z
      linear_combination ((‖w‖ : ℂ) * cexp (↑(angle z w) * I)) * hz' - hccw
    rw [hγ, h1, chartInv_starChart hN hL h3 hq]
  have hbnd : ∀ r ∈ Set.Icc (0 : ℝ) 1, N.coneExp v * arg (u r) ≤ π := fun r hr =>
    (mul_le_mul_of_nonneg_left (hseg r hr).2.2.1 hc.le).trans (hcθ.trans_le hang)
  have hcov : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin (N.deg v),
      t ∈ Set.Icc (0 : ℝ) 1 ∩ ζ ⁻¹' N.chartSector v i := by
    intro t ht
    obtain ⟨k, hk, hks⟩ := exists_chartSector h3 (ζ t)
    exact ⟨⟨k, hk⟩, ht, hks⟩
  have hloc : ∀ i : Fin (N.deg v), ∀ s ∈ Set.Icc (0 : ℝ) 1 ∩ ζ ⁻¹' N.chartSector v i,
      ∀ t ∈ Set.Icc (0 : ℝ) 1 ∩ ζ ⁻¹' N.chartSector v i, s ≤ t →
      edist (γ s) (γ t) ≤ ENNReal.ofReal (‖(b : ℂ) * cexp (↑θ * I) - a‖ * (t - s)) := by
    rintro i s ⟨hs, hsA⟩ t ⟨ht, htA⟩ hst
    have hrot : ∀ r, ζ r * cexp (-(↑(2 * π * (i : ℕ) / N.deg v) * I)) =
        cexp (↑(arg z - 2 * π * (i : ℕ) / N.deg v) * I) * u r ^ (N.coneExp v : ℂ) := by
      intro r
      rw [hζ, mul_right_comm, ← exp_add]
      congr 2
      push_cast
      ring
    have hsA' : cexp (↑(arg z - 2 * π * (i : ℕ) / N.deg v) * I) * u s ^ (N.coneExp v : ℂ) ∈
        sec (2 * π / N.deg v) := by
      rw [← hrot]
      exact hsA
    have htA' : cexp (↑(arg z - 2 * π * (i : ℕ) / N.deg v) * I) * u t ^ (N.coneExp v : ℂ) ∈
        sec (2 * π / N.deg v) := by
      rw [← hrot]
      exact htA
    have hdiff : u t - u s = ((t - s : ℝ) : ℂ) * ((b : ℂ) * cexp (↑θ * I) - a) := by
      rw [hu, hu]
      push_cast
      ring
    apply le_of_eq
    rw [hγ, hγ, edist_chartInv_of_mem_chartSector hN hL h3 i.2 (hζn s hs) (hζn t ht) hsA htA,
      hrot, hrot, norm_sub_cpow_of_mem_sec h3 hcd _ (hseg s hs).1 (hseg t ht).1
        (mul_nonneg hc.le (hseg s hs).2.1) (mul_nonneg hc.le (hseg t ht).2.1) (hbnd s hs)
        (hbnd t ht) hsA' htA', norm_sub_rev (u s) (u t), hdiff, norm_mul,
      Complex.norm_of_nonneg (show (0 : ℝ) ≤ t - s by linarith), mul_comm (t - s)]
  have key := edist_le_of_cover (norm_nonneg _) hγcont
    (fun i : Fin (N.deg v) => Set.Icc (0 : ℝ) 1 ∩ ζ ⁻¹' N.chartSector v i)
    (fun i => hζcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_chartSector v i))
    hcov hloc
  rw [hγ0, hγ1] at key
  have hLeq : coneDist (N.deg v) z w = ‖(b : ℂ) * cexp (↑θ * I) - a‖ := by
    rw [coneDist_eq_lawCos, ha_eq, hb_eq, hθ_eq, min_eq_left hθ.le, ← lawCos_neg, ← zero_sub,
      lawCos_polar, norm_sub_rev (↑a * cexp (↑(0 : ℝ) * I)), ofReal_zero, zero_mul, exp_zero,
      mul_one]
  rw [hLeq]
  exact key

/-- **Upper bound** (spec §1.5, fix 1): the flat distance between two points of the chart ball at
`v` is at most the cone metric of their chart values. -/
theorem edist_le_coneDist (h : N.IsTriSurface) {v : Fin N.V} {p q : N.FlatPt}
    (hp : p ∈ (N.vertexChart h v).source) (hq : q ∈ (N.vertexChart h v).source) :
    edist p q ≤ ENNReal.ofReal (coneDist (N.deg v) (N.starChart v p) (N.starChart v q)) := by
  have hp' := mem_vertexChart_source.1 hp
  have hq' := mem_vertexChart_source.1 hq
  have hd := deg_pos h.1 (h.2.1 v)
  by_cases hz : N.starChart v p = 0
  · have hpv : p = N.vtxPt h.1 v := (vertexChart_eq_zero_iff h hp).1 hz
    rw [hz, coneDist_zero_left hd, norm_starChart_rpow h.1 (h.2.1 v) (h.2.2 v) hq',
      ENNReal.ofReal_toReal (ne_top_of_lt hq'), hpv]
  by_cases hw : N.starChart v q = 0
  · have hqv : q = N.vtxPt h.1 v := (vertexChart_eq_zero_iff h hq).1 hw
    rw [hw, coneDist_zero_right hd, norm_starChart_rpow h.1 (h.2.1 v) (h.2.2 v) hp',
      ENNReal.ofReal_toReal (ne_top_of_lt hp'), hqv, edist_comm]
  by_cases hπ : π ≤ (N.deg v : ℝ) / 6 * angle (N.starChart v p) (N.starChart v q)
  · rw [coneDist_of_pi_le hπ, norm_starChart_rpow h.1 (h.2.1 v) (h.2.2 v) hp',
      norm_starChart_rpow h.1 (h.2.1 v) (h.2.2 v) hq',
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_top_of_lt hp'), ENNReal.ofReal_toReal (ne_top_of_lt hq'),
      edist_comm (N.vtxPt h.1 v) p]
    exact edist_triangle _ _ _
  push Not at hπ
  rcases ccw_or_ccw hz hw with hccw | hccw
  · exact edist_le_coneDist_aux h.1 (h.2.1 v) (h.2.2 v) hp' hq' rfl rfl hz hw hπ hccw
  · rw [edist_comm, coneDist_comm]
    rw [angle_comm] at hπ hccw
    exact edist_le_coneDist_aux h.1 (h.2.1 v) (h.2.2 v) hq' hp' rfl rfl hw hz hπ hccw

/-! ## The lower bound and the ball -/

open Classical in
/-- **Lower bound** (spec §1.5, fix 2): the universal property of the flat metric applied to
`g x = min (coneDist (chart x) (chart q)) (√3/2 − r(q))` on the closed star and `√3/2 − r(q)` off
it, which is constant on the faces without `v`. -/
theorem min_le_edist (h : N.IsTriSurface) {v : Fin N.V} {p q : N.FlatPt}
    (hp : p ∈ (N.vertexChart h v).source) (hq : q ∈ (N.vertexChart h v).source) :
    ENNReal.ofReal (min (coneDist (N.deg v) (N.starChart v p) (N.starChart v q))
      (√3 / 2 - (edist (N.vtxPt h.1 v) q).toReal)) ≤ edist p q := by
  have hN := h.1
  have hL := h.2.1 v
  have h3 := h.2.2 v
  have hp' := mem_vertexChart_source.1 hp
  have hq' := mem_vertexChart_source.1 hq
  obtain ⟨w, hw⟩ : ∃ w, N.starChart v q = w := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, √3 / 2 - (edist (N.vtxPt h.1 v) q).toReal = M := ⟨_, rfl⟩
  rw [hw, hM]
  have hM0 : 0 ≤ M := by
    have := ENNReal.toReal_lt_of_lt_ofReal hq'
    rw [← hM]
    linarith
  have hwr : ‖w‖ ^ ((N.deg v : ℝ) / 6) = (edist (N.vtxPt h.1 v) q).toReal := by
    rw [← hw]
    exact norm_starChart_rpow hN hL h3 hq'
  obtain ⟨g, hg⟩ : ∃ g : N.Amb → ℝ, ∀ x, g x =
      if (∃ k < N.deg v, x ∈ N.faceSet (N.starFace v k))
      then min (coneDist (N.deg v) (N.starChartAmb v x) w) M else M := ⟨_, fun _ => rfl⟩
  have hg_star : ∀ {k}, k < N.deg v → ∀ {x}, x ∈ N.faceSet (N.starFace v k) →
      g x = min (coneDist (N.deg v) (N.sectorVal v k x) w) M := by
    intro k hk x hx
    rw [hg, if_pos ⟨k, hk, hx⟩, starChartAmb_eq hN hL h3 hk hx]
  have hg_link : ∀ x : N.Amb, x v = 0 → g x = M := by
    intro x hx0
    rw [hg]
    split_ifs with hS
    · obtain ⟨k, hk, hx⟩ := hS
      rw [starChartAmb_eq hN hL h3 hk hx]
      apply min_eq_right
      have h1 := abs_sub_le_coneDist (N.deg v) (N.sectorVal v k x) w
      rw [norm_sectorVal, rpow_coneExp_rpow hN hL (norm_nonneg _), hwr] at h1
      have h2 := norm_devPt_of_coord_zero hN hL hx hx0
      have h4 := le_abs_self (‖N.devPt v k x‖ - (edist (N.vtxPt h.1 v) q).toReal)
      rw [← hM]
      linarith
    · rfl
  have hD : ENNReal.ofReal |g p.pt - g q.pt| ≤ N.flatEDist p.pt q.pt := by
    refine le_flatEDist (d := fun x y => ENNReal.ofReal |g x - g y|) (fun x => ?_)
      (fun x y z => ?_) (fun x y hxy => ?_) p.pt q.pt
    · show ENNReal.ofReal |g x - g x| = 0
      rw [sub_self, abs_zero, ENNReal.ofReal_zero]
    · show ENNReal.ofReal |g x - g z| ≤ ENNReal.ofReal |g x - g y| + ENNReal.ofReal |g y - g z|
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    · show ENNReal.ofReal |g x - g y| ≤ edist x y
      obtain ⟨f, hf, hx, hy⟩ := hxy
      by_cases hv : v ∈ verts f
      · obtain ⟨k, hk, hfk⟩ := exists_starFace_of_mem hN hL hf hv
        rw [hfk] at hx hy
        rw [hg_star hk hx, hg_star hk hy, edist_dist]
        apply ENNReal.ofReal_le_ofReal
        refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
        rw [sub_self, abs_zero, max_eq_left (abs_nonneg _),
          ← coneDist_sectorVal hN hL h3 hx hy, abs_sub_le_iff]
        constructor
        · have := coneDist_triangle (N.deg v) (N.sectorVal v k x) (N.sectorVal v k y) w
          linarith
        · have := coneDist_triangle (N.deg v) (N.sectorVal v k y) (N.sectorVal v k x) w
          rw [coneDist_comm (N.deg v) (N.sectorVal v k y) (N.sectorVal v k x)] at this
          linarith
      · rw [hg_link x ((mem_faceSet_iff.1 hx).2.2 v hv),
          hg_link y ((mem_faceSet_iff.1 hy).2.2 v hv), sub_self, abs_zero, ENNReal.ofReal_zero]
        exact zero_le _
  obtain ⟨kp, hkp, hxp, -⟩ := mem_star_of_edist_lt hN hL hp'
  obtain ⟨kq, hkq, hxq, -⟩ := mem_star_of_edist_lt hN hL hq'
  have hgq : g q.pt = 0 := by
    rw [hg_star hkq hxq, ← starChartAmb_eq hN hL h3 hkq hxq]
    show min (coneDist (N.deg v) (N.starChart v q) w) M = 0
    rw [hw, coneDist_self, min_eq_left hM0]
  have hgp : g p.pt = min (coneDist (N.deg v) (N.starChart v p) w) M := by
    rw [hg_star hkp hxp, ← starChartAmb_eq hN hL h3 hkp hxp]
    rfl
  have hmin0 : 0 ≤ min (coneDist (N.deg v) (N.starChart v p) w) M :=
    le_min (coneDist_nonneg _ _ _) hM0
  calc ENNReal.ofReal (min (coneDist (N.deg v) (N.starChart v p) w) M)
      = ENNReal.ofReal |g p.pt - g q.pt| := by rw [hgp, hgq, sub_zero, abs_of_nonneg hmin0]
    _ ≤ N.flatEDist p.pt q.pt := hD
    _ = edist p q := rfl

/-- The flat distance is the cone metric when the cone metric is at most `√3/2 − r(q)`. -/
theorem edist_eq_coneDist (h : N.IsTriSurface) {v : Fin N.V} {p q : N.FlatPt}
    (hp : p ∈ (N.vertexChart h v).source) (hq : q ∈ (N.vertexChart h v).source)
    (hpq : coneDist (N.deg v) (N.starChart v p) (N.starChart v q) ≤
      √3 / 2 - (edist (N.vtxPt h.1 v) q).toReal) :
    edist p q = ENNReal.ofReal (coneDist (N.deg v) (N.starChart v p) (N.starChart v q)) := by
  refine le_antisymm (edist_le_coneDist h hp hq) ?_
  have := min_le_edist h hp hq
  rwa [min_eq_left hpq] at this

/-- On the flat ball of radius `√3/6` about `v` the flat distance is the cone metric
(`coneDist ≤ r(p) + r(q) < √3/3 < √3/2 − r(q)`). -/
theorem edist_eq_coneDist_of_lt (h : N.IsTriSurface) {v : Fin N.V} {p q : N.FlatPt}
    (hp : edist (N.vtxPt h.1 v) p < ENNReal.ofReal (√3 / 6))
    (hq : edist (N.vtxPt h.1 v) q < ENNReal.ofReal (√3 / 6)) :
    edist p q = ENNReal.ofReal (coneDist (N.deg v) (N.starChart v p) (N.starChart v q)) := by
  have hs := Real.sqrt_nonneg 3
  have h36 : ENNReal.ofReal (√3 / 6) ≤ ENNReal.ofReal (√3 / 2) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hp2 := hp.trans_le h36
  have hq2 := hq.trans_le h36
  refine edist_eq_coneDist h (mem_vertexChart_source.2 hp2) (mem_vertexChart_source.2 hq2) ?_
  have h1 := coneDist_le_add (N.deg v) (N.starChart v p) (N.starChart v q)
  rw [norm_starChart_rpow h.1 (h.2.1 v) (h.2.2 v) hp2,
    norm_starChart_rpow h.1 (h.2.1 v) (h.2.2 v) hq2] at h1
  have hrp := ENNReal.toReal_lt_of_lt_ofReal hp
  have hrq := ENNReal.toReal_lt_of_lt_ofReal hq
  linarith

/-- At a degree-six vertex the chart is an isometry on the flat ball of radius `√3/6`. -/
theorem edist_eq_of_deg_six (h : N.IsTriSurface) {v : Fin N.V} (h6 : N.deg v = 6)
    {p q : N.FlatPt} (hp : edist (N.vtxPt h.1 v) p < ENNReal.ofReal (√3 / 6))
    (hq : edist (N.vtxPt h.1 v) q < ENNReal.ofReal (√3 / 6)) :
    edist p q = edist (N.starChart v p) (N.starChart v q) := by
  rw [edist_eq_coneDist_of_lt h hp hq, h6, coneDist_six, edist_dist, dist_eq_norm]

/-- Fix 6: the flat distance is the cone metric on the flat ball of radius `√3/6` about `v`. -/
theorem edist_eq_coneDist_on_ball (h : N.IsTriSurface) (v : Fin N.V) :
    ∀ p ∈ Metric.eball (N.vtxPt h.1 v) (ENNReal.ofReal (√3 / 6)),
      ∀ q ∈ Metric.eball (N.vtxPt h.1 v) (ENNReal.ofReal (√3 / 6)),
        edist p q = ENNReal.ofReal (coneDist (N.deg v) (N.starChart v p) (N.starChart v q)) := by
  intro p hp q hq
  rw [Metric.mem_eball, edist_comm] at hp hq
  exact edist_eq_coneDist_of_lt h hp hq

/-- Fix 6: at a degree-six vertex the chart is an isometry of the flat ball of radius `√3/6`, as a
subtype, into `ℂ`. -/
theorem isometry_vertexChart_ball (h : N.IsTriSurface) {v : Fin N.V} (h6 : N.deg v = 6) :
    Isometry (fun p : Metric.eball (N.vtxPt h.1 v) (ENNReal.ofReal (√3 / 6)) =>
      N.vertexChart h v p) := by
  intro p q
  have hp := p.2
  have hq := q.2
  rw [Metric.mem_eball, edist_comm] at hp hq
  show edist (N.vertexChart h v p) (N.vertexChart h v q) = edist p q
  rw [Subtype.edist_eq, vertexChart_coe, edist_eq_of_deg_six h h6 hp hq]

end FixedSep
