import FixedSep.LatDev

/-!
# The cone charts (C4d, part 1)

The chart of (U3) at a cone point `o` of degree `d = N.deg o ≥ 3`, with `p = 6/d = N.coneExp o`. In B1c's
coordinate `ζ` at `o`, the cone chart is the lattice chart of the developed labelling `k = chartIdx o ζ` at the
developed position `(ζ e^{-2πik/d})^{d/6}`. In the regular coordinate `u₀ = ζ/p` of (U3) it is holomorphic and
injective on a disc: the hypotheses of `DiscBound.mobius_matching` at `x = 0`.

* `devLabel_secPt_le`, `devLabel_add_deg`, `latDev_rot`: on planar sectors `0` to `4` the developed labelling is a
  quadrant labelling whatever the degree of the centre; it is `d`-periodic in its rotation `k₀`; rotating the
  position by `ω^j` advances `k₀` by `j`;
* `coneChart`, `coneChart_eq_chartInv`, `coneChart_eq_sector'`: the cone chart; it equals B1c's inverse vertex
  chart on `‖ζ‖ < (√3/2)^p`, and the lattice chart of the labelling `n` at the position `(ζ e^{-2πin/d})^{d/6}` for
  every chart sector `n` containing `ζ`;
* `coneCen`, `coneChart_eq_cen`: the centred position `I (ζ e^{-i(2k+1)π/d})^{d/6}` in the labelling `k + d − 1`,
  valid while `ζ e^{-i(2k+1)π/d}` has argument in `(−3π/d, 3π/d)`; on chart sector `k` its argument lies in
  `[π/3, 2π/3]` (`norm_le_crdB_coneCen`), away from the ray where that labelling's planar sectors `5` and `0` meet;
* `upFaces`, `devLabel_arc_up`: on the lattice faces in the closed upper half-plane every developed labelling
  carries link arcs once its quadrant labels of norm `< M` have degree 6, whatever the degree of the centre;
* `deg_devQuad`, `deg_devLabel_cone`: if every vertex other than `o` within flat distance `R` of `o` has degree 6
  (`hcone`) and no quadrant label of norm `< R` is `o` (`hret`), every nonzero lattice point of norm `< R` has a
  label of degree 6, in every labelling;
* `devQuad_ne_of_injOn`: (hret) holds when the cone chart is injective on `ball 0 (R^p)` (`hemb`);
* `edist_vtxPt_coneChart_le`, `differentiableOn_coneChart`, `injOn_coneChart`: the flat distance from `o` is at
  most `‖ζ‖^{d/6}`; `f ∘ coneChart` is holomorphic, and with (hemb) injective, on `ball 0 (ρ^p)` when
  `ρ + 1 + √3/3 ≤ R` and the pole is at flat distance at least `R` from `o`;
* `cone_disc_of_disc`: `1 ≤ p`, and the same in `u₀`, on `ball 0 (ρ^p/p)`.
-/

set_option autoImplicit false

namespace FixedSep.ConeChart

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart LatDev
open scoped Real

variable {N : Net}

/-! ## The developed labelling on sectors `0` to `4`, and periodicity in the degree -/

/-- On the closed sectors `0` to `4` the developed labelling is the development of its quadrant,
with no hypothesis on the centre (only sector `5` closes up around it). -/
theorem devLabel_secPt_le {x₀ : Fin N.V} {k₀ : ℕ} (j : Fin 6) (hj : (j : ℕ) ≤ 4) (a b : ℕ) :
    devLabel N x₀ k₀ (secPt j a b) = devQuad N x₀ (k₀ + (j : ℕ)) a b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [secPt_zero_zero, devLabel_zero]
      exact (devQuad_zero_right (x₀ := x₀) (k := k₀ + (j : ℕ)) 0).symm
    · rw [secPt_zero_left, devLabel_secPt_pos (j + 1) hb 0, devQuad_zero_left, devQuad_zero_right,
        Fin.val_add_one]
      split_ifs with hj5
      · subst hj5
        simp at hj
      · rw [add_assoc]
  · exact devLabel_secPt_pos j ha b

theorem devRay_add_deg (hN : N.ClosedOriented) {x₀ : Fin N.V} (hL : N.linkCycleB x₀ = true)
    (k : ℕ) : devRay N x₀ (k + N.deg x₀) = devRay N x₀ k := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ =>
      show N.lv x₀ (k + N.deg x₀) = N.lv x₀ k
      rw [add_comm, lv_deg_add hN hL]
    | n + 2, ih =>
      show strNext N _ _ = strNext N _ _
      rw [ih n (by omega), ih (n + 1) (by omega)]

theorem devQuad_add_deg (hN : N.ClosedOriented) {x₀ : Fin N.V} (hL : N.linkCycleB x₀ = true)
    (k : ℕ) : devQuad N x₀ (k + N.deg x₀) = devQuad N x₀ k := by
  funext a b
  induction a generalizing b with
  | zero => rw [devQuad_zero_left, devQuad_zero_left,
      show k + N.deg x₀ + 1 = k + 1 + N.deg x₀ by omega, devRay_add_deg hN hL]
  | succ a iha =>
    induction b with
    | zero => rw [devQuad_zero_right, devQuad_zero_right, devRay_add_deg hN hL]
    | succ b ihb => rw [devQuad_succ_succ, devQuad_succ_succ, iha, ihb]

/-- The developed labelling is periodic in the degree of the centre. -/
theorem devLabel_add_deg (hN : N.ClosedOriented) {x₀ : Fin N.V} (hL : N.linkCycleB x₀ = true)
    (k₀ : ℕ) : devLabel N x₀ (k₀ + N.deg x₀) = devLabel N x₀ k₀ := by
  funext u
  have e : ∀ i : ℕ, devQuad N x₀ (k₀ + N.deg x₀ + i) = devQuad N x₀ (k₀ + i) := fun i => by
    rw [show k₀ + N.deg x₀ + i = k₀ + i + N.deg x₀ by omega, devQuad_add_deg hN hL]
  unfold devLabel
  rw [e 1, e 2, e 3, e 4, e 5, devQuad_add_deg hN hL]

theorem devLabel_mod (hN : N.ClosedOriented) {x₀ : Fin N.V} (hL : N.linkCycleB x₀ = true)
    (n : ℕ) : devLabel N x₀ (n % N.deg x₀) = devLabel N x₀ n := by
  conv_rhs => rw [← Nat.mod_add_div n (N.deg x₀)]
  generalize n / N.deg x₀ = q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, devLabel_add_deg hN hL, ih]

/-! ## Rotation -/

/-- `ω^j (s + t ω)` is the lattice point `secPt j a b` plus `ω^j` times the fractional part. -/
theorem latZ_secPt_add (j : Fin 6) (a b : ℕ) (u : ℂ) :
    ω ^ (j : ℕ) * (latPt a b + u) = latZ (secPt j a b) + ω ^ (j : ℕ) * u := by
  rw [latZ_secPt]
  ring

/-- **Rotation**: on the closed sector `0` of lattice coordinates, the developed labelling `k₀`
seen through `ω^j`, `j ≤ 4`, is the developed labelling `k₀ + j`. -/
theorem latDev_rot {x₀ : Fin N.V} {k₀ : ℕ} (j : Fin 6) (hj : (j : ℕ) ≤ 4) {z : ℂ}
    (hA : 0 ≤ crdA z) (hB : 0 ≤ crdB z) :
    latDev (devLabel N x₀ k₀) (ω ^ (j : ℕ) * z) = latDev (devLabel N x₀ (k₀ + j)) z := by
  set a := ⌊crdA z⌋₊
  set b := ⌊crdB z⌋₊
  have ha1 : (a : ℝ) ≤ crdA z := Nat.floor_le hA
  have ha2 : crdA z < a + 1 := Nat.lt_floor_add_one _
  have hb1 : (b : ℝ) ≤ crdB z := Nat.floor_le hB
  have hb2 : crdB z < b + 1 := Nat.lt_floor_add_one _
  set s := crdA z - a
  set t := crdB z - b
  have hz : z = latPt a b + ((s : ℂ) + (t : ℂ) * ω) := by
    conv_lhs => rw [eq_crd z]
    rw [latPt_natCast]
    simp only [s, t]
    push_cast
    ring
  have hj0 : (j : ℕ) ≠ 5 := by omega
  by_cases hst : s + t ≤ 1
  · have hu : (s : ℂ) + (t : ℂ) * ω ∈ stdTri :=
      mem_stdTri_iff_crd.2 (by rw [crdA_mk, crdB_mk]; exact ⟨by linarith, by linarith, hst⟩)
    have e1 : ω ^ (j : ℕ) * z = latZ (secPt j a b) + ω ^ (j : ℕ) * ((s : ℂ) + (t : ℂ) * ω) := by
      rw [hz, latZ_secPt_add]
    have e2 : z = latZ (secPt 0 a b) + ω ^ ((0 : Fin 6) : ℕ) * ((s : ℂ) + (t : ℂ) * ω) := by
      rw [← latZ_secPt_add, Fin.val_zero, pow_zero, one_mul, ← hz]
    rw [e1, latDev_sector_faceMap _ _ _ hu]
    conv_rhs => rw [e2, latDev_sector_faceMap _ _ _ hu]
    rw [secPt_succ_left, secPt_succ_right, secPt_succ_left, secPt_succ_right,
      devLabel_secPt_le j hj, devLabel_secPt_le j hj, devLabel_secPt_le j hj,
      devLabel_secPt_le 0 (by norm_num), devLabel_secPt_le 0 (by norm_num),
      devLabel_secPt_le 0 (by norm_num)]
    simp
  · push Not at hst
    have hu : ((s + t - 1 : ℝ) : ℂ) + ((1 - s : ℝ) : ℂ) * ω ∈ stdTri :=
      mem_stdTri_iff_crd.2 (by rw [crdA_mk, crdB_mk]; exact ⟨by linarith, by linarith, by linarith⟩)
    have hzd : latPt a b + ((s : ℂ) + (t : ℂ) * ω) =
        latPt ((a + 1 : ℕ) : ℤ) b + ω * (((s + t - 1 : ℝ) : ℂ) + ((1 - s : ℝ) : ℂ) * ω) := by
      unfold latPt
      push_cast
      linear_combination (-(1 - (s : ℂ))) * ω_sq
    have e1 : ω ^ (j : ℕ) * z = latZ (secPt j (a + 1) b) +
        ω ^ ((j + 1 : Fin 6) : ℕ) * (((s + t - 1 : ℝ) : ℂ) + ((1 - s : ℝ) : ℂ) * ω) := by
      rw [ω_pow_fin_succ, latZ_secPt, hz, hzd]
      ring
    have e2 : z = latZ (secPt 0 (a + 1) b) +
        ω ^ (((0 : Fin 6) + 1 : Fin 6) : ℕ) * (((s + t - 1 : ℝ) : ℂ) + ((1 - s : ℝ) : ℂ) * ω) := by
      rw [ω_pow_fin_succ, latZ_secPt, Fin.val_zero]
      conv_lhs => rw [hz, hzd]
      ring
    rw [e1, latDev_sector_faceMap _ _ _ hu]
    conv_rhs => rw [e2, latDev_sector_faceMap _ _ _ hu]
    rw [secPt_succ_right, secPt_down_corner, secPt_succ_right, secPt_down_corner,
      devLabel_secPt_le j hj, devLabel_secPt_le j hj, devLabel_secPt_le j hj,
      devLabel_secPt_le 0 (by norm_num), devLabel_secPt_le 0 (by norm_num),
      devLabel_secPt_le 0 (by norm_num)]
    simp

/-- The lattice chart through two labellings agreeing at the origin. -/
theorem latChart_eq_of_latDev_eq (hN : N.ClosedOriented) {φ ψ : ℤ × ℤ → Fin N.V} {z z' : ℂ}
    (h0 : φ (0, 0) = ψ (0, 0)) (h : latDev φ z = latDev ψ z') :
    latChart hN φ z = latChart hN ψ z' := by
  by_cases hs : latDev φ z ∈ N.surface
  · apply FlatPt.ext
    rw [latChart_pt hN φ hs, latChart_pt hN ψ (h ▸ hs), h]
  · unfold latChart
    rw [dif_neg hs, dif_neg (h ▸ hs), h0]

theorem latDev_rot_one {x₀ : Fin N.V} {k₀ : ℕ} {z : ℂ} (hA : 0 ≤ crdA z) (hB : 0 ≤ crdB z) :
    latDev (devLabel N x₀ k₀) (ω * z) = latDev (devLabel N x₀ (k₀ + 1)) z := by
  simpa using latDev_rot (x₀ := x₀) (k₀ := k₀) 1 (by norm_num) hA hB

theorem latDev_rot_two {x₀ : Fin N.V} {k₀ : ℕ} {z : ℂ} (hA : 0 ≤ crdA z) (hB : 0 ≤ crdB z) :
    latDev (devLabel N x₀ k₀) (ω ^ 2 * z) = latDev (devLabel N x₀ (k₀ + 2)) z := by
  simpa using latDev_rot (x₀ := x₀) (k₀ := k₀) 2 (by norm_num) hA hB

/-- A point of argument in `[0, π/3]` has nonnegative lattice coordinates. -/
theorem crd_nonneg_of_polar {r α : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ α) (h1 : α ≤ π / 3) :
    0 ≤ crdA ((r : ℂ) * cexp (↑α * I)) ∧ 0 ≤ crdB ((r : ℂ) * cexp (↑α * I)) := by
  have hm := polar_mem_sec hr (by linarith [Real.pi_pos]) h0 h1
  obtain ⟨him, hcs⟩ := hm
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three] at hcs
  have h3 : 0 < √3 := by positivity
  refine ⟨?_, ?_⟩
  · unfold crdA
    rw [sub_nonneg, div_le_iff₀ h3]
    nlinarith [sqrt3_mul_self]
  · unfold crdB
    positivity

/-! ## The cone chart -/

/-- The developed position of `ζ` in chart sector `k` at `o`: `(ζ e^{-2πik/d})^{d/6}`. -/
def conePos (N : Net) (o : Fin N.V) (k : ℕ) (ζ : ℂ) : ℂ :=
  (ζ * cexp (-(↑(2 * π * k / N.deg o) * I))) ^ ((N.deg o : ℂ) / 6)

/-- **The cone chart** at `o`: in the chart sector `k = chartIdx o ζ`, the lattice chart of the
developed labelling `k` at the developed position. -/
def coneChart (N : Net) (hN : N.ClosedOriented) (o : Fin N.V) (ζ : ℂ) : N.FlatPt :=
  latChart hN (devLabel N o (N.chartIdx o ζ)) (conePos N o (N.chartIdx o ζ) ζ)

theorem devLabel_zero_zero {x₀ : Fin N.V} (m m' : ℕ) :
    devLabel N x₀ m (0, 0) = devLabel N x₀ m' (0, 0) :=
  (devLabel_zero (k₀ := m)).trans devLabel_zero.symm

/-- On the standard triangle the developed labelling `k` is the `k`-th star face. -/
theorem latDev_devLabel_stdTri {o : Fin N.V} (k : ℕ) {u : ℂ} (hu : u ∈ stdTri) :
    latDev (devLabel N o k) u = N.faceMap (N.starFace o k) u := by
  have e := latDev_sector_faceMap (devLabel N o k) 0 0 hu
  rw [latZ_zero, zero_add, Fin.val_zero, pow_zero, one_mul] at e
  rw [e]
  have h0 : (0 : ℤ × ℤ) + ustep 0 = secPt 0 1 0 := by simp [secPt]
  have h1 : (0 : ℤ × ℤ) + ustep (0 + 1) = secPt 1 1 0 := by simp [secPt]
  rw [h0, h1, devLabel_secPt_le 0 (by norm_num), devLabel_secPt_le 1 (by norm_num), devLabel_zero]
  simp [Net.starFace, devQuad_zero_right, devRay]

/-- **On the chart disc the cone chart is B1c's inverse chart.** -/
theorem coneChart_eq_chartInv (h : N.IsTriSurface) {o : Fin N.V} {ζ : ℂ}
    (hζ : ‖ζ‖ < (√3 / 2) ^ N.coneExp o) : coneChart N h.1 o ζ = N.chartInv h.1 o ζ := by
  obtain ⟨-, -, hu, -, -⟩ := chartInvAmb_spec (h.2.2 o) hζ
  have hu' : conePos N o (N.chartIdx o ζ) ζ ∈ stdTri := hu
  have hs := chartInvAmb_mem_surface h.1 (h.2.1 o) (h.2.2 o) hζ
  have e : latDev (devLabel N o (N.chartIdx o ζ)) (conePos N o (N.chartIdx o ζ) ζ) =
      N.chartInvAmb o ζ := by
    rw [latDev_devLabel_stdTri _ hu']
    rfl
  apply FlatPt.ext
  unfold coneChart
  rw [latChart_pt h.1 _ (e ▸ hs), chartInv_pt h.1 (h.2.1 o) (h.2.2 o) hζ, e]

open Classical in
/-- **The sector form**: in any chart sector `j < d` containing `ζ`. -/
theorem coneChart_eq_sector (h : N.IsTriSurface) {o : Fin N.V} {j : ℕ} (hj : j < N.deg o)
    {ζ : ℂ} (hζ : ζ ∈ N.chartSector o j) :
    coneChart N h.1 o ζ = latChart h.1 (devLabel N o j) (conePos N o j ζ) := by
  have hN := h.1
  have hL := h.2.1 o
  have h3 := h.2.2 o
  have hex : ∃ k, k < N.deg o ∧ ζ ∈ N.chartSector o k := ⟨j, hj, hζ⟩
  have hidx : N.chartIdx o ζ = Nat.find hex := by
    unfold Net.chartIdx
    rw [dif_pos hex]
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ j := Nat.find_min' hex ⟨hj, hζ⟩
  unfold coneChart
  rw [hidx]
  generalize Nat.find hex = i at hspec hle ⊢
  obtain ⟨hid, hζi⟩ := hspec
  rcases hle.lt_or_eq with hij | rfl
  swap
  · rfl
  have hd0 : (0 : ℝ) < N.deg o := by exact_mod_cast deg_pos hN hL
  have hc : ((N.deg o : ℂ) / 6) = (((N.deg o : ℝ) / 6 : ℝ) : ℂ) := by push_cast; ring
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · have h6 : ((N.deg o : ℂ) / 6) ≠ 0 := by rw [hc]; exact ofReal_ne_zero.2 (by positivity)
    unfold conePos
    simp only [zero_mul, zero_cpow h6]
    refine latChart_eq_of_latDev_eq hN (devLabel_zero_zero _ _) ?_
    rw [← latZ_zero, latDev_latZ, latDev_latZ, devLabel_zero, devLabel_zero]
  have hπ := Real.pi_pos
  have hd : (3 : ℝ) ≤ N.deg o := by exact_mod_cast h3
  have hpow : ∀ r : ℝ, 0 ≤ r → ((r : ℂ) * cexp (↑(2 * π / N.deg o) * I)) ^ ((N.deg o : ℂ) / 6) =
      ω * ↑(r ^ ((N.deg o : ℝ) / 6)) := by
    intro r hr
    rw [hc, polar_cpow hr (by linarith [show 0 < 2 * π / N.deg o by positivity])
      (by rw [div_le_iff₀ hd0]; nlinarith),
      show (N.deg o : ℝ) / 6 * (2 * π / N.deg o) = π / 3 by field_simp; ring, ← ω₆_eq, mul_comm]
    rfl
  have hpow0 : ∀ r : ℝ, 0 ≤ r → ((r : ℂ)) ^ ((N.deg o : ℂ) / 6) = ↑(r ^ ((N.deg o : ℝ) / 6)) := by
    intro r hr
    rw [hc, ← ofReal_cpow hr]
  have hr0 : 0 ≤ ‖ζ‖ ^ ((N.deg o : ℝ) / 6) := Real.rpow_nonneg (norm_nonneg ζ) _
  have hA : 0 ≤ crdA ((‖ζ‖ ^ ((N.deg o : ℝ) / 6) : ℝ) : ℂ) := by simp [crdA, hr0]
  have hB : 0 ≤ crdB ((‖ζ‖ ^ ((N.deg o : ℝ) / 6) : ℝ) : ℂ) := by simp [crdB]
  rcases chartSector_inter h3 hij hj hζ0 hζi hζ with ⟨rfl, hi', hj'⟩ | ⟨rfl, rfl, hi', hj'⟩
  · unfold conePos
    rw [hi', hj', hpow _ (norm_nonneg _), hpow0 _ (norm_nonneg _)]
    exact latChart_eq_of_latDev_eq hN (devLabel_zero_zero _ _) (latDev_rot_one hA hB)
  · unfold conePos
    rw [hi', hj', hpow _ (norm_nonneg _), hpow0 _ (norm_nonneg _)]
    symm
    refine latChart_eq_of_latDev_eq hN (devLabel_zero_zero _ _) ?_
    rw [latDev_rot_one hA hB, show N.deg o - 1 + 1 = 0 + N.deg o by omega, devLabel_add_deg hN hL]

theorem cexp_sector_mod {d : ℕ} (n : ℕ) :
    cexp (-(↑(2 * π * ((n % d : ℕ) : ℝ) / d) * I)) = cexp (-(↑(2 * π * (n : ℝ) / d) * I)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨q, hq⟩ : ∃ q : ℕ, n = n % d + d * q := ⟨n / d, (Nat.mod_add_div n d).symm⟩
  have e : (n : ℝ) = ((n % d : ℕ) : ℝ) + d * (q : ℝ) := by exact_mod_cast hq
  have key : -(↑(2 * π * (n : ℝ) / d) * I) =
      -(↑(2 * π * ((n % d : ℕ) : ℝ) / d) * I) + ((-(q : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
    rw [e]
    push_cast
    field_simp
    ring
  rw [key, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

theorem chartSector_mod {o : Fin N.V} (n : ℕ) {ζ : ℂ} :
    ζ ∈ N.chartSector o (n % N.deg o) ↔ ζ ∈ N.chartSector o n := by
  unfold Net.chartSector
  simp only [Set.mem_setOf_eq]
  rw [cexp_sector_mod]

theorem conePos_mod (o : Fin N.V) (n : ℕ) (ζ : ℂ) :
    conePos N o (n % N.deg o) ζ = conePos N o n ζ := by
  unfold conePos
  rw [cexp_sector_mod]

/-- The sector form for every index (taken modulo `d`). -/
theorem coneChart_eq_sector' (h : N.IsTriSurface) {o : Fin N.V} {n : ℕ} {ζ : ℂ}
    (hζ : ζ ∈ N.chartSector o n) :
    coneChart N h.1 o ζ = latChart h.1 (devLabel N o n) (conePos N o n ζ) := by
  have hd := deg_pos h.1 (h.2.1 o)
  rw [coneChart_eq_sector h (Nat.mod_lt n hd) ((chartSector_mod n).2 hζ), conePos_mod,
    devLabel_mod h.1 (h.2.1 o)]

/-! ## The centred form -/

theorem cexp_angle_eq {a b : ℝ} (n : ℤ) (h : a = b + n * (2 * π)) :
    cexp (↑a * I) = cexp (↑b * I) := by
  rw [h, show ((b + n * (2 * π) : ℝ) : ℂ) * I = ↑b * I + (n : ℂ) * (2 * π * I) by push_cast; ring,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one]

theorem I_mul_polar (r a : ℝ) : I * ((r : ℂ) * cexp (↑a * I)) = ↑r * cexp (↑(π / 2 + a) * I) := by
  rw [ofReal_add, add_mul, exp_add, show ((π / 2 : ℝ) : ℂ) * I = ↑π / 2 * I by push_cast; ring,
    exp_pi_div_two_mul_I]
  ring

theorem ω_mul_polar (r a : ℝ) : ω * ((r : ℂ) * cexp (↑a * I)) = ↑r * cexp (↑(π / 3 + a) * I) := by
  have hω : (ω : ℂ) = cexp (↑(π / 3) * I) := ω₆_eq
  rw [ofReal_add, add_mul, exp_add, ← hω]
  ring

theorem ω_sq_mul_polar (r a : ℝ) :
    ω ^ 2 * ((r : ℂ) * cexp (↑a * I)) = ↑r * cexp (↑(2 * π / 3 + a) * I) := by
  rw [sq, mul_assoc, ω_mul_polar, ω_mul_polar, show π / 3 + (π / 3 + a) = 2 * π / 3 + a by ring]

/-- Rotating by `-φ`, in polar form about the argument after rotating by `-θ`. -/
theorem rot_polar (ζ : ℂ) (θ φ : ℝ) : ζ * cexp (-(↑φ * I)) =
    ↑‖ζ‖ * cexp (↑(arg (ζ * cexp (-(↑θ * I))) + (θ - φ)) * I) := by
  have hn : ‖ζ * cexp (-(↑θ * I))‖ = ‖ζ‖ := by
    rw [norm_mul, show -(↑θ * I) = ↑(-θ) * I by push_cast; ring, norm_exp_ofReal_mul_I, mul_one]
  have e : ζ * cexp (-(↑φ * I)) = ζ * cexp (-(↑θ * I)) * cexp (↑(θ - φ) * I) := by
    rw [mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  rw [e, mul_exp_eq_polar, hn]

/-- In polar form: if `ζ e^{-2πin/d} = r e^{iα}` with `α ∈ [0, 2π/d]`, then `ζ` lies in chart
sector `n` and its developed position there is `r^{d/6} e^{iαd/6}`. -/
theorem sector_polar {o : Fin N.V} (h3 : 3 ≤ N.deg o) {n : ℕ} {ζ : ℂ} {r α : ℝ} (hr : 0 ≤ r)
    (h0 : 0 ≤ α) (h1 : α ≤ 2 * π / N.deg o)
    (he : ζ * cexp (-(↑(2 * π * n / N.deg o) * I)) = ↑r * cexp (↑α * I)) :
    ζ ∈ N.chartSector o n ∧
      conePos N o n ζ = ↑(r ^ ((N.deg o : ℝ) / 6)) * cexp (↑((N.deg o : ℝ) / 6 * α) * I) := by
  have hd : (3 : ℝ) ≤ N.deg o := by exact_mod_cast h3
  have hd0 : (0 : ℝ) < N.deg o := by linarith
  have hπ := Real.pi_pos
  have hα : 2 * π / N.deg o ≤ π := by rw [div_le_iff₀ hd0]; nlinarith
  refine ⟨?_, ?_⟩
  · unfold Net.chartSector
    rw [Set.mem_setOf_eq, he]
    exact polar_mem_sec hr hα h0 h1
  · unfold conePos
    rw [he, show ((N.deg o : ℂ) / 6) = (((N.deg o : ℝ) / 6 : ℝ) : ℂ) by push_cast; ring,
      polar_cpow hr (by linarith) (by linarith)]

/-- The centred position for chart sector `k`: `i (ζ e^{-iθ_k})^{d/6}`, `θ_k = (2k+1)π/d` the
sector's middle direction. With the labelling `k + d − 1` it covers the chart sectors `k − 1`, `k`,
`k + 1` (planar sectors `0`, `1`, `2`), away from that labelling's slit. -/
def coneCen (N : Net) (o : Fin N.V) (k : ℕ) (ζ : ℂ) : ℂ :=
  I * (ζ * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))) ^ ((N.deg o : ℂ) / 6)

/-- **The centred form** of the cone chart, where `ζ e^{-iθ_k}` has argument in `(−3π/d, 3π/d)`. -/
theorem coneChart_eq_cen (h : N.IsTriSurface) {o : Fin N.V} (k : ℕ) {ζ : ℂ}
    (h1 : -(3 * π / N.deg o) < arg (ζ * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))))
    (h2 : arg (ζ * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))) < 3 * π / N.deg o) :
    coneChart N h.1 o ζ = latChart h.1 (devLabel N o (k + N.deg o - 1)) (coneCen N o k ζ) := by
  have hN := h.1
  have hL := h.2.1 o
  have h3 := h.2.2 o
  have hd : (3 : ℝ) ≤ N.deg o := by exact_mod_cast h3
  have hd0 : (0 : ℝ) < N.deg o := by linarith
  have hπ := Real.pi_pos
  have hr : 0 ≤ ‖ζ‖ := norm_nonneg ζ
  have hrc : 0 ≤ ‖ζ‖ ^ ((N.deg o : ℝ) / 6) := Real.rpow_nonneg hr _
  have hc : ((N.deg o : ℂ) / 6) = (((N.deg o : ℝ) / 6 : ℝ) : ℂ) := by push_cast; ring
  have hrot := rot_polar ζ ((2 * k + 1) * π / N.deg o)
  have e2 : 2 * π / N.deg o = 2 * (π / N.deg o) := by ring
  have e3 : 3 * π / N.deg o = 3 * (π / N.deg o) := by ring
  have h3π : 3 * (π / N.deg o) ≤ π := by rw [← e3, div_le_iff₀ hd0]; nlinarith
  generalize arg (ζ * cexp (-(↑((2 * (k : ℝ) + 1) * π / N.deg o) * I))) = β at h1 h2 hrot
  have h2d : β * N.deg o < 3 * π := (lt_div_iff₀ hd0).1 h2
  rw [e3] at h1 h2
  have hcen : coneCen N o k ζ =
      ↑(‖ζ‖ ^ ((N.deg o : ℝ) / 6)) * cexp (↑(π / 2 + (N.deg o : ℝ) / 6 * β) * I) := by
    unfold coneCen
    rw [hrot, sub_self, add_zero, hc, polar_cpow hr (by linarith) (by linarith), I_mul_polar]
  rcases le_or_gt β (-(π / N.deg o)) with hb | hb
  · -- chart sector `k + d − 1` (planar sector `0` of the labelling)
    have he : ζ * cexp (-(↑(2 * π * ((k + N.deg o - 1 : ℕ) : ℝ) / N.deg o) * I)) =
        ↑‖ζ‖ * cexp (↑(β + 3 * (π / N.deg o)) * I) := by
      rw [hrot]
      congr 1
      refine cexp_angle_eq (-1) ?_
      rw [Nat.cast_sub (by omega)]
      push_cast
      field_simp
      ring
    obtain ⟨hmem, hpos⟩ := sector_polar h3 hr (by linarith) (by rw [e2]; linarith) he
    rw [coneChart_eq_sector' h hmem, hpos, hcen,
      show (N.deg o : ℝ) / 6 * (β + 3 * (π / N.deg o)) = π / 2 + (N.deg o : ℝ) / 6 * β by
        (field_simp; ring)]
  rcases le_or_gt β (π / N.deg o) with hb' | hb'
  · -- chart sector `k` (planar sector `1`)
    have he : ζ * cexp (-(↑(2 * π * (k : ℝ) / N.deg o) * I)) =
        ↑‖ζ‖ * cexp (↑(β + π / N.deg o) * I) := by
      rw [hrot]
      congr 1
      refine cexp_angle_eq 0 ?_
      push_cast
      field_simp
      ring
    obtain ⟨hmem, hpos⟩ := sector_polar h3 hr (by linarith) (by rw [e2]; linarith) he
    have hbd : β * N.deg o ≤ π := (le_div_iff₀ hd0).1 hb'
    have hα : (N.deg o : ℝ) / 6 * (β + π / N.deg o) ≤ π / 3 := by
      have e : (N.deg o : ℝ) / 6 * (β + π / N.deg o) = (β * N.deg o + π) / 6 := by
        field_simp
      rw [e]
      linarith
    have hα0 : 0 ≤ (N.deg o : ℝ) / 6 * (β + π / N.deg o) :=
      mul_nonneg (by positivity) (by linarith)
    obtain ⟨hA, hB⟩ := crd_nonneg_of_polar hrc hα0 hα
    rw [← hpos] at hA hB
    have hcen' : coneCen N o k ζ = ω * conePos N o k ζ := by
      rw [hcen, hpos, ω_mul_polar,
        show π / 3 + (N.deg o : ℝ) / 6 * (β + π / N.deg o) = π / 2 + (N.deg o : ℝ) / 6 * β by
          (field_simp; ring)]
    rw [coneChart_eq_sector' h hmem]
    refine latChart_eq_of_latDev_eq hN (devLabel_zero_zero _ _) ?_
    rw [hcen', latDev_rot_one hA hB, show k + N.deg o - 1 + 1 = k + N.deg o by omega,
      devLabel_add_deg hN hL]
  · -- chart sector `k + 1` (planar sector `2`)
    have he : ζ * cexp (-(↑(2 * π * ((k + 1 : ℕ) : ℝ) / N.deg o) * I)) =
        ↑‖ζ‖ * cexp (↑(β - π / N.deg o) * I) := by
      rw [hrot]
      congr 1
      refine cexp_angle_eq 0 ?_
      push_cast
      field_simp
      ring
    obtain ⟨hmem, hpos⟩ := sector_polar h3 hr (by linarith) (by rw [e2]; linarith) he
    have hα : (N.deg o : ℝ) / 6 * (β - π / N.deg o) ≤ π / 3 := by
      have e : (N.deg o : ℝ) / 6 * (β - π / N.deg o) = (β * N.deg o - π) / 6 := by
        field_simp
      rw [e]
      linarith
    have hα0 : 0 ≤ (N.deg o : ℝ) / 6 * (β - π / N.deg o) :=
      mul_nonneg (by positivity) (by linarith)
    obtain ⟨hA, hB⟩ := crd_nonneg_of_polar hrc hα0 hα
    rw [← hpos] at hA hB
    have hcen' : coneCen N o k ζ = ω ^ 2 * conePos N o (k + 1) ζ := by
      rw [hcen, hpos, ω_sq_mul_polar,
        show 2 * π / 3 + (N.deg o : ℝ) / 6 * (β - π / N.deg o) = π / 2 + (N.deg o : ℝ) / 6 * β by
          (field_simp; ring)]
    rw [coneChart_eq_sector' h hmem]
    refine latChart_eq_of_latDev_eq hN (devLabel_zero_zero _ _) ?_
    rw [hcen', latDev_rot_two hA hB, show k + N.deg o - 1 + 2 = k + 1 + N.deg o by omega,
      devLabel_add_deg hN hL]

/-! ## The upper region -/

/-- Every lattice face with its corners in the closed upper half-plane is the up or the down face of
a quadrant square of a sector `j ≤ 2`. -/
theorem exists_qFace_up {F : LatFace} (hF : IsLatFace F) (hup : ∀ i, 0 ≤ (corner F i).2) :
    ∃ (j : Fin 6) (a b : ℕ), (j : ℕ) ≤ 2 ∧
      (F = (sector (secPt j a b) j).1 ∨ F = (sector (secPt j (a + 1) b) (j + 1)).1) := by
  obtain ⟨p, r, rfl | rfl⟩ := hF
  · have hr : 0 ≤ r := by simpa [upFace] using hup 0
    rcases le_or_gt 0 p with hp | hp
    · exact ⟨0, p.toNat, r.toNat, by decide, Or.inl (by
        simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩
    · rcases le_or_gt 0 (p + r) with hpr | hpr
      · exact ⟨1, (r + p).toNat, (-p - 1).toNat, by decide, Or.inr (by
          simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩
      · exact ⟨2, r.toNat, (-p - r - 1).toNat, by decide, Or.inl (by
          simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩
  · have hr : 0 ≤ r := by simpa [downFace] using hup 0
    rcases le_or_gt 0 p with hp | hp
    · exact ⟨0, p.toNat, r.toNat, by decide, Or.inr (by
        simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩
    · rcases le_or_gt (-1) (p + r) with hpr | hpr
      · exact ⟨1, (r + p + 1).toNat, (-p - 1).toNat, by decide, Or.inl (by
          simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩
      · exact ⟨2, r.toNat, (-p - r - 2).toNat, by decide, Or.inr (by
          simp [secPt, ustep, sector, upFace, downFace, Prod.ext_iff]; omega)⟩

/-- Every nonzero lattice point is `secPt j a b` with `a ≥ 1` (the case split of `devLabel`). -/
theorem exists_secPt_pos {u : ℤ × ℤ} (hu : u ≠ 0) :
    ∃ (j : Fin 6) (a b : ℕ), 1 ≤ a ∧ u = secPt j a b := by
  obtain ⟨x, y⟩ := u
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hu (by rw [hc.1, hc.2]; rfl)
  by_cases c1 : 1 ≤ x ∧ 0 ≤ y
  · exact ⟨0, x.toNat, y.toNat, by omega, by simp [secPt, ustep, Prod.ext_iff]; omega⟩
  by_cases c2 : x ≤ 0 ∧ 1 ≤ x + y
  · exact ⟨1, (x + y).toNat, (-x).toNat, by omega, by simp [secPt, ustep, Prod.ext_iff]; omega⟩
  by_cases c3 : 1 ≤ y ∧ x + y ≤ 0
  · exact ⟨2, y.toNat, (-x - y).toNat, by omega, by simp [secPt, ustep, Prod.ext_iff]; omega⟩
  by_cases c4 : x ≤ -1 ∧ y ≤ 0
  · exact ⟨3, (-x).toNat, (-y).toNat, by omega, by simp [secPt, ustep, Prod.ext_iff]; omega⟩
  by_cases c5 : 0 ≤ x ∧ x + y ≤ -1
  · exact ⟨4, (-x - y).toNat, x.toNat, by omega, by simp [secPt, ustep, Prod.ext_iff]; omega⟩
  have c6 : y ≤ -1 ∧ 0 ≤ x + y := by omega
  exact ⟨5, (-y).toNat, (x + y).toNat, by omega, by simp [secPt, ustep, Prod.ext_iff]; omega⟩

/-- The second lattice coordinate of a convex combination of the corners. -/
theorem crdB_inLatFace {F : LatFace} {z : ℂ} (hz : InLatFace F z) :
    ∃ l : Fin 3 → ℝ, (∀ i, 0 ≤ l i) ∧ l 0 + l 1 + l 2 = 1 ∧
      crdB z = l 0 * (corner F 0).2 + l 1 * (corner F 1).2 + l 2 * (corner F 2).2 := by
  obtain ⟨l, hl0, hl1, rfl⟩ := hz
  refine ⟨l, hl0, by rwa [Fin.sum_univ_three] at hl1, ?_⟩
  rw [Fin.sum_univ_three, crdB_add, crdB_add, crdB_ofReal_mul, crdB_ofReal_mul, crdB_ofReal_mul,
    crdB_latZ, crdB_latZ, crdB_latZ]

/-- A lattice face containing a point of the open upper half-plane has its corners in the closed
upper half-plane. -/
theorem corner_up_of_inLatFace {F : LatFace} (hF : IsLatFace F) {z : ℂ} (hz : InLatFace F z)
    (hz0 : 0 < crdB z) (i : Fin 3) : 0 ≤ (corner F i).2 := by
  obtain ⟨l, hl0, hl1, hB⟩ := crdB_inLatFace hz
  have h0 := hl0 0
  have h1 := hl0 1
  have h2 := hl0 2
  obtain ⟨p, r, rfl | rfl⟩ := hF
  · have hr : 0 ≤ r := by
      by_contra hc
      have hr' : (r : ℝ) ≤ -1 := by exact_mod_cast (show r ≤ -1 by omega)
      have e : crdB z = r + l 2 := by
        rw [hB]
        simp only [corner_zero, corner_one, corner_two, upFace]
        push_cast
        linear_combination (r : ℝ) * hl1
      linarith
    fin_cases i <;> simp [upFace] <;> omega
  · have hr : 0 ≤ r := by
      by_contra hc
      have hr' : (r : ℝ) ≤ -1 := by exact_mod_cast (show r ≤ -1 by omega)
      have e : crdB z = r + l 1 + l 2 := by
        rw [hB]
        simp only [corner_zero, corner_one, corner_two, downFace]
        push_cast
        linear_combination (r : ℝ) * hl1
      linarith
    fin_cases i <;> simp [downFace] <;> omega

/-- The lattice faces with their corners in the closed upper half-plane meeting the open disc of
radius `M`. -/
def upFaces (M : ℝ) : Set LatFace :=
  {F | IsLatFace F ∧ (∀ i, 0 ≤ (corner F i).2) ∧ ∃ z, InLatFace F z ∧ ‖z‖ < M}

/-- The lattice faces with their corners in the closed upper half-plane and in the open disc of
radius `M`. -/
def upDiscFaces (M : ℝ) : Set LatFace :=
  {F | IsLatFace F ∧ ∀ i, 0 ≤ (corner F i).2 ∧ ‖latZ (corner F i)‖ < M}

theorem upDiscFaces_subset_upFaces (M : ℝ) : upDiscFaces M ⊆ upFaces M :=
  fun F hF => ⟨hF.1, fun i => (hF.2 i).1, _, inLatFace_corner F 0, (hF.2 0).2⟩

/-- **The arcs of the developed labelling on the upper region**, with no hypothesis on the centre:
if every quadrant label `devQuad k a b`, `a ≥ 1`, of norm below `M` has degree six, every lattice
face of the closed upper half-plane meeting the open disc of radius `M` is labelled by a face of
the net. -/
theorem devLabel_arc_up (h : N.IsTriSurface) {x₀ : Fin N.V} {k₀ : ℕ} {M : ℝ}
    (hdeg : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → N.deg (devQuad N x₀ k a b) = 6)
    {F : LatFace} (hF : IsLatFace F) (hup : ∀ i, 0 ≤ (corner F i).2) {z : ℂ}
    (hz : InLatFace F z) (hzM : ‖z‖ < M) :
    (devLabel N x₀ k₀ F.2.1, devLabel N x₀ k₀ F.2.2) ∈ N.linkArcs (devLabel N x₀ k₀ F.1) := by
  obtain ⟨j, a, b, hj, rfl | rfl⟩ := exists_qFace_up hF hup
  · have hn := norm_le_of_inLatFace_up hz
    have hd : ∀ a' ≤ a, ∀ b' ≤ b, 1 ≤ a' → N.deg (devQuad N x₀ (k₀ + (j : ℕ)) a' b') = 6 := by
      intro a' ha' b' hb' h1
      refine hdeg _ a' b' h1 (lt_of_le_of_lt ?_ hzM)
      rw [latPt_natCast]
      exact (norm_latPt_le (Nat.cast_le.2 ha') (Nat.cast_le.2 hb')).trans hn
    apply arc_of_sector h.1
    rw [secPt_succ_left, secPt_succ_right, devLabel_secPt_le j (by omega),
      devLabel_secPt_le j (by omega), devLabel_secPt_le j (by omega)]
    exact qUp_of_deg h a b hd
  · have hn := norm_le_of_inLatFace_down hz
    have hd : ∀ a' ≤ a, ∀ b' ≤ b, 1 ≤ a' → N.deg (devQuad N x₀ (k₀ + (j : ℕ)) a' b') = 6 := by
      intro a' ha' b' hb' h1
      refine hdeg _ a' b' h1 (lt_of_le_of_lt ?_ hzM)
      rw [latPt_natCast]
      exact (norm_latPt_le (Nat.cast_le.2 ha') (Nat.cast_le.2 hb')).trans hn
    apply arc_of_sector h.1
    rw [secPt_succ_right, secPt_down_corner, devLabel_secPt_le j (by omega),
      devLabel_secPt_le j (by omega), devLabel_secPt_le j (by omega)]
    exact qDown_of_deg h hd

theorem segPt_zero_left (w : ℂ) (τ : ℝ) : segPt 0 w τ = (τ : ℂ) * w := by
  simp [segPt]

/-- **The chain lemma from the centre into the upper half-plane.** -/
theorem edist_latChart_zero_up_le (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {M : ℝ}
    (hφ : IsLatChart N φ (upFaces M)) {w : ℂ} (hw0 : 0 < crdB w) (hwM : ‖w‖ ≤ M) :
    edist (latChart hN φ 0) (latChart hN φ w) ≤ ENNReal.ofReal ‖w‖ := by
  have hw : 0 < ‖w‖ := norm_pos_iff.2 (by rintro rfl; simp [crdB] at hw0)
  have hch := edist_latChart_le hN hφ (w := 0) (w' := w) (by
    intro F hF τ₁ τ₂ h1 h12 h2 hF1 hF2
    have hτ : τ₁ < 1 := by linarith
    refine ⟨hF, corner_up_of_inLatFace hF hF2 ?_, _, hF1, ?_⟩
    · rw [segPt_zero_left, crdB_ofReal_mul]
      exact mul_pos (by linarith) hw0
    · rw [norm_segPt_zero _ h1]
      nlinarith [mul_pos (sub_pos.2 hτ) hw])
  rwa [edist_dist, dist_zero_left] at hch

/-! ## The bootstrap at a cone point -/

/-- **The bootstrap at a cone point** `o`: if every vertex other than `o` within flat distance `R`
of `o` has degree six, and no quadrant label of norm below `R` is `o`, every quadrant label
`devQuad k a b`, `a ≥ 1`, of norm below `R` has degree six, for every `k`. -/
theorem deg_devQuad (h : N.IsTriSurface) {o : Fin N.V} {R : ℝ}
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < R → devQuad N o k a b ≠ o) :
    ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < R → N.deg (devQuad N o k a b) = 6 := by
  have hd0 := deg_pos h.1 (h.2.1 o)
  suffices key : ∀ n k a b : ℕ, a * a + a * b + b * b = n → 1 ≤ a → ‖latPt a b‖ < R →
      N.deg (devQuad N o k a b) = 6 from
    fun k a b ha hab => key _ k a b rfl ha hab
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k a b hn ha hab
  have hsq : ∀ a' b' : ℕ, ‖latPt a' b'‖ ^ 2 = ((a' * a' + a' * b' + b' * b' : ℕ) : ℝ) := by
    intro a' b'
    rw [latPt_natCast, sq_norm_add_mul_ω]
    push_cast
    ring
  have hdeg : ∀ k' a' b' : ℕ, 1 ≤ a' → ‖latPt a' b'‖ < ‖latPt a b‖ →
      N.deg (devQuad N o k' a' b') = 6 := by
    intro k' a' b' ha' hlt
    refine ih (a' * a' + a' * b' + b' * b') ?_ k' a' b' rfl ha' (hlt.trans hab)
    have h1 : ‖latPt a' b'‖ ^ 2 < ‖latPt a b‖ ^ 2 := by
      nlinarith [norm_nonneg (latPt (a' : ℤ) (b' : ℤ))]
    rw [hsq, hsq] at h1
    rw [← hn]
    exact_mod_cast h1
  have hpos : 0 < ‖latPt a b‖ := by
    have h1 : (1 : ℝ) ≤ ‖latPt a b‖ ^ 2 := by
      rw [hsq]
      have : 1 ≤ a * a + a * b + b * b := by nlinarith
      exact_mod_cast this
    nlinarith [norm_nonneg (latPt (a : ℤ) (b : ℤ))]
  -- the point `secPt 1 a b` of the labelling `k + d − 1`
  have hlab : devLabel N o (k + N.deg o - 1) (secPt 1 a b) = devQuad N o k a b := by
    rw [devLabel_secPt_pos 1 ha b, show k + N.deg o - 1 + ((1 : Fin 6) : ℕ) = k + N.deg o by
      simp; omega, devQuad_add_deg h.1 (h.2.1 o)]
  have hnu : ‖latZ (secPt 1 a b)‖ = ‖latPt a b‖ := norm_latZ_secPt 1 a b
  have hB : 0 < crdB (latZ (secPt 1 a b)) := by
    rw [crdB_latZ, (secPt_vals a b).2.1]
    have : (1 : ℤ) ≤ (a : ℤ) + b := by omega
    push_cast
    exact_mod_cast this
  have hφ : IsLatChart N (devLabel N o (k + N.deg o - 1)) (upFaces ‖latPt a b‖) := by
    rintro F ⟨hF, hup, z, hz, hzM⟩
    exact ⟨hF, devLabel_arc_up h hdeg hF hup hz hzM⟩
  have hch := edist_latChart_zero_up_le h.1 hφ hB hnu.le
  rw [latChart_devLabel_zero h.1, latChart_latZ_vtxPt, hlab, hnu] at hch
  exact hcone _ (hret k a b ha hab) (hch.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hab))

/-- Every nonzero lattice point of norm below `R` has a label of degree six, in every labelling. -/
theorem deg_devLabel_cone (h : N.IsTriSurface) {o : Fin N.V} {R : ℝ}
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < R → devQuad N o k a b ≠ o) (m : ℕ)
    {u : ℤ × ℤ} (hu0 : u ≠ 0) (hu : ‖latZ u‖ < R) : N.deg (devLabel N o m u) = 6 := by
  obtain ⟨j, a, b, ha, rfl⟩ := exists_secPt_pos hu0
  rw [devLabel_secPt_pos j ha b]
  exact deg_devQuad h hcone hret _ a b ha (by rwa [norm_latZ_secPt] at hu)

/-! ## The centred position -/

theorem norm_mul_cexp_neg (ζ : ℂ) (θ : ℝ) : ‖ζ * cexp (-(↑θ * I))‖ = ‖ζ‖ := by
  rw [norm_mul, show -(↑θ * I) = ↑(-θ) * I by push_cast; ring, norm_exp_ofReal_mul_I, mul_one]

theorem coneExp_mul_deg (h : N.IsTriSurface) (o : Fin N.V) :
    N.coneExp o * ((N.deg o : ℝ) / 6) = 1 := by
  have hd : (0 : ℝ) < N.deg o := by exact_mod_cast deg_pos h.1 (h.2.1 o)
  unfold Net.coneExp
  field_simp

theorem rpow_deg_lt (h : N.IsTriSurface) {o : Fin N.V} {ρ : ℝ} (hρ : 0 ≤ ρ) {ζ : ℂ}
    (hζ : ‖ζ‖ < ρ ^ N.coneExp o) : ‖ζ‖ ^ ((N.deg o : ℝ) / 6) < ρ := by
  have hd : (0 : ℝ) < N.deg o := by exact_mod_cast deg_pos h.1 (h.2.1 o)
  calc ‖ζ‖ ^ ((N.deg o : ℝ) / 6) < (ρ ^ N.coneExp o) ^ ((N.deg o : ℝ) / 6) :=
        Real.rpow_lt_rpow (norm_nonneg _) hζ (by positivity)
    _ = ρ := by rw [← Real.rpow_mul hρ, coneExp_mul_deg h o, Real.rpow_one]

/-- In chart sector `k`, the centred argument lies in `[−π/d, π/d]`. -/
theorem arg_cen_mem {o : Fin N.V} (h3 : 3 ≤ N.deg o) {k : ℕ} {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζ : ζ ∈ N.chartSector o k) :
    -(π / N.deg o) ≤ arg (ζ * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))) ∧
      arg (ζ * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))) ≤ π / N.deg o := by
  have hd : (3 : ℝ) ≤ N.deg o := by exact_mod_cast h3
  have hd0 : (0 : ℝ) < N.deg o := by linarith
  have hπ := Real.pi_pos
  have hq : π / N.deg o ≤ π / 3 := div_le_div_of_nonneg_left hπ.le (by norm_num) hd
  have hα := arg_mem_of_mem_sec (by positivity) hζ
  have e2 : 2 * π / N.deg o = 2 * (π / N.deg o) := by ring
  rw [e2] at hα
  have hrot := rot_polar ζ (2 * π * k / N.deg o) ((2 * k + 1) * π / N.deg o)
  have e : arg (ζ * cexp (-(↑(2 * π * k / N.deg o) * I))) +
      (2 * π * k / N.deg o - (2 * k + 1) * π / N.deg o) =
      arg (ζ * cexp (-(↑(2 * π * k / N.deg o) * I))) - π / N.deg o := by ring
  rw [hrot, e, arg_polar (norm_pos_iff.2 hζ0) (by linarith) (by linarith)]
  constructor <;> linarith

/-- The centred position in polar form. -/
theorem coneCen_polar {o : Fin N.V} (h3 : 3 ≤ N.deg o) (k : ℕ) {ζ : ℂ}
    (h1 : -(π / N.deg o) ≤ arg (ζ * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))))
    (h2 : arg (ζ * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))) ≤ π / N.deg o) :
    coneCen N o k ζ = ↑(‖ζ‖ ^ ((N.deg o : ℝ) / 6)) *
      cexp (↑(π / 2 + (N.deg o : ℝ) / 6 *
        arg (ζ * cexp (-(↑((2 * k + 1) * π / N.deg o) * I)))) * I) := by
  have hd : (3 : ℝ) ≤ N.deg o := by exact_mod_cast h3
  have hπ := Real.pi_pos
  have hq : π / N.deg o ≤ π / 3 := div_le_div_of_nonneg_left hπ.le (by norm_num) hd
  have hc : ((N.deg o : ℂ) / 6) = (((N.deg o : ℝ) / 6 : ℝ) : ℂ) := by push_cast; ring
  have hrot := rot_polar ζ ((2 * k + 1) * π / N.deg o) ((2 * k + 1) * π / N.deg o)
  unfold coneCen
  generalize arg (ζ * cexp (-(↑((2 * (k : ℝ) + 1) * π / N.deg o) * I))) = β at h1 h2 hrot ⊢
  rw [hrot, sub_self, add_zero, hc, polar_cpow (norm_nonneg ζ) (by linarith) (by linarith),
    I_mul_polar]

theorem norm_coneCen (o : Fin N.V) (k : ℕ) (ζ : ℂ) :
    ‖coneCen N o k ζ‖ = ‖ζ‖ ^ ((N.deg o : ℝ) / 6) := by
  have hc : ((N.deg o : ℂ) / 6) = (((N.deg o : ℝ) / 6 : ℝ) : ℂ) := by push_cast; ring
  unfold coneCen
  rw [hc, cpow_ofReal_eq_polar, norm_mul, norm_I, one_mul, norm_mul, norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    norm_mul_cexp_neg]

/-- **The centred position lies in the directions `[π/3, 2π/3]`**: its height is at least its
norm. -/
theorem norm_le_crdB_coneCen {o : Fin N.V} (h3 : 3 ≤ N.deg o) {k : ℕ} {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζ : ζ ∈ N.chartSector o k) : ‖coneCen N o k ζ‖ ≤ crdB (coneCen N o k ζ) := by
  have hd : (3 : ℝ) ≤ N.deg o := by exact_mod_cast h3
  have hd0 : (0 : ℝ) < N.deg o := by linarith
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := arg_cen_mem h3 hζ0 hζ
  rw [coneCen_polar h3 k h1 h2]
  generalize arg (ζ * cexp (-(↑((2 * (k : ℝ) + 1) * π / N.deg o) * I))) = β at h1 h2
  have hr : 0 ≤ ‖ζ‖ ^ ((N.deg o : ℝ) / 6) := Real.rpow_nonneg (norm_nonneg _) _
  generalize ‖ζ‖ ^ ((N.deg o : ℝ) / 6) = r at hr
  have e6 : (N.deg o : ℝ) / 6 * (π / N.deg o) = π / 6 := by field_simp
  have hx1 : (N.deg o : ℝ) / 6 * β ≤ π / 6 := by
    rw [← e6]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hx2 : -(π / 6) ≤ (N.deg o : ℝ) / 6 * β := by
    rw [← e6, ← mul_neg]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hcos : √3 / 2 ≤ Real.cos ((N.deg o : ℝ) / 6 * β) := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.2 ⟨hx2, hx1⟩)
  have hsin : Real.sin (π / 2 + (N.deg o : ℝ) / 6 * β) = Real.cos ((N.deg o : ℝ) / 6 * β) := by
    rw [add_comm, Real.sin_add_pi_div_two]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, norm_exp_ofReal_mul_I, mul_one,
    crdB_ofReal_mul]
  unfold crdB
  rw [exp_ofReal_mul_I_im, hsin]
  have h3' : 0 < √3 := by positivity
  have hge : 1 ≤ 2 * Real.cos ((N.deg o : ℝ) / 6 * β) / √3 := by
    rw [le_div_iff₀ h3']
    linarith
  nlinarith

/-- A point of height at least `√3/2` is within `√3/3` only of lattice points of row `≥ 1`. -/
theorem one_le_row_of_near {w : ℂ} {v : ℤ × ℤ} (hw : √3 / 2 ≤ crdB w)
    (hv : ‖w - latZ v‖ ≤ √3 / 3) : 1 ≤ v.2 := by
  have h3 : 0 < √3 := by positivity
  have hB := crdB_latZ v
  have him : |(w - latZ v).im| ≤ ‖w - latZ v‖ := abs_im_le_norm _
  have e : crdB w - crdB (latZ v) = 2 * (w - latZ v).im / √3 := by
    unfold crdB
    rw [sub_im]
    ring
  have h1 : 2 * (w - latZ v).im / √3 ≤ 2 / 3 := by
    rw [div_le_iff₀ h3]
    have := (abs_le.1 (him.trans hv)).2
    linarith
  have h2 : (2 : ℝ) / 3 < √3 / 2 := by nlinarith [sqrt3_mul_self]
  have hlt : (0 : ℝ) < v.2 := by
    rw [← hB]
    linarith
  have : (0 : ℤ) < v.2 := by exact_mod_cast hlt
  omega

/-! ## The upper disc region -/

theorem neg_one_le_ustep_snd (j : Fin 6) : -1 ≤ (ustep j).2 := by
  fin_cases j <;> simp [ustep]

/-- A lattice point of row `≥ 1` with `‖latZ v‖ + 1 < R` is an interior vertex of the upper disc
region. -/
theorem mem_latInt_upDisc {R : ℝ} {v : ℤ × ℤ} (hv1 : 1 ≤ v.2) (hvR : ‖latZ v‖ + 1 < R) :
    v ∈ latInt (upDiscFaces R) := by
  intro j
  refine ⟨isLatFace_sector v j, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨h0, h1, h2⟩ := corner_sector v j
    have key : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
    rcases key (sector v j).2 i with rfl | rfl | rfl
    · rw [h0]
      omega
    · rw [h1, Prod.snd_add]
      have := neg_one_le_ustep_snd j
      omega
    · rw [h2, Prod.snd_add]
      have := neg_one_le_ustep_snd (j + 1)
      omega
  · linarith [norm_corner_sector_le v j i]

/-- The interior vertices of the upper disc region have row `≥ 1` and norm below `R`. -/
theorem row_of_mem_latInt_upDisc {R : ℝ} {v : ℤ × ℤ} (hv : v ∈ latInt (upDiscFaces R)) :
    1 ≤ v.2 ∧ ‖latZ v‖ < R := by
  obtain ⟨-, h1, -⟩ := corner_sector v 4
  have a := ((hv 4).2 ((sector v 4).2 + 1)).1
  rw [h1, Prod.snd_add] at a
  have hb : (ustep 4).2 = -1 := by simp [ustep]
  rw [hb] at a
  refine ⟨by omega, ?_⟩
  have b := ((hv 0).2 (sector v 0).2).2
  rwa [(corner_sector v 0).1] at b

/-! ## The labelling on the upper region at a cone point -/

section Cone

variable {o : Fin N.V} {R : ℝ}

theorem isLatChart_up (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < R → devQuad N o k a b ≠ o) (m : ℕ) :
    IsLatChart N (devLabel N o m) (upFaces R) := by
  rintro F ⟨hF, hup, z, hz, hzM⟩
  exact ⟨hF, devLabel_arc_up h (deg_devQuad h hcone hret) hF hup hz hzM⟩

theorem hop_up (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < R → devQuad N o k a b ≠ o) (m : ℕ)
    {v : ℤ × ℤ} (hv : v ∈ latInt (upDiscFaces R)) :
    devLabel N o m (v + ustep 3) ≠ devLabel N o m (v + ustep 0) := by
  obtain ⟨hv1, hvR⟩ := row_of_mem_latInt_upDisc hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv1
  exact hop_of_deg_six h (isLatChart_mono (isLatChart_up h hcone hret m)
    (upDiscFaces_subset_upFaces R)) hv (deg_devLabel_cone h hcone hret m hv0 hvR)

theorem coneChart_zero (h : N.IsTriSurface) (o : Fin N.V) :
    coneChart N h.1 o 0 = N.vtxPt h.1 o := by
  have hd := deg_pos h.1 (h.2.1 o)
  have h6 : ((N.deg o : ℂ) / 6) ≠ 0 :=
    div_ne_zero (by exact_mod_cast hd.ne') (by norm_num)
  unfold coneChart conePos
  rw [zero_mul, zero_cpow h6]
  exact latChart_devLabel_zero h.1

/-- **The distance bound**: the flat distance from the cone point is at most `‖ζ‖^{d/6}`. -/
theorem edist_vtxPt_coneChart_le (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < R → devQuad N o k a b ≠ o) {ζ : ℂ}
    (hζ : ‖ζ‖ ^ ((N.deg o : ℝ) / 6) ≤ R) :
    edist (N.vtxPt h.1 o) (coneChart N h.1 o ζ) ≤
      ENNReal.ofReal (‖ζ‖ ^ ((N.deg o : ℝ) / 6)) := by
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · rw [coneChart_zero h, edist_self]
    exact zero_le _
  have h3 := h.2.2 o
  have hd0 : (0 : ℝ) < N.deg o := by exact_mod_cast deg_pos h.1 (h.2.1 o)
  have hq : 0 < π / N.deg o := by positivity
  have e3 : 3 * π / N.deg o = 3 * (π / N.deg o) := by ring
  obtain ⟨k, -, hmem⟩ := exists_chartSector h3 ζ
  obtain ⟨hb1, hb2⟩ := arg_cen_mem h3 hζ0 hmem
  rw [coneChart_eq_cen h k (by rw [e3]; linarith) (by rw [e3]; linarith)]
  have hwB := norm_le_crdB_coneCen h3 hζ0 hmem
  have hwn := norm_coneCen o k ζ
  have hpos : 0 < ‖coneCen N o k ζ‖ := by
    rw [hwn]
    exact Real.rpow_pos_of_pos (norm_pos_iff.2 hζ0) _
  have hch := edist_latChart_zero_up_le h.1 (isLatChart_up h hcone hret (k + N.deg o - 1))
    (hpos.trans_le hwB) (hwn ▸ hζ)
  rwa [latChart_devLabel_zero h.1, hwn] at hch

/-- The lattice point `latPt a b` of the developed labelling `k` is the image of a point of the
cone chart of norm `‖latPt a b‖^{6/d}`. -/
theorem coneChart_vtx (h : N.IsTriSurface) (k a b : ℕ) (ha : 1 ≤ a) :
    ∃ ζ : ℂ, ‖ζ‖ = ‖latPt a b‖ ^ N.coneExp o ∧
      coneChart N h.1 o ζ = N.vtxPt h.1 (devQuad N o k a b) := by
  have h3 := h.2.2 o
  have hd : (3 : ℝ) ≤ N.deg o := by exact_mod_cast h3
  have hd0 : (0 : ℝ) < N.deg o := by linarith
  have hπ := Real.pi_pos
  have hp0 := coneExp_pos h.1 (h.2.1 o)
  have hzsec : latPt (a : ℤ) (b : ℤ) ∈ sec (π / 3) := by
    refine ⟨?_, ?_⟩
    · rw [latPt_im]
      have : (0 : ℝ) ≤ ((b : ℤ) : ℝ) := by exact_mod_cast Nat.zero_le b
      positivity
    · rw [Real.cos_pi_div_three, Real.sin_pi_div_three, latPt_im, latPt_re]
      have : (0 : ℝ) ≤ ((a : ℤ) : ℝ) := by exact_mod_cast Nat.zero_le a
      nlinarith [Real.sqrt_nonneg 3]
  obtain ⟨hα0, hα1⟩ := arg_mem_of_mem_sec (by positivity) hzsec
  have hz := norm_mul_exp_arg_mul_I (latPt (a : ℤ) (b : ℤ))
  have e : latPt (a : ℤ) (b : ℤ) = latZ (secPt 0 a b) := by
    rw [(secPt_vals a b).1]
    rfl
  generalize hzdef : latPt (a : ℤ) (b : ℤ) = z at hz hα0 hα1 ⊢
  generalize arg z = α at hz hα0 hα1
  have hr : 0 ≤ ‖z‖ := norm_nonneg z
  generalize ‖z‖ = r at hz hr ⊢
  refine ⟨↑(r ^ N.coneExp o) * cexp (↑(2 * π * k / N.deg o + N.coneExp o * α) * I), ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr _),
      norm_exp_ofReal_mul_I, mul_one]
  have he : ↑(r ^ N.coneExp o) * cexp (↑(2 * π * k / N.deg o + N.coneExp o * α) * I) *
      cexp (-(↑(2 * π * k / N.deg o) * I)) = ↑(r ^ N.coneExp o) * cexp (↑(N.coneExp o * α) * I) := by
    rw [mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  have hpα1 : N.coneExp o * α ≤ 2 * π / N.deg o := by
    calc N.coneExp o * α ≤ N.coneExp o * (π / 3) := mul_le_mul_of_nonneg_left hα1 hp0.le
      _ = 2 * π / N.deg o := by unfold Net.coneExp; ring
  obtain ⟨hmem, hpos⟩ := sector_polar h3 (Real.rpow_nonneg hr _)
    (mul_nonneg hp0.le hα0) hpα1 he
  have hpd := coneExp_mul_deg h o
  rw [coneChart_eq_sector' h hmem, hpos, ← Real.rpow_mul hr, hpd, Real.rpow_one,
    show (N.deg o : ℝ) / 6 * (N.coneExp o * α) = α by rw [← mul_assoc, mul_comm _ (N.coneExp o), hpd, one_mul],
    hz, ← hzdef, e, latChart_latZ_vtxPt, devLabel_secPt_pos 0 ha b]
  simp

/-- **No return to the cone point**, from the embedded cone disc. -/
theorem devQuad_ne_of_injOn (h : N.IsTriSurface)
    (hemb : Set.InjOn (coneChart N h.1 o) (Metric.ball 0 (R ^ N.coneExp o))) :
    ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < R → devQuad N o k a b ≠ o := by
  intro k a b ha hab he
  obtain ⟨ζ, hn, hc⟩ := coneChart_vtx (o := o) h k a b ha
  have hp := coneExp_pos h.1 (h.2.1 o)
  have hpos : 0 < ‖latPt (a : ℤ) (b : ℤ)‖ := by
    refine norm_pos_iff.2 fun e => ?_
    have h1 := congrArg Complex.re e
    rw [latPt_re, zero_re] at h1
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    push_cast at h1
    linarith
  have hζ : ζ ∈ Metric.ball (0 : ℂ) (R ^ N.coneExp o) := by
    rw [mem_ball_zero_iff, hn]
    exact Real.rpow_lt_rpow (norm_nonneg _) hab hp
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (R ^ N.coneExp o) := by
    rw [mem_ball_zero_iff, norm_zero]
    exact Real.rpow_pos_of_pos (hpos.trans hab) _
  have e := hemb hζ h0 (by rw [hc, he, coneChart_zero h])
  rw [e, norm_zero] at hn
  exact (Real.rpow_pos_of_pos hpos _).ne hn

end Cone

/-! ## Holomorphy and injectivity of the uniformizer through the cone chart -/

section Unif

variable {hP : N.IsPrimeSixNet} {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ}
  {o : Fin N.V} {R : ℝ}

/-- **The uniformizer is holomorphic through the cone chart** at every `ζ` with
`‖ζ‖^{d/6} + 1 + √3/3 < R`. -/
theorem differentiableAt_coneChart (hU : IsUniformizer hP h₀ Z f)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < R → devQuad N o k a b ≠ o)
    (hR : ENNReal.ofReal R ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 h₀)) {ζ : ℂ}
    (hζ : ‖ζ‖ ^ ((N.deg o : ℝ) / 6) + 1 + √3 / 3 < R) :
    DifferentiableAt ℂ (f ∘ coneChart N hP.1 o) ζ := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have h3 := h.2.2 o
  have hd0 : (0 : ℝ) < N.deg o := by exact_mod_cast deg_pos h.1 (h.2.1 o)
  have hp := coneExp_pos h.1 (h.2.1 o)
  have hs3 : 0 < √3 := by positivity
  have hs2 : √3 < 2 := by nlinarith [sqrt3_mul_self]
  have hr0 : 0 ≤ ‖ζ‖ ^ ((N.deg o : ℝ) / 6) := Real.rpow_nonneg (norm_nonneg _) _
  rcases lt_or_ge ‖ζ‖ ((√3 / 2) ^ N.coneExp o) with hs | hs
  · -- the vertex chart at `o`
    set e := N.vertexChart h o
    have hS : IsOpen {ζ | ζ ∈ e.target ∧ N.chartInv hP.1 o ζ ≠ N.vtxPt hP.1 h₀} :=
      e.isOpen_inter_preimage_symm isOpen_compl_singleton
    have hζt : ζ ∈ e.target := by
      rw [vertexChart_target, mem_ball_zero_iff]
      exact hs
    have hne : N.chartInv hP.1 o ζ ≠ N.vtxPt hP.1 h₀ := by
      intro he
      have h1 := chartInv_mem_eball hP.1 (h.2.1 o) h3 hs
      rw [he] at h1
      have h2 : ENNReal.ofReal (√3 / 2) ≤ ENNReal.ofReal R :=
        ENNReal.ofReal_le_ofReal (by linarith)
      exact (lt_irrefl _) ((hR.trans_lt h1).trans_le h2)
    have hg : DifferentiableAt ℂ (f ∘ N.chartInv hP.1 o) ζ :=
      (hU.2.2.1 o).differentiableAt (hS.mem_nhds ⟨hζt, hne⟩)
    refine hg.congr_of_eventuallyEq ?_
    have hball : Metric.ball (0 : ℂ) ((√3 / 2) ^ N.coneExp o) ∈ nhds ζ :=
      Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hs)
    filter_upwards [hball] with ζ' hζ'
    simp only [Function.comp_apply]
    rw [coneChart_eq_chartInv h (mem_ball_zero_iff.1 hζ')]
  · -- the centred lattice chart
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hs
      exact absurd hs (not_le.2 (Real.rpow_pos_of_pos (by positivity) _))
    obtain ⟨k, -, hmem⟩ := exists_chartSector h3 ζ
    obtain ⟨hb1, hb2⟩ := arg_cen_mem h3 hζ0 hmem
    have hq : 0 < π / N.deg o := by positivity
    have hπq : π / N.deg o < π := by
      rw [div_lt_iff₀ hd0]
      nlinarith [Real.pi_pos, show (3 : ℝ) ≤ N.deg o by exact_mod_cast h3]
    have e3 : 3 * π / N.deg o = 3 * (π / N.deg o) := by ring
    have hslit : ζ * cexp (-(↑((2 * k + 1) * π / N.deg o) * I)) ∈ slitPlane := by
      rw [mem_slitPlane_iff_arg]
      refine ⟨fun he => ?_, mul_ne_zero hζ0 (exp_ne_zero _)⟩
      rw [he] at hb2
      linarith
    have hmulc : ContinuousAt (fun ζ' : ℂ => ζ' * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))) ζ :=
      (continuous_id.mul continuous_const).continuousAt
    have hcont : ContinuousAt (fun ζ' : ℂ => arg (ζ' * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))))
        ζ :=
      (continuousAt_arg hslit).comp_of_eq hmulc rfl
    have hev : ∀ᶠ ζ' in nhds ζ, arg (ζ' * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))) ∈
        Set.Ioo (-(3 * π / N.deg o)) (3 * π / N.deg o) :=
      hcont.eventually_mem (isOpen_Ioo.mem_nhds ⟨by rw [e3]; linarith, by rw [e3]; linarith⟩)
    have hcen : DifferentiableAt ℂ (coneCen N o k) ζ :=
      ((differentiableAt_id.mul_const _).cpow_const hslit).const_mul I
    have hwn := norm_coneCen o k ζ
    have hwB := norm_le_crdB_coneCen h3 hζ0 hmem
    have hw32 : √3 / 2 ≤ ‖coneCen N o k ζ‖ := by
      rw [hwn]
      calc √3 / 2 = ((√3 / 2) ^ N.coneExp o) ^ ((N.deg o : ℝ) / 6) := by
            rw [← Real.rpow_mul (by positivity), coneExp_mul_deg h o, Real.rpow_one]
        _ ≤ ‖ζ‖ ^ ((N.deg o : ℝ) / 6) :=
            Real.rpow_le_rpow (by positivity) hs (by positivity)
    have hφ := isLatChart_up h hcone hret (k + N.deg o - 1)
    have hφD := isLatChart_mono hφ (upDiscFaces_subset_upFaces R)
    have hdom : coneCen N o k ζ ∈ latDom (upDiscFaces R) := by
      obtain ⟨v, hv⟩ := exists_latZ_near (coneCen N o k ζ)
      have hv1 := one_le_row_of_near (hw32.trans hwB) hv
      have hvn : ‖latZ v‖ ≤ ‖coneCen N o k ζ‖ + √3 / 3 := by
        have := norm_sub_norm_le (latZ v) (coneCen N o k ζ)
        rw [norm_sub_rev] at this
        linarith
      refine Set.mem_iUnion₂.2 ⟨v, mem_latInt_upDisc hv1 (by linarith), ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    have hne : latChart hP.1 (devLabel N o (k + N.deg o - 1)) (coneCen N o k ζ) ≠
        N.vtxPt hP.1 h₀ := by
      intro he
      have hch := edist_latChart_zero_up_le hP.1 hφ (lt_of_lt_of_le (by positivity)
        (hw32.trans hwB)) (by linarith)
      rw [latChart_devLabel_zero hP.1, he] at hch
      have hlt : ENNReal.ofReal ‖coneCen N o k ζ‖ < ENNReal.ofReal R :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      exact (lt_irrefl _) ((hR.trans hch).trans_lt hlt)
    have hlat := differentiableAt_latChart hU hφD (fun v hv => hop_up h hcone hret _ hv) hdom hne
    refine (hlat.comp ζ hcen).congr_of_eventuallyEq ?_
    filter_upwards [hev] with ζ' hζ'
    simp only [Function.comp_apply]
    rw [coneChart_eq_cen h k hζ'.1 hζ'.2]

theorem differentiableOn_coneChart (hU : IsUniformizer hP h₀ Z f)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < R → devQuad N o k a b ≠ o)
    (hR : ENNReal.ofReal R ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 h₀)) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ + 1 + √3 / 3 ≤ R) :
    DifferentiableOn ℂ (f ∘ coneChart N hP.1 o) (Metric.ball 0 (ρ ^ N.coneExp o)) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  intro ζ hζ
  rw [mem_ball_zero_iff] at hζ
  exact (differentiableAt_coneChart hU hcone hret hR
    (by linarith [rpow_deg_lt h hρ0.le hζ])).differentiableWithinAt

theorem injOn_coneChart (hU : IsUniformizer hP h₀ Z f)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < R → devQuad N o k a b ≠ o)
    (hemb : Set.InjOn (coneChart N hP.1 o) (Metric.ball 0 (R ^ N.coneExp o)))
    (hR : ENNReal.ofReal R ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 h₀)) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρR : ρ < R) :
    Set.InjOn (f ∘ coneChart N hP.1 o) (Metric.ball 0 (ρ ^ N.coneExp o)) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hp := coneExp_pos h.1 (h.2.1 o)
  have hball : Metric.ball (0 : ℂ) (ρ ^ N.coneExp o) ⊆ Metric.ball 0 (R ^ N.coneExp o) :=
    Metric.ball_subset_ball (Real.rpow_le_rpow hρ0.le hρR.le hp.le)
  have hne : ∀ ζ ∈ Metric.ball (0 : ℂ) (ρ ^ N.coneExp o),
      coneChart N hP.1 o ζ ≠ N.vtxPt hP.1 h₀ := by
    intro ζ hζ he
    rw [mem_ball_zero_iff] at hζ
    have hlt := rpow_deg_lt h hρ0.le hζ
    have hd := edist_vtxPt_coneChart_le h hcone hret (ζ := ζ) (by linarith)
    rw [he] at hd
    exact (lt_irrefl _) ((hR.trans hd).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)))
  intro ζ₁ h1 ζ₂ h2 e
  exact hemb (hball h1) (hball h2) (eq_of_uniformizer_eq hU (hne ζ₁ h1) (hne ζ₂ h2) e)

/-- **The uniformizer on an embedded cone disc** (C4d part 1): in the regular coordinate
`u₀ = ζ/p`, `p = 6/d`, the hypotheses of `DiscBound.mobius_matching` at `x = 0`. -/
theorem cone_disc_of_disc (hU : IsUniformizer hP h₀ Z f)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : Set.InjOn (coneChart N hP.1 o) (Metric.ball 0 (R ^ N.coneExp o)))
    (hR : ENNReal.ofReal R ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 h₀)) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ + 1 + √3 / 3 ≤ R) :
    1 ≤ N.coneExp o ∧
      DifferentiableOn ℂ (fun u₀ => f (coneChart N hP.1 o (N.coneExp o * u₀)))
        (Metric.ball 0 (ρ ^ N.coneExp o / N.coneExp o)) ∧
      Set.InjOn (fun u₀ => f (coneChart N hP.1 o (N.coneExp o * u₀)))
        (Metric.ball 0 (ρ ^ N.coneExp o / N.coneExp o)) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hret := devQuad_ne_of_injOn h hemb
  have hp := coneExp_pos h.1 (h.2.1 o)
  have hs3 : 0 < √3 := by positivity
  have hmaps : ∀ u₀ ∈ Metric.ball (0 : ℂ) (ρ ^ N.coneExp o / N.coneExp o),
      (N.coneExp o : ℂ) * u₀ ∈ Metric.ball (0 : ℂ) (ρ ^ N.coneExp o) := by
    intro u₀ hu
    rw [mem_ball_zero_iff] at hu ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
    rwa [lt_div_iff₀ hp, mul_comm] at hu
  refine ⟨?_, ?_, ?_⟩
  · have hd6 : N.deg o ≤ 6 := (deg_le_maxDeg o).trans (isPrimeSixNet_parts hP).2.2.2.2.2
    have hd : (0 : ℝ) < N.deg o := by exact_mod_cast deg_pos h.1 (h.2.1 o)
    unfold Net.coneExp
    rw [le_div_iff₀ hd, one_mul]
    exact_mod_cast hd6
  · have hD := differentiableOn_coneChart hU hcone hret hR hρ0 hρ
    have hlin : DifferentiableOn ℂ (fun u₀ : ℂ => (N.coneExp o : ℂ) * u₀)
        (Metric.ball 0 (ρ ^ N.coneExp o / N.coneExp o)) :=
      (differentiable_id.const_mul _).differentiableOn
    exact hD.comp hlin hmaps
  · intro u₁ h1 u₂ h2 e
    have := injOn_coneChart hU hcone hret hemb hR hρ0 (by linarith) (hmaps u₁ h1) (hmaps u₂ h2) e
    exact mul_left_cancel₀ (ofReal_ne_zero.2 hp.ne') this

end Unif

end

end FixedSep.ConeChart
