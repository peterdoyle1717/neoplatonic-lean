import Packing.Octahedron.Combinatorics
import Mathlib

/-!
# Hyperbolic CP radius domain for the octahedron

This is a separate hyperbolic domain.  It does not reuse or coerce the
Euclidean `Packing.StrictCPMetric`, whose corner angles use the Euclidean
cosine law.

* `xOfRadius r v = coth (r v) > 1` for positive radii, with the inverse
  `radiusOfX x = log ((x+1)/(x-1)) / 2` on `1 < x`.
* The CP edge length is `r u + r v`.
* The hyperbolic face half-angle at `v` in the face `(v,a,b)` is given by
  `sin² (α/2) = sinh r_a sinh r_b / (sinh (r_v + r_a) sinh (r_v + r_b))`,
  equivalently `(x_v² - 1) / ((x_v + x_a)(x_v + x_b))` in the `x` variables.
* The defect is `κ_v = 2π - Σ_{faces ∋ v} α_{v,f}`, summed over the four link
  corners, and `OctHyperbolicVGP` is the positive-defect subtype.
-/

namespace Packing.Octahedron

open OctVertex

/-- Positive radius assignments. -/
abbrev OctRadii := {r : OctVertex → ℝ // ∀ v, 0 < r v}

/-- The CP edge length `r_u + r_v`; only used on adjacent pairs. -/
def cpLength (r : OctVertex → ℝ) (u v : OctVertex) : ℝ := r u + r v

/-- `x_v = coth r_v`. -/
noncomputable def xOfRadius (r : OctVertex → ℝ) (v : OctVertex) : ℝ :=
  Real.cosh (r v) / Real.sinh (r v)

/-- The inverse map on `1 < x`. -/
noncomputable def radiusOfX (x : ℝ) : ℝ := Real.log ((x + 1) / (x - 1)) / 2

theorem sinh_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sinh t :=
  Real.sinh_pos_iff.2 ht

theorem sinh_lt_cosh (t : ℝ) : Real.sinh t < Real.cosh t := by
  rw [Real.sinh_eq, Real.cosh_eq]
  have := Real.exp_pos (-t)
  linarith

theorem one_lt_xOfRadius (r : OctVertex → ℝ) {v : OctVertex} (hv : 0 < r v) :
    1 < xOfRadius r v := by
  unfold xOfRadius
  rw [one_lt_div (sinh_pos_of_pos hv)]
  exact sinh_lt_cosh (r v)

theorem xOfRadius_pos (r : OctVertex → ℝ) {v : OctVertex} (hv : 0 < r v) :
    0 < xOfRadius r v :=
  lt_trans one_pos (one_lt_xOfRadius r hv)

/-- `coth` in exponential form: `(e^{2t} + 1)/(e^{2t} - 1)`. -/
theorem coth_eq_exp {t : ℝ} (ht : 0 < t) :
    Real.cosh t / Real.sinh t = (Real.exp (2 * t) + 1) / (Real.exp (2 * t) - 1) := by
  have hs : 0 < Real.sinh t := sinh_pos_of_pos ht
  have he : 1 < Real.exp (2 * t) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  rw [div_eq_div_iff hs.ne' (by linarith)]
  rw [Real.cosh_eq, Real.sinh_eq]
  have hexp : Real.exp (2 * t) = Real.exp t * Real.exp t := by
    rw [← Real.exp_add]; ring_nf
  have hneg : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
  rw [hexp, hneg]
  have hpos : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  field_simp

theorem radiusOfX_pos {x : ℝ} (hx : 1 < x) : 0 < radiusOfX x := by
  unfold radiusOfX
  have h1 : 1 < (x + 1) / (x - 1) := by
    rw [one_lt_div (by linarith)]
    linarith
  have := Real.log_pos h1
  linarith

theorem exp_two_radiusOfX {x : ℝ} (hx : 1 < x) :
    Real.exp (2 * radiusOfX x) = (x + 1) / (x - 1) := by
  unfold radiusOfX
  have h : 0 < (x + 1) / (x - 1) := div_pos (by linarith) (by linarith)
  rw [show 2 * (Real.log ((x + 1) / (x - 1)) / 2) = Real.log ((x + 1) / (x - 1)) by ring]
  exact Real.exp_log h

/-- `coth (radiusOfX x) = x` on `1 < x`. -/
theorem coth_radiusOfX {x : ℝ} (hx : 1 < x) :
    Real.cosh (radiusOfX x) / Real.sinh (radiusOfX x) = x := by
  rw [coth_eq_exp (radiusOfX_pos hx), exp_two_radiusOfX hx]
  have h1 : (x - 1) ≠ 0 := by linarith
  field_simp
  ring

/-- `radiusOfX (coth t) = t` on `0 < t`. -/
theorem radiusOfX_coth {t : ℝ} (ht : 0 < t) :
    radiusOfX (Real.cosh t / Real.sinh t) = t := by
  rw [coth_eq_exp ht]
  unfold radiusOfX
  have he : 1 < Real.exp (2 * t) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hne : Real.exp (2 * t) - 1 ≠ 0 := by linarith
  have hkey : ((Real.exp (2 * t) + 1) / (Real.exp (2 * t) - 1) + 1) /
      ((Real.exp (2 * t) + 1) / (Real.exp (2 * t) - 1) - 1) = Real.exp (2 * t) := by
    field_simp
    ring
  rw [hkey, Real.log_exp]
  ring

theorem xOfRadius_radiusOfX (x : OctVertex → ℝ) (hx : ∀ v, 1 < x v) (v : OctVertex) :
    xOfRadius (fun u => radiusOfX (x u)) v = x v := by
  unfold xOfRadius
  exact coth_radiusOfX (hx v)

theorem radiusOfX_xOfRadius (r : OctVertex → ℝ) {v : OctVertex} (hv : 0 < r v) :
    radiusOfX (xOfRadius r v) = r v := by
  unfold xOfRadius
  exact radiusOfX_coth hv

/-! ## The hyperbolic CP half-angle -/

/-- `sin² (α_v / 2)` in the `x` variables for the face `(v,a,b)`. -/
noncomputable def halfAngleSinSq (xv xa xb : ℝ) : ℝ :=
  (xv ^ 2 - 1) / ((xv + xa) * (xv + xb))

theorem halfAngleSinSq_pos {xv xa xb : ℝ} (hv : 1 < xv) (ha : 1 < xa) (hb : 1 < xb) :
    0 < halfAngleSinSq xv xa xb := by
  unfold halfAngleSinSq
  apply div_pos
  · nlinarith
  · positivity

theorem halfAngleSinSq_lt_one {xv xa xb : ℝ} (hv : 1 < xv) (ha : 1 < xa) (hb : 1 < xb) :
    halfAngleSinSq xv xa xb < 1 := by
  unfold halfAngleSinSq
  rw [div_lt_one (by positivity)]
  nlinarith

/-- `sinh (u + v) = (x_u + x_v) sinh u sinh v` with `x = coth`. -/
theorem sinh_add_eq_coth_sum {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.sinh (u + v) =
      (Real.cosh u / Real.sinh u + Real.cosh v / Real.sinh v) * (Real.sinh u * Real.sinh v) := by
  have hsu : Real.sinh u ≠ 0 := (sinh_pos_of_pos hu).ne'
  have hsv : Real.sinh v ≠ 0 := (sinh_pos_of_pos hv).ne'
  rw [Real.sinh_add]
  field_simp
  ring

/-- `sinh² t = 1 / (x² - 1)` with `x = coth t`. -/
theorem sinh_sq_eq_inv_coth {t : ℝ} (ht : 0 < t) :
    Real.sinh t ^ 2 = 1 / ((Real.cosh t / Real.sinh t) ^ 2 - 1) := by
  have hs : Real.sinh t ≠ 0 := (sinh_pos_of_pos ht).ne'
  have hc := Real.cosh_sq t
  field_simp
  nlinarith [hc]

/-- The CP half-angle formula, radius form equals `x` form. -/
theorem halfAngleSinSq_eq_sinh {rv ra rb : ℝ} (hv : 0 < rv) (ha : 0 < ra) (hb : 0 < rb) :
    Real.sinh ra * Real.sinh rb / (Real.sinh (rv + ra) * Real.sinh (rv + rb)) =
      halfAngleSinSq (Real.cosh rv / Real.sinh rv) (Real.cosh ra / Real.sinh ra)
        (Real.cosh rb / Real.sinh rb) := by
  unfold halfAngleSinSq
  rw [sinh_add_eq_coth_sum hv ha, sinh_add_eq_coth_sum hv hb]
  have hsv : Real.sinh rv ≠ 0 := (sinh_pos_of_pos hv).ne'
  have hsa : Real.sinh ra ≠ 0 := (sinh_pos_of_pos ha).ne'
  have hsb : Real.sinh rb ≠ 0 := (sinh_pos_of_pos hb).ne'
  have hxv : 1 < Real.cosh rv / Real.sinh rv := by
    rw [one_lt_div (sinh_pos_of_pos hv)]; exact sinh_lt_cosh rv
  have hxa : 1 < Real.cosh ra / Real.sinh ra := by
    rw [one_lt_div (sinh_pos_of_pos ha)]; exact sinh_lt_cosh ra
  have hxb : 1 < Real.cosh rb / Real.sinh rb := by
    rw [one_lt_div (sinh_pos_of_pos hb)]; exact sinh_lt_cosh rb
  have hsum1 : Real.cosh rv / Real.sinh rv + Real.cosh ra / Real.sinh ra ≠ 0 := by linarith
  have hsum2 : Real.cosh rv / Real.sinh rv + Real.cosh rb / Real.sinh rb ≠ 0 := by linarith
  have hsq := sinh_sq_eq_inv_coth hv
  have hc2 : (Real.cosh rv / Real.sinh rv) ^ 2 - 1 ≠ 0 := by nlinarith
  have hden1 : (Real.cosh rv / Real.sinh rv + Real.cosh ra / Real.sinh ra) *
      (Real.cosh rv / Real.sinh rv + Real.cosh rb / Real.sinh rb) ≠ 0 :=
    mul_ne_zero hsum1 hsum2
  have hden2 : (Real.cosh rv / Real.sinh rv + Real.cosh ra / Real.sinh ra) *
      (Real.sinh rv * Real.sinh ra) *
      ((Real.cosh rv / Real.sinh rv + Real.cosh rb / Real.sinh rb) *
      (Real.sinh rv * Real.sinh rb)) ≠ 0 := by
    apply mul_ne_zero <;> apply mul_ne_zero
    · exact hsum1
    · exact mul_ne_zero hsv hsa
    · exact hsum2
    · exact mul_ne_zero hsv hsb
  have this : Real.sinh rv ^ 2 * ((Real.cosh rv / Real.sinh rv) ^ 2 - 1) = 1 := by
    rw [hsq]; field_simp
  rw [div_eq_div_iff hden2 hden1]
  linear_combination (-(Real.sinh ra * Real.sinh rb *
      (Real.cosh rv / Real.sinh rv + Real.cosh ra / Real.sinh ra) *
      (Real.cosh rv / Real.sinh rv + Real.cosh rb / Real.sinh rb))) * this

/-- The face angle at `v` in the face `(v,a,b)`, in `(0, π)`. -/
noncomputable def faceAngle (xv xa xb : ℝ) : ℝ :=
  2 * Real.arcsin (Real.sqrt (halfAngleSinSq xv xa xb))

theorem faceAngle_pos {xv xa xb : ℝ} (hv : 1 < xv) (ha : 1 < xa) (hb : 1 < xb) :
    0 < faceAngle xv xa xb := by
  unfold faceAngle
  have h := halfAngleSinSq_pos hv ha hb
  have hs : 0 < Real.sqrt (halfAngleSinSq xv xa xb) := Real.sqrt_pos.2 h
  have := Real.arcsin_pos.2 hs
  linarith

theorem faceAngle_lt_pi {xv xa xb : ℝ} (hv : 1 < xv) (ha : 1 < xa) (hb : 1 < xb) :
    faceAngle xv xa xb < Real.pi := by
  unfold faceAngle
  have h1 := halfAngleSinSq_lt_one hv ha hb
  have h0 := halfAngleSinSq_pos hv ha hb
  have hs : Real.sqrt (halfAngleSinSq xv xa xb) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have := Real.arcsin_lt_pi_div_two.2 hs
  linarith

/-- `sin² (faceAngle / 2) = halfAngleSinSq`. -/
theorem sin_half_faceAngle_sq {xv xa xb : ℝ} (hv : 1 < xv) (ha : 1 < xa) (hb : 1 < xb) :
    Real.sin (faceAngle xv xa xb / 2) ^ 2 = halfAngleSinSq xv xa xb := by
  unfold faceAngle
  rw [show 2 * Real.arcsin (Real.sqrt (halfAngleSinSq xv xa xb)) / 2 =
      Real.arcsin (Real.sqrt (halfAngleSinSq xv xa xb)) by ring]
  have h0 := (halfAngleSinSq_pos hv ha hb).le
  have h1 := (halfAngleSinSq_lt_one hv ha hb).le
  have hs0 : 0 ≤ Real.sqrt (halfAngleSinSq xv xa xb) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (halfAngleSinSq xv xa xb) ≤ 1 := by
    have := Real.sqrt_le_sqrt h1
    simpa using this
  rw [Real.sin_arcsin (by linarith) hs1]
  exact Real.sq_sqrt h0

/-! ## Defects and the strict-VGP domain -/

/-- The four face angles at `v`, indexed by link corner `j`: the angle at `v`
in the supplied face `(v, link v j, link v (j+1))`. -/
noncomputable def cornerAngle (x : OctVertex → ℝ) (v : OctVertex) (j : Fin 4) : ℝ :=
  faceAngle (x v) (x (octLink v j)) (x (octLink v (j + 1)))

/-- The intrinsic defect `κ_v = 2π - Σ_j α_{v,j}`. -/
noncomputable def defect (x : OctVertex → ℝ) (v : OctVertex) : ℝ :=
  2 * Real.pi - ∑ j : Fin 4, cornerAngle x v j

/-- Strict VGP: positive defect at every vertex, in the `x` variables. -/
def StrictVGP (x : OctVertex → ℝ) : Prop := ∀ v, 0 < defect x v

/-- The strict-VGP hyperbolic CP radius domain of the octahedron. -/
def OctHyperbolicVGP : Set (OctVertex → ℝ) :=
  {r | (∀ v, 0 < r v) ∧ StrictVGP (xOfRadius r)}

/-- The physical bounds `s_i > 2` and `|δ_i| < s_i - 2` on each opposite pair. -/
theorem pair_bounds (x : OctVertex → ℝ) (hx : ∀ v, 1 < x v) (i : Fin 3) :
    2 < x (A i) + x (B i) ∧ |x (A i) - x (B i)| < x (A i) + x (B i) - 2 := by
  have ha := hx (A i)
  have hb := hx (B i)
  refine ⟨by linarith, ?_⟩
  rw [abs_lt]
  constructor <;> linarith

end Packing.Octahedron
