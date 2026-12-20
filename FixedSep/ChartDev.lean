import FixedSep.ChartLink

/-!
# The conformal chart on the closed star of a vertex (blueprint node B1c, part 1, §1.2)

G1 spec `notes/g1-specs/2026-10-17-fixedsep-charts.md` (round 1 APPROVE WITH FIXES, fixes in its
§7). The `k`-th face at `v` is developed onto the standard triangle by `devPt v k` (`v` at `0`,
`w_k` at `1`, `w_{k+1}` at `ω₆ = e^{iπ/3}`), and on it the chart is `x ↦ e^{2πik/d} u^{6/d}`,
`d = deg v`, `u` the developed position. These agree across the edges (`starChartAmb_eq`), so the
chart is one function on the closed star. Also: polar forms for the principal real power, and the
closed sectors `sec α` (arguments in `[0, α]`) of the chart disc.
-/

set_option autoImplicit false

open scoped ENNReal Real
open Complex

namespace Net

/-- `ω₆ = e^{iπ/3}`, the apex of `stdTri`. -/
noncomputable def ω₆ : ℂ := ⟨1 / 2, √3 / 2⟩

/-- The exponent `6 / deg v` of the conformal chart at `v`. -/
noncomputable def coneExp (N : Net) (v : Fin N.V) : ℝ := 6 / N.deg v

/-- The developed position `α + β ω₆` of `x` in the `k`-th face at `v` (vertex `v` at `0`, `w_k`
at `1`, `w_{k+1}` at `ω₆`). -/
noncomputable def devPt (N : Net) (v : Fin N.V) (k : ℕ) (x : N.Amb) : ℂ :=
  ((√2 * x (N.lv v k) : ℝ) : ℂ) + ((√2 * x (N.lv v (k + 1)) : ℝ) : ℂ) * ω₆

/-- The chart on the `k`-th face at `v`: `e^{2πik/d} (α + β ω₆)^{6/d}`. -/
noncomputable def sectorVal (N : Net) (v : Fin N.V) (k : ℕ) (x : N.Amb) : ℂ :=
  cexp (↑(2 * π * k / N.deg v) * I) * N.devPt v k x ^ (N.coneExp v : ℂ)

open Classical in
/-- The least `k < deg v` whose face at `v` contains `x` (`0` if there is none). -/
noncomputable def starIdx (N : Net) (v : Fin N.V) (x : N.Amb) : ℕ :=
  if h : ∃ k, k < N.deg v ∧ x ∈ N.faceSet (N.starFace v k) then Nat.find h else 0

/-- **The conformal chart at `v`** (on the closed star of `v`; arbitrary elsewhere). -/
noncomputable def starChartAmb (N : Net) (v : Fin N.V) (x : N.Amb) : ℂ :=
  N.sectorVal v (N.starIdx v x) x

/-- The conformal chart at `v` on `FlatPt`. -/
noncomputable def starChart (N : Net) (v : Fin N.V) (p : N.FlatPt) : ℂ := N.starChartAmb v p.pt

/-- The closed planar sector of angle `α`: `0 ≤ Im w` and `Im (w e^{-iα}) ≤ 0`. -/
def sec (α : ℝ) : Set ℂ := {w | 0 ≤ w.im ∧ w.im * Real.cos α ≤ w.re * Real.sin α}

end Net

namespace FixedSep

open Net

variable {N : Net}

/-! ## `ω₆` and real powers -/

theorem ω₆_eq : ω₆ = cexp (↑(π / 3) * I) := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext <;> simp [ω₆]

theorem log_ω₆ : log ω₆ = ↑(π / 3) * I := by
  rw [ω₆_eq, log_exp]
  · simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    linarith [Real.pi_pos]
  · simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    linarith [Real.pi_pos]

theorem ω₆_ne_zero : ω₆ ≠ 0 := by
  rw [ω₆_eq]
  exact exp_ne_zero _

/-- `(a z)^c = a^c z^c` for real `a ≥ 0`. -/
theorem ofReal_mul_cpow {a : ℝ} (ha : 0 ≤ a) (z c : ℂ) :
    ((a : ℂ) * z) ^ c = (a : ℂ) ^ c * z ^ c := by
  rcases ha.eq_or_lt with rfl | ha
  · by_cases hc : c = 0 <;> simp [hc, zero_cpow]
  by_cases hz : z = 0
  · by_cases hc : c = 0 <;> simp [hz, hc, zero_cpow]
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero ha' hz), cpow_def_of_ne_zero ha', cpow_def_of_ne_zero hz,
    log_ofReal_mul ha hz, ← exp_add, ofReal_log ha.le]
  ring_nf

/-- On the ray of `ω₆`: `(a ω₆)^c = a^c e^{icπ/3}`. -/
theorem cpow_ofReal_mul_ω₆ {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    ((a : ℂ) * ω₆) ^ (c : ℂ) = (a : ℂ) ^ (c : ℂ) * cexp (↑(c * (π / 3)) * I) := by
  rw [ofReal_mul_cpow ha, cpow_def_of_ne_zero ω₆_ne_zero, log_ω₆]
  congr 2
  push_cast
  ring

theorem polar_re (r β : ℝ) : ((r : ℂ) * cexp (↑β * I)).re = r * Real.cos β := by
  rw [re_ofReal_mul, exp_ofReal_mul_I_re]

theorem polar_im (r β : ℝ) : ((r : ℂ) * cexp (↑β * I)).im = r * Real.sin β := by
  rw [im_ofReal_mul, exp_ofReal_mul_I_im]

theorem norm_polar {r : ℝ} (hr : 0 ≤ r) (β : ℝ) : ‖(r : ℂ) * cexp (↑β * I)‖ = r := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr]

theorem arg_polar {r : ℝ} (hr : 0 < r) {β : ℝ} (h1 : -π < β) (h2 : β ≤ π) :
    arg ((r : ℂ) * cexp (↑β * I)) = β := by
  rw [exp_mul_I]
  exact arg_mul_cos_add_sin_mul_I hr ⟨h1, h2⟩

/-- A real power in polar form, for `β ∈ (-π, π]`. -/
theorem polar_cpow {r : ℝ} (hr : 0 ≤ r) {β : ℝ} (h1 : -π < β) (h2 : β ≤ π) (c : ℝ) :
    ((r : ℂ) * cexp (↑β * I)) ^ (c : ℂ) = ↑(r ^ c) * cexp (↑(c * β) * I) := by
  rw [ofReal_mul_cpow hr, ofReal_cpow hr, cpow_def_of_ne_zero (exp_ne_zero _),
    log_exp (by simpa using h1) (by simpa using h2)]
  congr 2
  push_cast
  ring

/-- Every real power in polar form: `u^c = ‖u‖^c e^{ic arg u}`. -/
theorem cpow_ofReal_eq_polar (u : ℂ) (c : ℝ) :
    u ^ (c : ℂ) = ↑(‖u‖ ^ c) * cexp (↑(c * arg u) * I) := by
  conv_lhs => rw [← norm_mul_exp_arg_mul_I u]
  exact polar_cpow (norm_nonneg u) (neg_pi_lt_arg u) (arg_le_pi u) c

theorem mul_exp_eq_polar (z : ℂ) (β : ℝ) :
    z * cexp (↑β * I) = ↑‖z‖ * cexp (↑(arg z + β) * I) := by
  conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
  rw [mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

/-- Rotating changes the argument by the angle, inside `(-π, π]`. -/
theorem arg_mul_exp {z : ℂ} (hz : z ≠ 0) {β : ℝ} (h1 : -π < arg z + β) (h2 : arg z + β ≤ π) :
    arg (z * cexp (↑β * I)) = arg z + β := by
  rw [mul_exp_eq_polar, arg_polar (norm_pos_iff.2 hz) h1 h2]

/-- Rotating before a real power: `(z e^{iβ})^c = z^c e^{icβ}` when `arg z + β ∈ (-π, π]`. -/
theorem cpow_mul_exp (z : ℂ) {β : ℝ} (h1 : -π < arg z + β) (h2 : arg z + β ≤ π) (c : ℝ) :
    (z * cexp (↑β * I)) ^ (c : ℂ) = z ^ (c : ℂ) * cexp (↑(c * β) * I) := by
  rw [mul_exp_eq_polar, polar_cpow (norm_nonneg z) h1 h2, cpow_ofReal_eq_polar, mul_assoc,
    ← exp_add]
  congr 2
  push_cast
  ring

/-- Undoing a real power: `(u^a)^{1/a} = u` when `a · arg u ∈ (-π, π]`. -/
theorem cpow_cpow_inv {u : ℂ} {a : ℝ} (ha : 0 < a) (h1 : -π < u.arg * a) (h2 : u.arg * a ≤ π) :
    (u ^ (a : ℂ)) ^ ((a⁻¹ : ℝ) : ℂ) = u := by
  have him : (log u * (a : ℂ)).im = u.arg * a := by simp [mul_im, log_im]
  rw [← cpow_mul _ (him ▸ h1) (him ▸ h2), ← ofReal_mul, mul_inv_cancel₀ ha.ne', ofReal_one,
    cpow_one]

/-! ## Closed sectors -/

theorem isClosed_sec (α : ℝ) : IsClosed (sec α) :=
  (isClosed_le continuous_const continuous_im).inter
    (isClosed_le (continuous_im.mul continuous_const) (continuous_re.mul continuous_const))

theorem convex_sec (α : ℝ) : Convex ℝ (sec α) := by
  intro x hx y hy s t hs ht hst
  refine ⟨?_, ?_⟩
  · simp only [add_im, smul_im, smul_eq_mul]; nlinarith [hx.1, hy.1]
  · simp only [add_im, smul_im, add_re, smul_re, smul_eq_mul]; nlinarith [hx.2, hy.2]

theorem polar_mem_sec {r : ℝ} (hr : 0 ≤ r) {α β : ℝ} (hα : α ≤ π) (h0 : 0 ≤ β) (hβ : β ≤ α) :
    (r : ℂ) * cexp (↑β * I) ∈ sec α := by
  refine ⟨?_, ?_⟩
  · rw [polar_im]
    exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi h0 (hβ.trans hα))
  · rw [polar_im, polar_re]
    have hs : Real.sin (β - α) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    rw [Real.sin_sub] at hs
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hr hs]

/-- A point with argument in `[0, α]`, `α ≤ π`, lies in `sec α`. -/
theorem mem_sec_of_arg_mem {α : ℝ} (hα : α ≤ π) {w : ℂ} (h0 : 0 ≤ arg w) (h1 : arg w ≤ α) :
    w ∈ sec α := by
  rw [← norm_mul_exp_arg_mul_I w]
  exact polar_mem_sec (norm_nonneg w) hα h0 h1

/-- A point of `sec α`, `0 < α`, has argument in `[0, α]`. -/
theorem arg_mem_of_mem_sec {α : ℝ} (hα0 : 0 < α) {w : ℂ} (hw : w ∈ sec α) :
    0 ≤ w.arg ∧ w.arg ≤ α := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [hα0.le]
  obtain ⟨him, hcs⟩ := hw
  have ha0 : 0 ≤ w.arg := arg_nonneg_iff.2 him
  refine ⟨ha0, ?_⟩
  by_contra hlt
  push Not at hlt
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hre : w.re = ‖w‖ * Real.cos w.arg := (norm_mul_cos_arg w).symm
  have hreim : w.im = ‖w‖ * Real.sin w.arg := (norm_mul_sin_arg w).symm
  have hsin : 0 < Real.sin (w.arg - α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [arg_le_pi w])
  rw [Real.sin_sub] at hsin
  rw [hre, hreim] at hcs
  nlinarith [mul_pos hn hsin]

theorem mem_sec_of_mem_stdTri {u : ℂ} (hu : u ∈ stdTri) : u ∈ sec (π / 3) := by
  obtain ⟨h1, h2, -⟩ := mem_stdTri_iff.1 hu
  refine ⟨h1, ?_⟩
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
  nlinarith

theorem arg_mem_of_mem_stdTri {u : ℂ} (hu : u ∈ stdTri) : 0 ≤ arg u ∧ arg u ≤ π / 3 :=
  arg_mem_of_mem_sec (by positivity) (mem_sec_of_mem_stdTri hu)

/-- A point with argument in `[0, π/3]` and modulus at most `√3/2` lies in `stdTri`
(`im u + √3 re u = 2‖u‖ sin(arg u + π/3) ≤ √3`). -/
theorem mem_stdTri_of_arg {u : ℂ} (h0 : 0 ≤ arg u) (h1 : arg u ≤ π / 3) (hr : ‖u‖ ≤ √3 / 2) :
    u ∈ stdTri := by
  obtain ⟨him, hcs⟩ := mem_sec_of_arg_mem (by linarith [Real.pi_pos]) h0 h1
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three] at hcs
  refine mem_stdTri_iff.2 ⟨him, by nlinarith, ?_⟩
  have hre : u.re = ‖u‖ * Real.cos (arg u) := (norm_mul_cos_arg u).symm
  have hreim : u.im = ‖u‖ * Real.sin (arg u) := (norm_mul_sin_arg u).symm
  have hs : Real.sin (arg u + π / 3) ≤ 1 := Real.sin_le_one _
  rw [Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three] at hs
  rw [hre, hreim]
  nlinarith [mul_le_mul_of_nonneg_left hs (norm_nonneg u)]

/-! ## Face coordinates at a vertex -/

theorem deg_pos (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true) :
    0 < N.deg v := by
  rw [← length_linkArcs hN]
  exact List.length_pos_of_ne_nil (linkArcs_ne_nil hL)

theorem coneExp_pos (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true) :
    0 < N.coneExp v := by
  unfold Net.coneExp
  have := deg_pos hN hL
  positivity

theorem coneExp_ne_zero (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true) :
    (N.coneExp v : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (coneExp_pos hN hL).ne'

theorem coord_eq_zero {f : Fin N.V × Fin N.V × Fin N.V} {x : N.Amb} (hx : x ∈ N.faceSet f)
    {j : Fin N.V} (h1 : j ≠ f.1) (h2 : j ≠ f.2.1) (h3 : j ≠ f.2.2) : x j = 0 :=
  (mem_faceSet_iff.1 hx).2.2 j (by simp [Net.verts, h1, h2, h3])

theorem coord_nonneg {f : Fin N.V × Fin N.V × Fin N.V} {x : N.Amb} (hx : x ∈ N.faceSet f)
    (j : Fin N.V) : 0 ≤ x j :=
  (mem_faceSet_iff.1 hx).1 j

theorem faceMap_apply_fst {f : Fin N.V × Fin N.V × Fin N.V} (h₁ : f.1 ≠ f.2.1)
    (h₃ : f.2.2 ≠ f.1) (z : ℂ) : N.faceMap f z f.1 = (√2)⁻¹ * (1 - z.re - z.im / √3) := by
  simp only [faceMap, vtx, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
    ↓reduceIte, if_neg h₁, if_neg h₃.symm]
  ring

theorem faceMap_apply_snd {f : Fin N.V × Fin N.V × Fin N.V} (h₁ : f.1 ≠ f.2.1)
    (h₂ : f.2.1 ≠ f.2.2) (z : ℂ) : N.faceMap f z f.2.1 = (√2)⁻¹ * (z.re - z.im / √3) := by
  simp only [faceMap, vtx, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
    ↓reduceIte, if_neg h₁.symm, if_neg h₂]
  ring

theorem faceMap_apply_thd {f : Fin N.V × Fin N.V × Fin N.V} (h₂ : f.2.1 ≠ f.2.2)
    (h₃ : f.2.2 ≠ f.1) (z : ℂ) : N.faceMap f z f.2.2 = (√2)⁻¹ * (2 * z.im / √3) := by
  simp only [faceMap, vtx, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
    ↓reduceIte, if_neg h₃, if_neg h₂.symm]
  ring

/-- `devPt v k` inverts the face map of the `k`-th face at `v`. -/
theorem devPt_faceMap (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (k : ℕ) (z : ℂ) : N.devPt v k (N.faceMap (N.starFace v k) z) = z := by
  obtain ⟨h1, h2, h3⟩ := lv_ne hN hL k
  have e1 : N.faceMap (N.starFace v k) z (N.lv v k) = (√2)⁻¹ * (z.re - z.im / √3) :=
    faceMap_apply_snd (N := N) (f := N.starFace v k) h1 h2 z
  have e2 : N.faceMap (N.starFace v k) z (N.lv v (k + 1)) = (√2)⁻¹ * (2 * z.im / √3) :=
    faceMap_apply_thd (N := N) (f := N.starFace v k) h2 h3 z
  unfold Net.devPt
  rw [e1, e2]
  have h3' : √3 ≠ 0 := by positivity
  have h2' : √2 * (√2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  apply Complex.ext
  · simp only [add_re, ofReal_re, mul_re, ofReal_im, ω₆, zero_mul, sub_zero]
    rw [← mul_assoc, ← mul_assoc, h2']
    field_simp
    ring
  · simp only [add_im, ofReal_im, mul_im, ofReal_re, ω₆, zero_mul, add_zero, zero_add]
    rw [← mul_assoc, h2']
    field_simp

theorem faceMap_devPt (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    {k : ℕ} {x : N.Amb} (hx : x ∈ N.faceSet (N.starFace v k)) :
    N.faceMap (N.starFace v k) (N.devPt v k x) = x := by
  rw [← faceMap_image_stdTri] at hx
  obtain ⟨z, -, rfl⟩ := hx
  rw [devPt_faceMap hN hL]

theorem devPt_mem_stdTri (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    {k : ℕ} {x : N.Amb} (hx : x ∈ N.faceSet (N.starFace v k)) : N.devPt v k x ∈ stdTri := by
  rw [← faceMap_image_stdTri] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rwa [devPt_faceMap hN hL]

/-- In the `k`-th face at `v`, the distance from `v` is the modulus of the developed position. -/
theorem dist_vtx_eq_norm_devPt (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    {k : ℕ} {x : N.Amb} (hx : x ∈ N.faceSet (N.starFace v k)) :
    dist (N.vtx v) x = ‖N.devPt v k x‖ := by
  obtain ⟨h1, h2, h3⟩ := lv_ne hN hL k
  have := (faceMap_isometry (N := N) (f := N.starFace v k) h1 h2 h3).dist_eq 0 (N.devPt v k x)
  rw [faceMap_zero, faceMap_devPt hN hL hx, dist_zero_left] at this
  exact this

theorem vtx_mem_starFace (v : Fin N.V) (k : ℕ) : N.vtx v ∈ N.faceSet (N.starFace v k) :=
  mem_faceSet_vtx (Or.inl rfl)

theorem coFacial_of_starFace (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    {k : ℕ} {x y : N.Amb} (hx : x ∈ N.faceSet (N.starFace v k))
    (hy : y ∈ N.faceSet (N.starFace v k)) : N.CoFacial x y := by
  obtain ⟨f, hf, he⟩ := verts_starFace hN hL k
  exact ⟨f, hf, he ▸ hx, he ▸ hy⟩

theorem starFace_mem_surface (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    {k : ℕ} {x : N.Amb} (hx : x ∈ N.faceSet (N.starFace v k)) : x ∈ N.surface := by
  obtain ⟨f, hf, he⟩ := verts_starFace hN hL k
  exact Set.mem_iUnion₂.2 ⟨f, hf, he ▸ hx⟩

/-- The coordinates of a point of the `k`-th face at `v` sum to `1/√2` over its three vertices. -/
theorem sum_coords_starFace (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    {k : ℕ} {x : N.Amb} (hx : x ∈ N.faceSet (N.starFace v k)) :
    x v + x (N.lv v k) + x (N.lv v (k + 1)) = (√2)⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := lv_ne hN hL k
  obtain ⟨-, hs, hz⟩ := mem_faceSet_iff.1 hx
  rw [← hs, ← Finset.sum_subset (Finset.subset_univ (verts (N.starFace v k)))
    (fun j _ hj => hz j hj)]
  simp only [Net.verts, Net.starFace]
  rw [Finset.sum_insert (by simp [h1, Ne.symm h3]), Finset.sum_insert (by simp [h2]),
    Finset.sum_singleton]
  ring

/-- On the link (`x v = 0`) the distance from `v` is at least `√3/2`. -/
theorem norm_devPt_of_coord_zero (hN : N.ClosedOriented) {v : Fin N.V}
    (hL : N.linkCycleB v = true) {k : ℕ} {x : N.Amb} (hx : x ∈ N.faceSet (N.starFace v k))
    (h0 : x v = 0) : √3 / 2 ≤ ‖N.devPt v k x‖ := by
  have hs := sum_coords_starFace hN hL hx
  rw [h0, zero_add] at hs
  set s := √2 * x (N.lv v k) with hs_def
  set t := √2 * x (N.lv v (k + 1)) with ht_def
  have hst : s + t = 1 := by
    rw [hs_def, ht_def, ← mul_add, hs, mul_inv_cancel₀ (by positivity)]
  have hn : ‖N.devPt v k x‖ ^ 2 = s ^ 2 + s * t + t ^ 2 := by
    unfold Net.devPt
    rw [← hs_def, ← ht_def, Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, ω₆, zero_mul, sub_zero, add_im, mul_im,
      add_zero, zero_add]
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [h3]
  have hq : (√3 / 2) ^ 2 ≤ ‖N.devPt v k x‖ ^ 2 := by
    rw [hn, div_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg (s - t)]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hq

/-! ## The chart on the closed star -/

/-- Across the edge `(v, w_{k+1})` the charts of faces `k` and `k + 1` agree. -/
theorem sectorVal_succ (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    {k : ℕ} {x : N.Amb} (h0 : x (N.lv v k) = 0) (h2 : x (N.lv v (k + 2)) = 0)
    (hpos : 0 ≤ x (N.lv v (k + 1))) : N.sectorVal v k x = N.sectorVal v (k + 1) x := by
  have hd : (N.deg v : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (deg_pos hN hL).ne'
  have e1 : N.devPt v k x = ((√2 * x (N.lv v (k + 1)) : ℝ) : ℂ) * ω₆ := by
    simp [Net.devPt, h0]
  have e2 : N.devPt v (k + 1) x = ((√2 * x (N.lv v (k + 1)) : ℝ) : ℂ) := by
    simp [Net.devPt, h2]
  unfold Net.sectorVal
  have hdC : (N.deg v : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (deg_pos hN hL).ne'
  rw [e1, e2, cpow_ofReal_mul_ω₆ (mul_nonneg (Real.sqrt_nonneg 2) hpos), ← mul_assoc,
    mul_right_comm, ← exp_add]
  congr 2
  unfold Net.coneExp
  push_cast
  field_simp
  ring

/-- The charts of faces `k` and `deg v + k` are equal. -/
theorem sectorVal_deg_add (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (k : ℕ) (x : N.Amb) : N.sectorVal v (N.deg v + k) x = N.sectorVal v k x := by
  have hd : (N.deg v : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (deg_pos hN hL).ne'
  have hdev : N.devPt v (N.deg v + k) x = N.devPt v k x := by
    unfold Net.devPt
    rw [lv_deg_add hN hL, show N.deg v + k + 1 = N.deg v + (k + 1) by ring, lv_deg_add hN hL]
  unfold Net.sectorVal
  rw [hdev]
  congr 1
  have hdC : (N.deg v : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (deg_pos hN hL).ne'
  have : (↑(2 * π * ↑(N.deg v + k) / ↑(N.deg v)) * I : ℂ) =
      ↑(2 * π * ↑k / ↑(N.deg v)) * I + 2 * π * I := by
    push_cast
    field_simp
    ring
  rw [this, exp_add, exp_two_pi_mul_I, mul_one]

theorem sectorVal_of_zero (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    {k : ℕ} {x : N.Amb} (h0 : x (N.lv v k) = 0) (h1 : x (N.lv v (k + 1)) = 0) :
    N.sectorVal v k x = 0 := by
  unfold Net.sectorVal Net.devPt
  rw [h0, h1]
  simp [zero_cpow (coneExp_ne_zero hN hL)]

open Classical in
/-- **The chart is well defined on the closed star**: on the `k`-th face at `v` it is the chart
of that face, whichever face `starIdx` picked. -/
theorem starChartAmb_eq (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (h3 : 3 ≤ N.deg v) {k : ℕ} (hk : k < N.deg v) {x : N.Amb}
    (hx : x ∈ N.faceSet (N.starFace v k)) : N.starChartAmb v x = N.sectorVal v k x := by
  have hex : ∃ k, k < N.deg v ∧ x ∈ N.faceSet (N.starFace v k) := ⟨k, hk, hx⟩
  have hidx : N.starIdx v x = Nat.find hex := by
    unfold Net.starIdx
    rw [dif_pos hex]
  have hjspec := Nat.find_spec hex
  have hjle : Nat.find hex ≤ k := Nat.find_min' hex ⟨hk, hx⟩
  unfold Net.starChartAmb
  rw [hidx]
  generalize Nat.find hex = j at hjspec hjle ⊢
  obtain ⟨hjd, hxj⟩ := hjspec
  simp only [Net.starFace] at hx hxj
  have hv := fun i => (lv_ne hN hL i)
  rcases hjle.lt_or_eq with hjk | rfl
  swap
  · rfl
  by_cases hk1 : k = j + 1
  · subst hk1
    refine sectorVal_succ hN hL ?_ ?_ (coord_nonneg hx _)
    · exact coord_eq_zero hx (hv j).1.symm (lv_ne_lv hN hL (by omega) (by omega) (by omega)
        (by omega) (by omega)) (lv_ne_lv hN hL (by omega) (by omega) (by omega) (by omega)
        (by omega))
    · exact coord_eq_zero hxj (hv (j + 1)).2.2 (lv_ne_lv hN hL (by omega) (by omega) (by omega)
        (by omega) (by omega)) (hv (j + 1)).2.1.symm
  by_cases hw : j = 0 ∧ k = N.deg v - 1
  · obtain ⟨rfl, hk'⟩ := hw
    have hd1 : N.lv v (N.deg v - 1 + 2) = N.lv v 1 := by
      rw [show N.deg v - 1 + 2 = N.deg v + 1 by omega, lv_deg_add hN hL]
    have hdd : N.lv v (N.deg v) = N.lv v 0 := by simpa using lv_deg_add hN hL 0
    subst hk'
    have hx1 : x (N.lv v 1) = 0 := by
      refine coord_eq_zero hx (hv 0).2.2 ?_ ?_
      · exact lv_ne_lv hN hL (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [show N.deg v - 1 + 1 = N.deg v by omega, hdd]
        exact (hv 0).2.1.symm
    have hxd : x (N.lv v (N.deg v - 1)) = 0 :=
      coord_eq_zero hxj (hv (N.deg v - 1)).1.symm
        (lv_ne_lv hN hL (by omega) (by omega) (by omega) (by omega) (by omega))
        (lv_ne_lv hN hL (by omega) (by omega) (by omega) (by omega) (by omega))
    rw [sectorVal_succ hN hL hxd (by rw [hd1]; exact hx1) (coord_nonneg hx _),
      show N.deg v - 1 + 1 = N.deg v + 0 by omega, sectorVal_deg_add hN hL]
  · have e1 : x (N.lv v j) = 0 :=
      coord_eq_zero hx (hv j).1.symm
        (lv_ne_lv hN hL (by omega) (by omega) (by omega) (by omega) (by omega))
        (lv_ne_lv hN hL (by omega) (by omega) (by omega) (by omega) (by omega))
    have e2 : x (N.lv v (j + 1)) = 0 :=
      coord_eq_zero hx (hv j).2.2
        (lv_ne_lv hN hL (by omega) (by omega) (by omega) (by omega) (by omega))
        (lv_ne_lv hN hL (by omega) (by omega) (by omega) (by omega) (by omega))
    have e3 : x (N.lv v k) = 0 :=
      coord_eq_zero hxj (hv k).1.symm
        (lv_ne_lv hN hL (by omega) (by omega) (by omega) (by omega) (by omega))
        (lv_ne_lv hN hL (by omega) (by omega) (by omega) (by omega) (by omega))
    have e4 : x (N.lv v (k + 1)) = 0 :=
      coord_eq_zero hxj (hv k).2.2
        (lv_ne_lv hN hL (by omega) (by omega) (by omega) (by omega) (by omega))
        (lv_ne_lv hN hL (by omega) (by omega) (by omega) (by omega) (by omega))
    rw [sectorVal_of_zero hN hL e1 e2, sectorVal_of_zero hN hL e3 e4]

/-- The chart of a face in polar form. -/
theorem sectorVal_eq_polar (v : Fin N.V) (k : ℕ) (x : N.Amb) :
    N.sectorVal v k x = ↑(‖N.devPt v k x‖ ^ N.coneExp v) *
      cexp (↑(2 * π * k / N.deg v + N.coneExp v * arg (N.devPt v k x)) * I) := by
  unfold Net.sectorVal
  rw [cpow_ofReal_eq_polar, mul_left_comm, ← exp_add]
  congr 2
  push_cast
  ring

theorem norm_sectorVal (v : Fin N.V) (k : ℕ) (x : N.Amb) :
    ‖N.sectorVal v k x‖ = ‖N.devPt v k x‖ ^ N.coneExp v := by
  unfold Net.sectorVal
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_cpow_real]

/-- Rotating the chart of face `k` back by `2πk/d` gives `u^{6/d}`. -/
theorem sectorVal_mul_exp_neg (v : Fin N.V) (k : ℕ) (x : N.Amb) :
    N.sectorVal v k x * cexp (-(↑(2 * π * k / N.deg v) * I)) =
      N.devPt v k x ^ (N.coneExp v : ℂ) := by
  unfold Net.sectorVal
  rw [mul_comm, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

/-- `u^{6/d}` for `u ∈ stdTri` lies in the sector of angle `2π/d`. -/
theorem cpow_coneExp_mem_sec (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (h3 : 3 ≤ N.deg v) {u : ℂ} (hu : u ∈ stdTri) :
    u ^ (N.coneExp v : ℂ) ∈ sec (2 * π / N.deg v) := by
  obtain ⟨h0, h1⟩ := arg_mem_of_mem_stdTri hu
  have hd : (3 : ℝ) ≤ N.deg v := by exact_mod_cast h3
  have hd0 : (0 : ℝ) < N.deg v := by linarith
  have hc := coneExp_pos hN hL
  rw [cpow_ofReal_eq_polar]
  refine polar_mem_sec (Real.rpow_nonneg (norm_nonneg u) _) ?_ (mul_nonneg hc.le h0) ?_
  · rw [div_le_iff₀ hd0]
    nlinarith [Real.pi_pos]
  · unfold Net.coneExp
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd0]
    nlinarith [Real.pi_pos]

end FixedSep
