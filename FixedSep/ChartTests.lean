import FixedSep.Chart
import FixedSep.ChartMetric
import FixedSep.LinkTests
import FixedSep.FlatTests

/-!
# Validation tests for the cone charts at the vertices

Positive and negative controls for `FixedSep/Chart.lean` and `FixedSep/ChartMetric.lean` (G1 spec
`notes/g1-specs/2026-10-17-fixedsep-charts.md`, §3 Lean controls 1–5, and control 6 of G1 fix 4).
The negative controls each satisfy every part of `IsTriSurface` but one and fail a chart property;
control 5 checks values of the cone metric.
-/

set_option autoImplicit false

open scoped ENNReal Real Manifold ContDiff
open Complex

namespace FixedSep.ChartTests

open Net FixedSep FixedSep.Tests FixedSep.LinkTests FixedSep.FlatTests

/-! ## Positive controls -/

theorem octa_isTriSurface : octa.IsTriSurface :=
  ⟨(by decide : octa.closedOrientedB = true), by decide, by decide⟩

theorem tetra_isTriSurface : tetra.IsTriSurface :=
  ⟨(by decide : tetra.closedOrientedB = true), by decide, by decide⟩

theorem torus7_isTriSurface : torus7.IsTriSurface :=
  ⟨(by decide : torus7.closedOrientedB = true), by decide, by decide⟩

theorem bipyr7_isTriSurface : bipyr7.IsTriSurface :=
  ⟨(by decide : bipyr7.closedOrientedB = true), by decide, by decide⟩

set_option maxRecDepth 10000 in
theorem net14_isTriSurface : net14.IsTriSurface :=
  ⟨(by decide : net14.closedOrientedB = true), by decide, by decide⟩

instance : Fact octa.IsTriSurface := ⟨octa_isTriSurface⟩
instance : Fact torus7.IsTriSurface := ⟨torus7_isTriSurface⟩
instance : Fact bipyr7.IsTriSurface := ⟨bipyr7_isTriSurface⟩

/-- The octahedron is a complex manifold. -/
example : IsManifold 𝓘(ℂ) ω octa.FlatPt := inferInstance

/-- Genus one: no sphere hypothesis. -/
example : IsManifold 𝓘(ℂ) ω torus7.FlatPt := inferInstance

/-- Degree 7 at the two apexes: no degree bound. -/
example : IsManifold 𝓘(ℂ) ω bipyr7.FlatPt := inferInstance

/-- The route from a prime 6-net. -/
example : Fact octa.IsTriSurface := fact_isTriSurface octa_isPrimeSixNet

/-- The midpoint of edge `01` of the octahedron. -/
noncomputable def octaMid01 : octa.FlatPt :=
  ⟨midpoint ℝ (octa.vtx 0) (octa.vtx 1),
    Set.mem_iUnion₂.2 ⟨(0, 1, 2), by decide, midpoint_mem_faceSet (Or.inl rfl) (Or.inr (Or.inl rfl))⟩⟩

/-- At vertex `0` of the octahedron (`w₀ = 1`, degree 4) the midpoint of edge `01` develops to `1/2`
and has chart value `(1/2)^{3/2}`. -/
theorem octa_starChart_mid01 : octa.starChart 0 octaMid01 = ((2 : ℝ) ^ (-(3 / 2) : ℝ) : ℝ) := by
  have hx : octaMid01.pt ∈ octa.faceSet (octa.starFace 0 0) := by
    rw [(by decide : octa.starFace 0 0 = (0, 1, 2))]
    exact midpoint_mem_faceSet (Or.inl rfl) (Or.inr (Or.inl rfl))
  unfold Net.starChart
  rw [starChartAmb_eq_of_mem octa_isTriSurface.1 (octa_isTriSurface.2.1 0) (octa_isTriSurface.2.2 0)
    0 hx]
  unfold Net.sectorVal Net.devPt Net.coneExp
  rw [(by decide : octa.lv 0 0 = 1), (by decide : octa.lv 0 (0 + 1) = 2),
    (by decide : octa.deg 0 = 4)]
  have h1 : octaMid01.pt 1 = (√2)⁻¹ / 2 := by
    simp [octaMid01, midpoint_eq_smul_add, Net.vtx]
    ring
  have h2 : octaMid01.pt 2 = 0 := by
    simp [octaMid01, midpoint_eq_smul_add, Net.vtx]
  have h12 : √2 * ((√2)⁻¹ / 2) = (1 / 2 : ℝ) := by
    rw [mul_div_assoc', mul_inv_cancel₀ (by positivity)]
  rw [h1, h2, h12, mul_zero, ofReal_zero, zero_mul, add_zero, Nat.cast_zero, mul_zero, zero_div,
    ofReal_zero, zero_mul, exp_zero, one_mul, ← ofReal_cpow (by norm_num)]
  congr 1
  rw [show (6 : ℝ) / ((4 : ℕ) : ℝ) = 3 / 2 by norm_num, Real.rpow_neg (by norm_num),
    ← Real.inv_rpow (by norm_num), one_div]

/-! ## Negative control: degree 2 (control 3) -/

/-- Two doubled triangles: closed oriented and every link one cycle, but every degree is 2. -/
abbrev twoDihedra : Net := { V := 6, faces := [(0, 1, 2), (0, 2, 1), (3, 4, 5), (3, 5, 4)] }

theorem twoDihedra_closedOriented : twoDihedra.ClosedOriented :=
  (by decide : twoDihedra.closedOrientedB = true)

theorem twoDihedra_linkCycleB : ∀ v, twoDihedra.linkCycleB v = true := by decide

theorem twoDihedra_deg : ∀ v, twoDihedra.deg v = 2 := by decide

/-- Both faces at `0` span the same triangle, so the least index is always `0`. -/
theorem twoDihedra_starIdx (x : twoDihedra.Amb) : twoDihedra.starIdx 0 x = 0 := by
  classical
  unfold Net.starIdx
  split_ifs with h
  · rw [Nat.find_eq_zero]
    obtain ⟨k, hk, hx⟩ := h
    refine ⟨by decide, ?_⟩
    rw [twoDihedra_deg] at hk
    interval_cases k
    · exact hx
    · rwa [(by decide : twoDihedra.starFace 0 1 = (0, 2, 1)), faceSet_eq,
        (by decide : verts ((0, 2, 1) : Fin 6 × Fin 6 × Fin 6) = verts (twoDihedra.starFace 0 0)),
        ← faceSet_eq] at hx
  · rfl

/-- The chart at `0` takes values in the closed upper half plane: it is `u³` with `u` in the
sector `[0, π/3]`. -/
theorem twoDihedra_im_nonneg (p : twoDihedra.FlatPt) : 0 ≤ (twoDihedra.starChart 0 p).im := by
  obtain ⟨f, hf, hx⟩ := Set.mem_iUnion₂.1 p.mem
  have ha : 0 ≤ √2 * p.pt 1 := mul_nonneg (Real.sqrt_nonneg 2) (coord_nonneg hx 1)
  have hb : 0 ≤ √2 * p.pt 2 := mul_nonneg (Real.sqrt_nonneg 2) (coord_nonneg hx 2)
  unfold Net.starChart Net.starChartAmb
  rw [twoDihedra_starIdx]
  unfold Net.sectorVal Net.devPt Net.coneExp
  rw [(by decide : twoDihedra.lv 0 0 = 1), (by decide : twoDihedra.lv 0 (0 + 1) = 2),
    twoDihedra_deg, Nat.cast_zero, mul_zero, zero_div, ofReal_zero, zero_mul, exp_zero, one_mul,
    show (6 : ℝ) / ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ofReal_natCast, cpow_natCast]
  generalize √2 * p.pt 1 = a at ha
  generalize √2 * p.pt 2 = b at hb
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hω : ω₆.re = 1 / 2 ∧ ω₆.im = √3 / 2 := ⟨rfl, rfl⟩
  have key : (((a : ℂ) + (b : ℂ) * ω₆) ^ 3).im = 3 * √3 / 2 * b * (a ^ 2 + a * b) := by
    simp only [pow_succ, pow_zero, one_mul, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im,
      hω.1, hω.2]
    linear_combination (-(b ^ 3 * √3 / 8)) * h3
  rw [key]
  positivity

/-- So `-i/100`, inside the would-be target disc of radius `(√3/2)³`, is not a chart value. -/
theorem twoDihedra_not_onto :
    ‖(-I / 100 : ℂ)‖ < (√3 / 2) ^ twoDihedra.coneExp 0 ∧
      ∀ p, twoDihedra.starChart 0 p ≠ -I / 100 := by
  refine ⟨?_, fun p hp => ?_⟩
  · have hc : twoDihedra.coneExp 0 = ((3 : ℕ) : ℝ) := by
      unfold Net.coneExp; rw [twoDihedra_deg]; norm_num
    rw [hc, Real.rpow_natCast, norm_div, norm_neg, norm_I]
    have h1 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    have h2 : (1 / 2 : ℝ) ^ 3 ≤ (√3 / 2) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    norm_num at h2 ⊢
    linarith
  · have h := twoDihedra_im_nonneg p
    rw [hp] at h
    norm_num at h

/-- The right inverse fails at `-i/100`. -/
theorem twoDihedra_right_inv_fails :
    twoDihedra.starChart 0 (twoDihedra.chartInv twoDihedra_closedOriented 0 (-I / 100)) ≠ -I / 100 :=
  twoDihedra_not_onto.2 _

/-! ## Negative control: a link with two cycles (control 4) -/

theorem pinchedOcta_closedOriented : pinchedOcta.ClosedOriented :=
  (by decide : pinchedOcta.closedOrientedB = true)

theorem pinchedOcta_linkCycleB : pinchedOcta.linkCycleB 0 = false := by decide

theorem pinchedOcta_deg : pinchedOcta.deg 0 = 8 := by decide

/-- The midpoint of edge `06`, at flat distance `1/2 < √3/2` from vertex `0`, lies in none of the
faces `starFace 0 k`, `k < 8`: they run around the first link cycle `1, 2, 4, 5` only. -/
theorem pinchedOcta_source_not_star :
    ∃ p : pinchedOcta.FlatPt,
      edist (pinchedOcta.vtxPt pinchedOcta_closedOriented 0) p < ENNReal.ofReal (√3 / 2) ∧
        ∀ k < pinchedOcta.deg 0, p.pt ∉ pinchedOcta.faceSet (pinchedOcta.starFace 0 k) := by
  have hm : midpoint ℝ (pinchedOcta.vtx 0) (pinchedOcta.vtx 6) ∈ pinchedOcta.faceSet (0, 6, 7) :=
    midpoint_mem_faceSet (Or.inl rfl) (Or.inr (Or.inl rfl))
  have hf : ((0, 6, 7) : Fin 10 × Fin 10 × Fin 10) ∈ pinchedOcta.faces := by decide
  refine ⟨⟨_, Set.mem_iUnion₂.2 ⟨_, hf, hm⟩⟩, ?_, fun k hk hx => ?_⟩
  · show pinchedOcta.flatEDist (pinchedOcta.vtx 0) (midpoint ℝ (pinchedOcta.vtx 0) (pinchedOcta.vtx 6)) <
      _
    rw [flatEDist_eq_edist (x := pinchedOcta.vtx 0) ⟨_, hf, mem_faceSet_vtx (Or.inl rfl), hm⟩, edist_dist,
      dist_left_midpoint, dist_vtx (by decide)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have h1 : (1 : ℝ) < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    norm_num
    linarith
  · rw [pinchedOcta_deg] at hk
    have h6 : (6 : Fin 10) ∉ verts (pinchedOcta.starFace 0 k) := by
      have hall : ∀ j : Fin 8, (6 : Fin 10) ∉ verts (pinchedOcta.starFace 0 j) := by decide
      exact hall ⟨k, hk⟩
    have hz := (mem_faceSet_iff.1 hx).2.2 6 h6
    simp [midpoint_eq_smul_add, Net.vtx] at hz

/-! ## Control 5: cone-metric values (spec §3, part 2) -/

/-- At a degree-six vertex the cone metric is the Euclidean one. -/
theorem coneDist_six_instance (z w : ℂ) : coneDist 6 z w = ‖z - w‖ := coneDist_six z w

/-- At an octahedron vertex (degree 4) the chart is not an isometry: `coneDist 4 1 i = 1`, while
`‖1 − i‖ = √2`. -/
theorem coneDist_four_one_I : coneDist 4 1 I = 1 ∧ coneDist 4 1 I ≠ ‖1 - I‖ := by
  have hang : InnerProductGeometry.angle (1 : ℂ) I = π / 2 := by
    rw [Complex.angle_one_left I_ne_zero, arg_I, abs_of_pos (by positivity)]
  have hval : coneDist 4 1 I = 1 := by
    have hθ : ((4 : ℕ) : ℝ) / 6 * InnerProductGeometry.angle (1 : ℂ) I = π / 3 := by
      rw [hang]
      push_cast
      ring
    rw [coneDist_eq_lawCos, hθ, min_eq_left (by linarith [Real.pi_pos]), norm_one,
      Complex.norm_I, Real.one_rpow, lawCos, Real.cos_pi_div_three]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  intro h1
  have h2 : ‖(1 : ℂ) - I‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  rw [← h1] at h2
  norm_num at h2

/-- At a degree-7 vertex the truncation at `π` matters: `coneDist 7 1 (−1) = 2`. -/
theorem coneDist_seven_one_neg_one : coneDist 7 1 (-1) = 2 := by
  have hang : InnerProductGeometry.angle (1 : ℂ) (-1) = π := by
    rw [Complex.angle_one_left (neg_ne_zero.2 one_ne_zero), arg_neg_one, abs_of_pos Real.pi_pos]
  rw [coneDist_of_pi_le (d := 7) (z := 1) (w := -1)
    (by rw [hang]; push_cast; linarith [Real.pi_pos]), norm_neg, norm_one, Real.one_rpow]
  norm_num

/-- Without the truncation the formula gives `√(2 + √3) ≠ 2` there. -/
theorem lawCos_untruncated_seven :
    lawCos 1 1 ((7 : ℝ) / 6 * π) = √(2 + √3) ∧ √(2 + √3) ≠ 2 := by
  have hcos : Real.cos ((7 : ℝ) / 6 * π) = -(√3 / 2) := by
    rw [show (7 : ℝ) / 6 * π = π / 6 + π by ring, Real.cos_add_pi, Real.cos_pi_div_six]
  refine ⟨?_, ?_⟩
  · rw [lawCos, hcos]
    congr 1
    ring
  · intro h
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 + √3 by positivity)
    rw [h] at h2
    have h3 : √3 = 2 := by linarith
    have h4 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    rw [h3] at h4
    norm_num at h4

/-! ## Negative control: the empty net (control 6, G1 fix 4) -/

/-- The net with no vertices and no faces. -/
abbrev emptyNet : Net := { V := 0, faces := [] }

theorem emptyNet_not_closedOriented : ¬ emptyNet.ClosedOriented := by
  show ¬ (emptyNet.closedOrientedB = true)
  decide

theorem emptyNet_linkCycleB : ∀ v, emptyNet.linkCycleB v = true := fun v => v.elim0

theorem emptyNet_deg : ∀ v, 3 ≤ emptyNet.deg v := fun v => v.elim0

/-- Its surface is empty, so every chart conclusion holds vacuously. -/
theorem emptyNet_isEmpty : IsEmpty emptyNet.FlatPt :=
  ⟨fun p => by simpa [Net.surface] using p.mem⟩

end FixedSep.ChartTests
