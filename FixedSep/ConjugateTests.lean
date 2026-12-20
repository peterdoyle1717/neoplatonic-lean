import FixedSep.Conjugate
import FixedSep.ChartTests

/-!
# Validation tests for the harmonic conjugate

Lean controls 1–8 of the G1 spec `notes/g1-specs/2026-10-18-fixedsep-conjugate.md`, §3, for `FixedSep/Cocycle.lean`
and `FixedSep/Conjugate.lean`: without the cut `0 ≤ Im z` the lens leaves the face; the seven-vertex torus meets
every hypothesis of `exists_potential` but Euler's formula and has a closed edge function with no potential; the
hypotheses on the edge function are necessary; the moment of a singular part is unique; `IsConj`, the conclusion of
`exists_conjugate` as a predicate, survives adding an imaginary constant, so the conjugate is not unique, and one
function does not carry two moments, so the clause at the vertex is not vacuous. The numerical checks are
`notes/g1-specs/checks/conjugate_spec_check_v2.py`, with the controls `sphereTorus` and `pinchedOcta` for the
hypotheses `connectedB` and `linkCycleB` (§7, fix 1).
-/

section ConjugateTests

set_option autoImplicit false

open Complex Metric Set Filter Topology InnerProductSpace
open scoped Real

namespace FixedSep.ConjugateTests

open FixedSep FixedSep.Tests Net

/-! ## 1. The cut `0 ≤ Im z` in the half-lens -/

/-- Without the cut `0 ≤ Im z`, the two discs of radius `√3/2` about `0` and `1` reach outside the
standard face: `1/2 − i/10` lies in both and not in the face. -/
theorem lens_without_cut :
    (⟨1 / 2, -1 / 10⟩ : ℂ) ∈ ball (0 : ℂ) (√3 / 2) ∩ ball 1 (√3 / 2) ∧
      (⟨1 / 2, -1 / 10⟩ : ℂ) ∉ stdTri := by
  have hr : (0 : ℝ) < √3 / 2 := by positivity
  have hr2 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, sq_sqrt3]; norm_num
  refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
  · rw [mem_ball_zero_iff, norm_lt_iff_sq hr, hr2]
    norm_num
  · rw [mem_ball_iff_norm, norm_lt_iff_sq hr, hr2, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    norm_num
  · have h0 := (mem_stdTri_iff.1 h).1
    norm_num at h0

/-! ## 2. Euler's formula in `exists_potential` -/

/-- On the seven-vertex torus, the steps along the first lattice direction, as a function of
`y − x` (the torus is the triangular lattice modulo the sublattice `m + 3n ≡ 0 mod 7`). -/
def torusStep (d : Fin 7) : ℤ := ![0, 1, -1, 0, 0, 1, -1] d

/-- The edge function `x → y ↦ torusStep (y − x)`. -/
def torusC (x y : Fin 7) : ℝ := (torusStep (y - x) : ℝ)

/-- The torus meets every hypothesis of `exists_potential` except Euler's formula. -/
theorem torus7_hyps : torus7.ClosedOriented ∧ torus7.connectedB = true ∧
    (∀ w, torus7.linkCycleB w = true) ∧ torus7.eulerB = false :=
  ⟨FixedSep.ChartTests.torus7_isTriSurface.1, by decide,
    FixedSep.ChartTests.torus7_isTriSurface.2.1, by decide⟩

set_option maxRecDepth 10000 in
/-- On the torus there is an antisymmetric edge function with zero face sums and no potential, so
`exists_potential` needs Euler's formula: its sum along the closed path `0 → 1 → ⋯ → 6 → 0` is
`7`, and every `a y − a x` sums to `0` along a closed path. -/
theorem not_exists_potential_torus7 :
    ∃ c : Fin torus7.V → Fin torus7.V → ℝ,
      (∀ x y, (x, y) ∈ torus7.dedges → c y x = -c x y) ∧
      (∀ f ∈ torus7.faces, c f.1 f.2.1 + c f.2.1 f.2.2 + c f.2.2 f.1 = 0) ∧
      ¬ ∃ a : Fin torus7.V → ℝ, ∀ x y, (x, y) ∈ torus7.dedges → c x y = a y - a x := by
  refine ⟨torusC, fun x y _ => ?_, fun f hf => ?_, ?_⟩
  · have h : ∀ x y : Fin 7, torusStep (x - y) = -torusStep (y - x) := by decide
    simp only [torusC]
    exact_mod_cast h x y
  · have h : ∀ f ∈ torus7.faces,
        torusStep (f.2.1 - f.1) + torusStep (f.2.2 - f.2.1) + torusStep (f.1 - f.2.2) = 0 := by
      decide
    simp only [torusC]
    exact_mod_cast h f hf
  · rintro ⟨a, ha⟩
    have hs : ∀ x y : Fin 7, y - x = 1 → torusC x y = 1 := by
      intro x y h
      have h1 : torusStep 1 = 1 := by decide
      simp only [torusC, h, h1, Int.cast_one]
    have e0 := (hs 0 1 (by decide)).symm.trans (ha 0 1 (by decide))
    have e1 := (hs 1 2 (by decide)).symm.trans (ha 1 2 (by decide))
    have e2 := (hs 2 3 (by decide)).symm.trans (ha 2 3 (by decide))
    have e3 := (hs 3 4 (by decide)).symm.trans (ha 3 4 (by decide))
    have e4 := (hs 4 5 (by decide)).symm.trans (ha 4 5 (by decide))
    have e5 := (hs 5 6 (by decide)).symm.trans (ha 5 6 (by decide))
    have e6 := (hs 6 0 (by decide)).symm.trans (ha 6 0 (by decide))
    linarith

/-- The hypotheses of `exists_potential` on `c` are necessary: a coboundary is antisymmetric and
has zero face sums. -/
theorem potential_hyps {N : Net} (a : Fin N.V → ℝ) :
    (∀ x y, (fun x y => a y - a x) y x = -(fun x y => a y - a x) x y) ∧
      ∀ f : Fin N.V × Fin N.V × Fin N.V,
        (a f.2.1 - a f.1) + (a f.2.2 - a f.2.1) + (a f.1 - a f.2.2) = 0 :=
  ⟨fun _ _ => by ring, fun _ => by ring⟩

/-! ## 3. The singular clause fixes the moment -/

/-- If `g − μ/ζ` and `g − μ'/ζ` are both analytic at `0`, then `μ = μ'`. -/
theorem moment_unique {g : ℂ → ℂ} {μ μ' : ℂ} (h : AnalyticAt ℂ (fun ζ => g ζ - μ * ζ⁻¹) 0)
    (h' : AnalyticAt ℂ (fun ζ => g ζ - μ' * ζ⁻¹) 0) : μ = μ' := by
  have hd : AnalyticAt ℂ (fun ζ => (μ' - μ) * ζ⁻¹) 0 :=
    (h.sub h').congr (Eventually.of_forall fun ζ => by simp only [Pi.sub_apply]; ring)
  have ht : Tendsto (fun ζ : ℂ => ζ * ((μ' - μ) * ζ⁻¹)) (𝓝[≠] 0)
      (𝓝 (0 * ((μ' - μ) * (0 : ℂ)⁻¹))) :=
    ((continuous_id.tendsto 0).mul hd.continuousAt).mono_left nhdsWithin_le_nhds
  have ht' : Tendsto (fun ζ : ℂ => ζ * ((μ' - μ) * ζ⁻¹)) (𝓝[≠] 0) (𝓝 (μ' - μ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ (hζ : ζ ≠ 0)
    field_simp
  have e := tendsto_nhds_unique ht' ht
  rw [zero_mul] at e
  linear_combination -e

/-! ## 4. The conclusion of `exists_conjugate` -/

variable {N : Net} [hF : Fact N.IsTriSurface]

/-- The conclusion of `exists_conjugate`, as a predicate. -/
def IsConj (v : Fin N.V) (U : N.FlatPt → ℝ) (μ : ℂ) (Z : N.FlatPt → ℂ) : Prop :=
  (∀ x, x ≠ N.vtxPt hF.out.1 v → (Z x).re = U x) ∧
    (∀ w, ∀ x ∈ (N.vertexChart hF.out w).source, x ≠ N.vtxPt hF.out.1 v →
      AnalyticAt ℂ (Z ∘ (N.vertexChart hF.out w).symm) (N.vertexChart hF.out w x)) ∧
    AnalyticAt ℂ (fun ζ => Z ((N.vertexChart hF.out v).symm ζ) - μ * ζ⁻¹) 0

theorem exists_isConj (hC : N.connectedB = true) (hE : N.eulerB = true) {v : Fin N.V}
    {U : N.FlatPt → ℝ} {μ : ℂ} (hU : ∀ x, x ≠ N.vtxPt hF.out.1 v → HarmonicAtPt U x)
    (hsing : HarmonicAt (fun ζ => U ((N.vertexChart hF.out v).symm ζ) - (μ * ζ⁻¹).re) 0) :
    ∃ Z, IsConj v U μ Z :=
  exists_conjugate hC hE hU hsing

/-- The conjugate is not unique: adding an imaginary constant keeps the conclusion. -/
theorem isConj_add_I {v : Fin N.V} {U : N.FlatPt → ℝ} {μ : ℂ} {Z : N.FlatPt → ℂ}
    (hZ : IsConj v U μ Z) (c : ℝ) : IsConj v U μ (fun x => Z x + c * I) := by
  obtain ⟨h1, h2, h3⟩ := hZ
  refine ⟨fun x hx => by simp [h1 x hx], fun w x hx hxp => ?_, ?_⟩
  · exact (h2 w x hx hxp).add analyticAt_const
  · exact (h3.add (analyticAt_const (v := (c * I : ℂ)))).congr
      (Eventually.of_forall fun ζ => by simp only [Pi.add_apply]; ring)

/-- The moment is determined by `Z`: the clause at the vertex is not vacuous. -/
theorem isConj_moment_unique {v : Fin N.V} {U U' : N.FlatPt → ℝ} {μ μ' : ℂ} {Z : N.FlatPt → ℂ}
    (hZ : IsConj v U μ Z) (hZ' : IsConj v U' μ' Z) : μ = μ' :=
  moment_unique hZ.2.2 hZ'.2.2

end FixedSep.ConjugateTests

end ConjugateTests
