import FixedSep.TubeNet

/-!
# The tube on the net (E4, part 3): controls
-/

set_option autoImplicit false

namespace FixedSep.TubeNetTests

noncomputable section

open FixedSep Net Complex Seam LatChart LatDev LatBand FixedSep.EdgeForm FixedSep.SeamBand
  FixedSep.SeamAssembly FixedSep.SeamLoad DiscBound FixedSep.Tube FixedSep.TubeNet
open scoped Real

/-- **`tube_placed` discharges `tube_net`** (the statements fit): under `tube_placed`'s hypotheses,
reference angles on the net whose defect at every label of either seam is at most `7300/ℓ²`. -/
theorem tube_net_of_placed {N : Net} {hP : N.IsPrimeSixNet} {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    {x₀ : Fin N.V} {k₀ : ℕ} (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hℓ : 4644 ≤ ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c)
    (hpole : ∀ u : ℤ × ℤ, ‖latZ u‖ < R → |bandY c (latZ u)| < Y → devLabel N x₀ k₀ u ≠ h₀)
    {z₀ : ℂ} {H : ℝ} (hz₀ : -Y + 1 + √3 / 3 ≤ bandY c z₀)
    (hz₀H : bandY c z₀ + H + 1 + √3 / 3 ≤ Y) (hH : 2 * seamHt ‖latZ c‖ + ‖latZ c‖ ≤ H) :
    ∃ T Tf : ℤ, ∃ θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ,
      (∀ v, IsSeam c T v → |(N.faces.map fun g =>
        ∑ j, if N.faceVertex g j = bandLabel N x₀ k₀ c v then θ g j else 0).sum - 2 * π| ≤
          7300 / ‖latZ c‖ ^ 2) ∧
      ∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → |(N.faces.map fun g =>
        ∑ j, if N.faceVertex g j = bandLabel N x₀ k₀ c v then θ g j else 0).sum - 2 * π| ≤
          7300 / ‖latZ c‖ ^ 2 := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hℓ1 : 1 ≤ ‖latZ c‖ := by linarith
  obtain ⟨-, -, A, B, -, -, -, -, T, Tf, -, -, t2, t3, t4, t5, -, -, -, hsn, -, -, hsf, -, -, -,
    -, -, a, b, hnear, hfar⟩ :=
    tube_placed hU h6 hcone hℓ hcR hclose hband hembc hpole hz₀ hz₀H hH
  obtain ⟨-, -, θ, -, -, hdef, -⟩ := tube_net h h6 hcone (by linarith) hcR hclose hband hembc hz₀
    hz₀H hH t2 t3 t4 t5 hnear hfar
  refine ⟨T, Tf, θ, fun v hv => ?_, fun v hv => ?_⟩
  · rw [hdef v (abs_bandY_add_one_lt_near hℓ1 hz₀ hz₀H hH t2 t3 hv)]
    exact hsn v hv
  · rw [hdef v (abs_bandY_add_one_lt_far hℓ1 hz₀ hz₀H hH t4 t5 hv)]
    exact hsf v hv

/-- **The seams' share of `‖d‖_{ℓ²}` is `O(ℓ^{-5/2})`** (proof §5, "Seams"): `40ℓ` faces with three
angles each within `9200/ℓ³` give `10156800000/ℓ⁵`, whose square root is below `100781/ℓ^{5/2}`. -/
theorem seam_sq_const {ℓ : ℝ} (hℓ : 0 < ℓ) :
    40 * ℓ * (3 * (9200 / ℓ ^ 3) ^ 2) = 10156800000 / ℓ ^ 5 ∧
      √(10156800000 / ℓ ^ 5) < 100781 / (ℓ ^ 2 * √ℓ) := by
  refine ⟨by field_simp; ring, ?_⟩
  have hs : 0 < √ℓ := Real.sqrt_pos.2 hℓ
  have hsq : √ℓ ^ 2 = ℓ := Real.sq_sqrt hℓ.le
  rw [Real.sqrt_lt' (by positivity)]
  have e : (100781 / (ℓ ^ 2 * √ℓ)) ^ 2 = 100781 ^ 2 / ℓ ^ 5 := by
    rw [div_pow, mul_pow, hsq]
    ring
  rw [e]
  gcongr
  norm_num

/-- **Depth is not invariant off the period** (why the reference needs uniqueness modulo `c`): for
`c = (1, 0)`, thresholds `T = 1`, `Tf = 2`, the face `((0,0), (1,0), (0,1))` is two-sided deep and
its translate by `(0, 1)` is not. -/
theorem deep2_translate_off_period :
    Deep2 (1, 0) 1 2 ((0, 0), (1, 0), (0, 1)) ∧
      ¬Deep2 (1, 0) 1 2 (transFace ((0, 0), (1, 0), (0, 1)) (0, 1)) := by
  simp [Deep2, fH, cH, transFace]

end

end FixedSep.TubeNetTests
