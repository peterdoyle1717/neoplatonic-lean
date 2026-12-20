import FixedSep.Tube

/-!
# The tube (E4, part 2): controls
-/

set_option autoImplicit false

namespace FixedSep.TubeTests

noncomputable section

open FixedSep Complex FixedSep.LatChart FixedSep.EdgeForm FixedSep.SeamBand FixedSep.Tube
open scoped Real

/-- **The seam faces' constant `9200` is within 0.4% of the bound it rounds**: for every `ℓ > 0`,
`(64/(3√3))(3 (2π/ℓ)³ + seamDelta ℓ/2)` exceeds `9160/ℓ³` (its main term is `512 π³/(√3 ℓ³) ≈ 9165.6/ℓ³`). -/
theorem seam_dterm_gt {ℓ : ℝ} (hℓ : 0 < ℓ) :
    9160 / ℓ ^ 3 < 64 / (3 * √3) * (3 * (2 * π / ℓ) ^ 3 + seamDelta ℓ / 2) := by
  have hsd : 0 ≤ seamDelta ℓ := by unfold seamDelta; positivity
  have hs3 : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : (0 : ℝ) < √3 := by positivity
  have hπ3 : (31.0035 : ℝ) < π ^ 3 := by
    have h1 : (3.1415 : ℝ) ^ 3 < π ^ 3 := by gcongr; exact Real.pi_gt_d4
    linarith [show (31.0035 : ℝ) < 3.1415 ^ 3 by norm_num]
  have key : 9160 < 512 * π ^ 3 / √3 := by
    rw [lt_div_iff₀ hs0]; nlinarith
  have e : 64 / (3 * √3) * (3 * (2 * π / ℓ) ^ 3) = 512 * π ^ 3 / √3 / ℓ ^ 3 := by
    field_simp; ring
  have hpos : 0 ≤ 64 / (3 * √3) * (seamDelta ℓ / 2) := by positivity
  calc 9160 / ℓ ^ 3 < 512 * π ^ 3 / √3 / ℓ ^ 3 := by gcongr
    _ = 64 / (3 * √3) * (3 * (2 * π / ℓ) ^ 3) := e.symm
    _ ≤ 64 / (3 * √3) * (3 * (2 * π / ℓ) ^ 3 + seamDelta ℓ / 2) := by rw [mul_add]; linarith

/-- **The flat star from (U5) stops short of the ends** (why the ends go with the bulk): at the bottom of
(U5)'s range, strip height `ℓ`, the bound `269 · cylEta` exceeds the `1/20` that `seam_star_of_cyl` needs. -/
theorem cylEta_bottom_gt {ℓ H : ℝ} (hℓ : 0 < ℓ) : 1 / 20 < 269 * Cyl.cylEta ℓ H ℓ := by
  have h7 : Real.exp 7 < 1100 := by
    have e : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc Real.exp 1 ^ 7 < 2.7182818286 ^ 7 := by
          gcongr; exact Real.exp_one_lt_d9
      _ < 1100 := by norm_num
  have h2π : Real.exp (2 * π) < 1100 :=
    (Real.exp_lt_exp.2 (by linarith [Real.pi_lt_d2])).trans h7
  have hneg : 1 / 1100 < Real.exp (-2 * π * ℓ / ℓ) := by
    rw [show -2 * π * ℓ / ℓ = -(2 * π) by field_simp, Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos _) h2π
  have h2 := Real.exp_pos (-2 * π * (H - ℓ) / ℓ)
  unfold Cyl.cylEta
  linarith

/-- **The strip point against the model row** (conventions): at Lemma P's model `(A_E, ω A_E)` with `Λ = 0`,
`½ Re (λ₀ + 2πiεs/ℓ)` at the strip point `s` of `v` is `rowX A_E (ω A_E) v` plus a constant, the same for all
`v`. -/
theorem strip_row_model {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) (z₀ : ℂ) (ε : ℤ) (lam₀ : ℂ)
    (v : ℤ × ℤ) :
    (lam₀ + 2 * π * I * ε * stripPt c z₀ v / ‖latZ c‖).re / 2 =
      rowX (expE c.1 c.2 ε) (ω * expE c.1 c.2 ε) v + (lam₀.re - (expE c.1 c.2 ε * z₀).re) / 2 := by
  have hz : latZ c = latPt c.1 c.2 := rfl
  have hc0 : latPt c.1 c.2 ≠ 0 := norm_pos_iff.1 hc
  have hn : ((‖latPt c.1 c.2‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc0)
  have e1 : 2 * π * I * (ε : ℂ) * stripPt c z₀ v / ((‖latZ c‖ : ℝ) : ℂ) =
      expE c.1 c.2 ε * (latPt v.1 v.2 - z₀) := by
    rw [expE, stripPt, hz]
    push_cast
    field_simp
  have e2 : (expE c.1 c.2 ε * latPt v.1 v.2).re / 2 = rowX (expE c.1 c.2 ε) (ω * expE c.1 c.2 ε) v := by
    rw [rowX_eq_re]; congr 2; rw [latPt]; ring
  rw [Complex.add_re, e1, mul_sub, Complex.sub_re]
  linarith [e2]

end

end FixedSep.TubeTests
