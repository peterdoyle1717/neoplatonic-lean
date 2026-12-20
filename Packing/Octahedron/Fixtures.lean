import Packing.Octahedron.CompletionAlgebra
import Packing.Octahedron.FourPointWall

/-!
# Exact G1 fixtures

The exact rational fixtures of `notes/experiments/2026-09-02-octahedron-g1-witness.py`
(this repository) and of the council script
`chat/euclid/council/rigidity-analog-2026-08-27/two-tie-wall-repair-check.py`,
replayed by `norm_num` on the Lean definitions.  These are kernel-checked rational identities, not imported
certificates.

* distinct pair sums: `s = (3,4,5)`, `δ = (19/28, 31/21, 187/84)`, `w = 0`,
  `L = (20,15,12)`, `R = (38,31,22)`, `A = (1/5, -2/15, 1/3)`, `B = (19/5, 62/15, 11/3)`;
* lower tie: `s = (3,3,5)`, `δ = (1/4, 1/4, 5/4)`, `w = 3/2`;
* upper tie: `s = (6,6,4)`, `δ = (16/9, 16/9, 34/27)`, `w = 0`;
* two-tie collision: `s = (11,11,3)`, `δ = (7,5,0)`, `w = -33/2`, `L_h = 0`;
* the collision companion half-angle excess `1424/17661 > 0`.
-/

namespace Packing.Octahedron

/-! ## Distinct pair sums -/

example : quartic 3 4 5 (19/28) (31/21) (187/84) 0 = 0 := by
  norm_num [quartic, L0, L1, L2, R0, R1, R2, wWall0, wWall1, wWall2, eTwo]

example : L0 3 4 5 0 = 20 ∧ L1 3 4 5 0 = 15 ∧ L2 3 4 5 0 = 12 := by
  norm_num [L0, L1, L2]

example : R0 3 4 5 0 = 38 ∧ R1 3 4 5 0 = 31 ∧ R2 3 4 5 0 = 22 := by
  norm_num [R0, R1, R2, wWall0, wWall1, wWall2, eTwo]

/-- `A_i = 2 σ_i / L_i` on the distinct fixture. -/
example : 2 * sigma0 3 4 5 / L0 3 4 5 0 = 1/5 ∧ 2 * sigma1 3 4 5 / L1 3 4 5 0 = -2/15 ∧
    2 * sigma2 3 4 5 / L2 3 4 5 0 = 1/3 := by
  norm_num [sigma0, sigma1, sigma2, L0, L1, L2]

/-- `B_i = 2 R_i / L_i` on the distinct fixture. -/
example : 2 * R0 3 4 5 0 / L0 3 4 5 0 = 19/5 ∧ 2 * R1 3 4 5 0 / L1 3 4 5 0 = 62/15 ∧
    2 * R2 3 4 5 0 / L2 3 4 5 0 = 11/3 := by
  norm_num [R0, R1, R2, L0, L1, L2, wWall0, wWall1, wWall2, eTwo]

/-- `w_top = -11/2 < 0 = w` on the distinct fixture. -/
example : wWall0 3 4 5 = -19/2 ∧ wWall1 3 4 5 = -31/4 ∧ wWall2 3 4 5 = -11/2 := by
  norm_num [wWall0, wWall1, wWall2, eTwo]

/-! ## Lower tie -/

example : quartic 3 3 5 (1/4) (1/4) (5/4) (3/2) = 0 := by
  norm_num [quartic, L0, L1, L2, R0, R1, R2, wWall0, wWall1, wWall2, eTwo]

/-- The lower-tie fixture is a root of the nonwall factor `Q`, with `a = 2/3`
and `w = σ/a - S²/2 = 3/2`. -/
example : Qtie 3 5 (1/4) (1/4) (5/4) (3/2) = 0 := by
  norm_num [Qtie]

example : ((3:ℝ) - 5) ^ 2 / (2/3) - 3 ^ 2 / 2 = 3/2 := by norm_num

/-! ## Upper tie -/

example : quartic 6 6 4 (16/9) (16/9) (34/27) 0 = 0 := by
  norm_num [quartic, L0, L1, L2, R0, R1, R2, wWall0, wWall1, wWall2, eTwo]

example : Qtie 6 4 (16/9) (16/9) (34/27) 0 = 0 := by
  norm_num [Qtie]

/-! ## Two-tie collision wall -/

example : Lh 11 3 (-33/2) = 0 := by norm_num [Lh]

example : quartic 11 11 3 7 5 0 (-33/2) = 0 := by
  norm_num [quartic, L0, L1, L2, R0, R1, R2, wWall0, wWall1, wWall2, eTwo]

example : L0 11 11 3 (-33/2) = 0 ∧ L1 11 11 3 (-33/2) = 0 ∧
    R0 11 11 3 (-33/2) = 0 ∧ R1 11 11 3 (-33/2) = 0 := by
  norm_num [L0, L1, R0, R1, wWall0, wWall1, eTwo]

/-- The collision residual vanishes on the collision companion radii. -/
example : collisionC 11 3 7 5 0 = 0 := by norm_num [collisionC]

/-- The collision companion half-angle excess is `1424/17661 > 0`. -/
example : halfExcess 11 3 7 5 (collisionH2 11 3 7 5) = 1424/17661 := by
  norm_num [halfExcess, collisionH2]

example : (0:ℝ) < 1424/17661 := by norm_num

/-- The same value through the factorization (5.6)–(5.7). -/
example : (11 - 3 : ℝ) * collisionN 11 3 7 5 / (2 * 11 * (2 * 11 + 7) ^ 2 * (11 + 3 + 7) ^ 2) =
    1424/17661 := by
  norm_num [collisionN]

end Packing.Octahedron
