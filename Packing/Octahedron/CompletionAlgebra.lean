import Packing.Octahedron.NormalizedGram
import Mathlib

/-!
# Completion coordinates and the quartic

Scalar completion data of the preformal proof, Section 4, in explicit real
variables: pair sums `s_i`, pair differences `δ_i`, the products `π_i`,
the divided-difference denominators `σ_i`, the wall values `w_i`, the
linear forms `L_i = 2w + π_i` and `R_i = 4(w - w_i)`, and the quartic

`F = Σ δ_i² L_i R_j R_k + 2(w-2) R_0 R_1 R_2`.

Every statement here is a polynomial or rational identity discharged by
`ring` or `field_simp; ring` under displayed nonvanishing hypotheses.  No
analytic, geometric, or selection claim is made in this file.
-/

namespace Packing.Octahedron

noncomputable section

open OctVertex

/-- Pair sum `s_i = x_{A_i} + x_{B_i}`. -/
def pairSum (x : OctVertex → ℝ) (i : Fin 3) : ℝ := x (A i) + x (B i)

/-- Pair difference `δ_i = x_{A_i} - x_{B_i}`. -/
def pairDiff (x : OctVertex → ℝ) (i : Fin 3) : ℝ := x (A i) - x (B i)

/-! ## Scalar data in explicit variables -/

def eTwo (s0 s1 s2 : ℝ) : ℝ := s0 * s1 + s0 * s2 + s1 * s2

def wWall0 (s0 s1 s2 : ℝ) : ℝ := (s0 ^ 2 - eTwo s0 s1 s2) / 4
def wWall1 (s0 s1 s2 : ℝ) : ℝ := (s1 ^ 2 - eTwo s0 s1 s2) / 4
def wWall2 (s0 s1 s2 : ℝ) : ℝ := (s2 ^ 2 - eTwo s0 s1 s2) / 4

def sigma0 (s0 s1 s2 : ℝ) : ℝ := (s0 - s1) * (s0 - s2)
def sigma1 (s0 s1 s2 : ℝ) : ℝ := (s1 - s0) * (s1 - s2)
def sigma2 (s0 s1 s2 : ℝ) : ℝ := (s2 - s0) * (s2 - s1)

def L0 (_s0 s1 s2 w : ℝ) : ℝ := 2 * w + s1 * s2
def L1 (s0 _s1 s2 w : ℝ) : ℝ := 2 * w + s0 * s2
def L2 (s0 s1 _s2 w : ℝ) : ℝ := 2 * w + s0 * s1

def R0 (s0 s1 s2 w : ℝ) : ℝ := 4 * (w - wWall0 s0 s1 s2)
def R1 (s0 s1 s2 w : ℝ) : ℝ := 4 * (w - wWall1 s0 s1 s2)
def R2 (s0 s1 s2 w : ℝ) : ℝ := 4 * (w - wWall2 s0 s1 s2)

/-- The rank-four completion quartic (A.2) / (4.1). -/
def quartic (s0 s1 s2 d0 d1 d2 w : ℝ) : ℝ :=
  d0 ^ 2 * L0 s0 s1 s2 w * R1 s0 s1 s2 w * R2 s0 s1 s2 w +
  d1 ^ 2 * L1 s0 s1 s2 w * R0 s0 s1 s2 w * R2 s0 s1 s2 w +
  d2 ^ 2 * L2 s0 s1 s2 w * R0 s0 s1 s2 w * R1 s0 s1 s2 w +
  2 * (w - 2) * R0 s0 s1 s2 w * R1 s0 s1 s2 w * R2 s0 s1 s2 w

/-- Coefficient of `w^0` in the completion quartic. -/
def quarticCoeff0 (s0 s1 s2 d0 d1 d2 : ℝ) : ℝ :=
  d0^2*s0^2*s1^3*s2 + 2*d0^2*s0^2*s1^2*s2^2 + d0^2*s0^2*s1*s2^3 - d0^2*s0*s1^4*s2 + d0^2*s0*s1^3*s2^2 + d0^2*s0*s1^2*s2^3 - d0^2*s0*s1*s2^4 - d0^2*s1^4*s2^2 + 2*d0^2*s1^3*s2^3 - d0^2*s1^2*s2^4 - d1^2*s0^4*s1*s2 - d1^2*s0^4*s2^2 + d1^2*s0^3*s1^2*s2 + d1^2*s0^3*s1*s2^2 + 2*d1^2*s0^3*s2^3 + 2*d1^2*s0^2*s1^2*s2^2 + d1^2*s0^2*s1*s2^3 - d1^2*s0^2*s2^4 + d1^2*s0*s1^2*s2^3 - d1^2*s0*s1*s2^4 - d2^2*s0^4*s1^2 - d2^2*s0^4*s1*s2 + 2*d2^2*s0^3*s1^3 + d2^2*s0^3*s1^2*s2 + d2^2*s0^3*s1*s2^2 - d2^2*s0^2*s1^4 + d2^2*s0^2*s1^3*s2 + 2*d2^2*s0^2*s1^2*s2^2 - d2^2*s0*s1^4*s2 + d2^2*s0*s1^3*s2^2 + 4*s0^4*s1^2 + 8*s0^4*s1*s2 + 4*s0^4*s2^2 - 8*s0^3*s1^3 - 8*s0^3*s1^2*s2 - 8*s0^3*s1*s2^2 - 8*s0^3*s2^3 + 4*s0^2*s1^4 - 8*s0^2*s1^3*s2 - 8*s0^2*s1^2*s2^2 - 8*s0^2*s1*s2^3 + 4*s0^2*s2^4 + 8*s0*s1^4*s2 - 8*s0*s1^3*s2^2 - 8*s0*s1^2*s2^3 + 8*s0*s1*s2^4 + 4*s1^4*s2^2 - 8*s1^3*s2^3 + 4*s1^2*s2^4

/-- Coefficient of `w^1` in the completion quartic. -/
def quarticCoeff1 (s0 s1 s2 d0 d1 d2 : ℝ) : ℝ :=
  2*d0^2*s0^2*s1^2 + 4*d0^2*s0^2*s1*s2 + 2*d0^2*s0^2*s2^2 - 2*d0^2*s0*s1^3 + 10*d0^2*s0*s1^2*s2 + 10*d0^2*s0*s1*s2^2 - 2*d0^2*s0*s2^3 - 6*d0^2*s1^3*s2 + 12*d0^2*s1^2*s2^2 - 6*d0^2*s1*s2^3 - 2*d1^2*s0^3*s1 - 6*d1^2*s0^3*s2 + 2*d1^2*s0^2*s1^2 + 10*d1^2*s0^2*s1*s2 + 12*d1^2*s0^2*s2^2 + 4*d1^2*s0*s1^2*s2 + 10*d1^2*s0*s1*s2^2 - 6*d1^2*s0*s2^3 + 2*d1^2*s1^2*s2^2 - 2*d1^2*s1*s2^3 - 6*d2^2*s0^3*s1 - 2*d2^2*s0^3*s2 + 12*d2^2*s0^2*s1^2 + 10*d2^2*s0^2*s1*s2 + 2*d2^2*s0^2*s2^2 - 6*d2^2*s0*s1^3 + 10*d2^2*s0*s1^2*s2 + 4*d2^2*s0*s1*s2^2 - 2*d2^2*s1^3*s2 + 2*d2^2*s1^2*s2^2 - 2*s0^4*s1^2 - 4*s0^4*s1*s2 - 2*s0^4*s2^2 + 4*s0^3*s1^3 + 4*s0^3*s1^2*s2 + 4*s0^3*s1*s2^2 + 32*s0^3*s1 + 4*s0^3*s2^3 + 32*s0^3*s2 - 2*s0^2*s1^4 + 4*s0^2*s1^3*s2 + 4*s0^2*s1^2*s2^2 - 64*s0^2*s1^2 + 4*s0^2*s1*s2^3 - 64*s0^2*s1*s2 - 2*s0^2*s2^4 - 64*s0^2*s2^2 - 4*s0*s1^4*s2 + 4*s0*s1^3*s2^2 + 32*s0*s1^3 + 4*s0*s1^2*s2^3 - 64*s0*s1^2*s2 - 4*s0*s1*s2^4 - 64*s0*s1*s2^2 + 32*s0*s2^3 - 2*s1^4*s2^2 + 4*s1^3*s2^3 + 32*s1^3*s2 - 2*s1^2*s2^4 - 64*s1^2*s2^2 + 32*s1*s2^3

/-- Coefficient of `w^2` in the completion quartic. -/
def quarticCoeff2 (s0 s1 s2 d0 d1 d2 : ℝ) : ℝ :=
  16*d0^2*s0*s1 + 16*d0^2*s0*s2 - 8*d0^2*s1^2 + 32*d0^2*s1*s2 - 8*d0^2*s2^2 - 8*d1^2*s0^2 + 16*d1^2*s0*s1 + 32*d1^2*s0*s2 + 16*d1^2*s1*s2 - 8*d1^2*s2^2 - 8*d2^2*s0^2 + 32*d2^2*s0*s1 + 16*d2^2*s0*s2 - 8*d2^2*s1^2 + 16*d2^2*s1*s2 - 16*s0^3*s1 - 16*s0^3*s2 + 32*s0^2*s1^2 + 32*s0^2*s1*s2 + 32*s0^2*s2^2 + 64*s0^2 - 16*s0*s1^3 + 32*s0*s1^2*s2 + 32*s0*s1*s2^2 - 192*s0*s1 - 16*s0*s2^3 - 192*s0*s2 - 16*s1^3*s2 + 32*s1^2*s2^2 + 64*s1^2 - 16*s1*s2^3 - 192*s1*s2 + 64*s2^2

/-- Coefficient of `w^3` in the completion quartic. -/
def quarticCoeff3 (s0 s1 s2 d0 d1 d2 : ℝ) : ℝ :=
  32*d0^2 + 32*d1^2 + 32*d2^2 - 32*s0^2 + 96*s0*s1 + 96*s0*s2 - 32*s1^2 + 96*s1*s2 - 32*s2^2 - 256

/-- The quartic has constant leading coefficient `128`. -/
theorem quartic_expand (s0 s1 s2 d0 d1 d2 w : ℝ) :
    quartic s0 s1 s2 d0 d1 d2 w =
      128 * w ^ 4 + quarticCoeff3 s0 s1 s2 d0 d1 d2 * w ^ 3 +
      quarticCoeff2 s0 s1 s2 d0 d1 d2 * w ^ 2 +
      quarticCoeff1 s0 s1 s2 d0 d1 d2 * w + quarticCoeff0 s0 s1 s2 d0 d1 d2 := by
  unfold quartic L0 L1 L2 R0 R1 R2 wWall0 wWall1 wWall2 eTwo
    quarticCoeff0 quarticCoeff1 quarticCoeff2 quarticCoeff3
  ring

/-- `2 L_i - σ_i = R_i`. -/
theorem two_L0_sub_sigma0 (s0 s1 s2 w : ℝ) :
    2 * L0 s0 s1 s2 w - sigma0 s0 s1 s2 = R0 s0 s1 s2 w := by
  unfold L0 sigma0 R0 wWall0 eTwo; ring

theorem two_L1_sub_sigma1 (s0 s1 s2 w : ℝ) :
    2 * L1 s0 s1 s2 w - sigma1 s0 s1 s2 = R1 s0 s1 s2 w := by
  unfold L1 sigma1 R1 wWall1 eTwo; ring

theorem two_L2_sub_sigma2 (s0 s1 s2 w : ℝ) :
    2 * L2 s0 s1 s2 w - sigma2 s0 s1 s2 = R2 s0 s1 s2 w := by
  unfold L2 sigma2 R2 wWall2 eTwo; ring

/-- `L_i(w_i) = σ_i / 2`: the wall value of the linear form. -/
theorem L2_at_wWall2 (s0 s1 s2 : ℝ) :
    L2 s0 s1 s2 (wWall2 s0 s1 s2) = sigma2 s0 s1 s2 / 2 := by
  unfold L2 wWall2 sigma2 eTwo; ring

/-- `F(w_2) = 8 δ_2² σ_2 (w_2 - w_0)(w_2 - w_1)` (Section 6.4, case 1). -/
theorem quartic_at_wWall2 (s0 s1 s2 d0 d1 d2 : ℝ) :
    quartic s0 s1 s2 d0 d1 d2 (wWall2 s0 s1 s2) =
      8 * d2 ^ 2 * sigma2 s0 s1 s2 *
        (wWall2 s0 s1 s2 - wWall0 s0 s1 s2) * (wWall2 s0 s1 s2 - wWall1 s0 s1 s2) := by
  unfold quartic L0 L1 L2 R0 R1 R2 wWall0 wWall1 wWall2 sigma2 eTwo; ring

/-! ## Divided-difference identities (4.0e), (8.5) on distinct sums -/

theorem sigma0_ne_zero {s0 s1 s2 : ℝ} (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) : sigma0 s0 s1 s2 ≠ 0 :=
  mul_ne_zero (sub_ne_zero.2 h01) (sub_ne_zero.2 h02)

theorem sigma1_ne_zero {s0 s1 s2 : ℝ} (h01 : s0 ≠ s1) (h12 : s1 ≠ s2) : sigma1 s0 s1 s2 ≠ 0 :=
  mul_ne_zero (sub_ne_zero.2 h01.symm) (sub_ne_zero.2 h12)

theorem sigma2_ne_zero {s0 s1 s2 : ℝ} (h02 : s0 ≠ s2) (h12 : s1 ≠ s2) : sigma2 s0 s1 s2 ≠ 0 :=
  mul_ne_zero (sub_ne_zero.2 h02.symm) (sub_ne_zero.2 h12.symm)

section DistinctSums

variable {s0 s1 s2 : ℝ} (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2)
include h01 h02 h12

theorem sum_inv_sigma :
    1 / sigma0 s0 s1 s2 + 1 / sigma1 s0 s1 s2 + 1 / sigma2 s0 s1 s2 = 0 := by
  have h01' : s0 - s1 ≠ 0 := sub_ne_zero.2 h01
  have h02' : s0 - s2 ≠ 0 := sub_ne_zero.2 h02
  have h12' : s1 - s2 ≠ 0 := sub_ne_zero.2 h12
  have h10' : s1 - s0 ≠ 0 := sub_ne_zero.2 h01.symm
  have h20' : s2 - s0 ≠ 0 := sub_ne_zero.2 h02.symm
  have h21' : s2 - s1 ≠ 0 := sub_ne_zero.2 h12.symm
  unfold sigma0 sigma1 sigma2
  field_simp
  ring

theorem sum_s_div_sigma :
    s0 / sigma0 s0 s1 s2 + s1 / sigma1 s0 s1 s2 + s2 / sigma2 s0 s1 s2 = 0 := by
  have h01' : s0 - s1 ≠ 0 := sub_ne_zero.2 h01
  have h02' : s0 - s2 ≠ 0 := sub_ne_zero.2 h02
  have h12' : s1 - s2 ≠ 0 := sub_ne_zero.2 h12
  have h10' : s1 - s0 ≠ 0 := sub_ne_zero.2 h01.symm
  have h20' : s2 - s0 ≠ 0 := sub_ne_zero.2 h02.symm
  have h21' : s2 - s1 ≠ 0 := sub_ne_zero.2 h12.symm
  unfold sigma0 sigma1 sigma2
  field_simp
  ring

/-- (4.0e): `Σ L_i / σ_i = 1`. -/
theorem sum_L_div_sigma (w : ℝ) :
    L0 s0 s1 s2 w / sigma0 s0 s1 s2 + L1 s0 s1 s2 w / sigma1 s0 s1 s2 +
      L2 s0 s1 s2 w / sigma2 s0 s1 s2 = 1 := by
  have h01' : s0 - s1 ≠ 0 := sub_ne_zero.2 h01
  have h02' : s0 - s2 ≠ 0 := sub_ne_zero.2 h02
  have h12' : s1 - s2 ≠ 0 := sub_ne_zero.2 h12
  have h10' : s1 - s0 ≠ 0 := sub_ne_zero.2 h01.symm
  have h20' : s2 - s0 ≠ 0 := sub_ne_zero.2 h02.symm
  have h21' : s2 - s1 ≠ 0 := sub_ne_zero.2 h12.symm
  unfold L0 L1 L2 sigma0 sigma1 sigma2
  field_simp
  ring

/-- (4.0e): `Σ s_i L_i / σ_i = 0`. -/
theorem sum_sL_div_sigma (w : ℝ) :
    s0 * L0 s0 s1 s2 w / sigma0 s0 s1 s2 + s1 * L1 s0 s1 s2 w / sigma1 s0 s1 s2 +
      s2 * L2 s0 s1 s2 w / sigma2 s0 s1 s2 = 0 := by
  have h01' : s0 - s1 ≠ 0 := sub_ne_zero.2 h01
  have h02' : s0 - s2 ≠ 0 := sub_ne_zero.2 h02
  have h12' : s1 - s2 ≠ 0 := sub_ne_zero.2 h12
  have h10' : s1 - s0 ≠ 0 := sub_ne_zero.2 h01.symm
  have h20' : s2 - s0 ≠ 0 := sub_ne_zero.2 h02.symm
  have h21' : s2 - s1 ≠ 0 := sub_ne_zero.2 h12.symm
  unfold L0 L1 L2 sigma0 sigma1 sigma2
  field_simp
  ring

end DistinctSums

/-! ## The distinct-sum chart (4.2) and the normalized rank identity (8.6c) -/

/-- (4.2): with `a_i = 2 σ_i / L_i`, `4 - a_i = 2 R_i / L_i`. -/
theorem four_sub_chart0 (s0 s1 s2 w : ℝ) (hL : L0 s0 s1 s2 w ≠ 0) :
    4 - 2 * sigma0 s0 s1 s2 / L0 s0 s1 s2 w = 2 * R0 s0 s1 s2 w / L0 s0 s1 s2 w := by
  rw [← two_L0_sub_sigma0]
  field_simp
  ring

theorem four_sub_chart1 (s0 s1 s2 w : ℝ) (hL : L1 s0 s1 s2 w ≠ 0) :
    4 - 2 * sigma1 s0 s1 s2 / L1 s0 s1 s2 w = 2 * R1 s0 s1 s2 w / L1 s0 s1 s2 w := by
  rw [← two_L1_sub_sigma1]
  field_simp
  ring

theorem four_sub_chart2 (s0 s1 s2 w : ℝ) (hL : L2 s0 s1 s2 w ≠ 0) :
    4 - 2 * sigma2 s0 s1 s2 / L2 s0 s1 s2 w = 2 * R2 s0 s1 s2 w / L2 s0 s1 s2 w := by
  rw [← two_L2_sub_sigma2]
  field_simp
  ring

/-- (8.6c) in cleared form: with `B_i = 2 R_i / L_i`, the quartic is
`-2 R_0 R_1 R_2 (2 - Σ δ_i² / B_i - w)`.  Hence `F = 0` is equivalent to
`w = 2 - Σ δ_i²/B_i` when all `R_i ≠ 0`. -/
theorem quartic_eq_rank_identity (s0 s1 s2 d0 d1 d2 w : ℝ)
    (hR0 : R0 s0 s1 s2 w ≠ 0) (hR1 : R1 s0 s1 s2 w ≠ 0) (hR2 : R2 s0 s1 s2 w ≠ 0) :
    quartic s0 s1 s2 d0 d1 d2 w =
      -2 * R0 s0 s1 s2 w * R1 s0 s1 s2 w * R2 s0 s1 s2 w *
        (2 - (d0 ^ 2 * L0 s0 s1 s2 w / (2 * R0 s0 s1 s2 w) +
              d1 ^ 2 * L1 s0 s1 s2 w / (2 * R1 s0 s1 s2 w) +
              d2 ^ 2 * L2 s0 s1 s2 w / (2 * R2 s0 s1 s2 w)) - w) := by
  unfold quartic
  field_simp
  ring

/-! ## Tied strata: (4.6)–(4.8), (5.1)–(5.2) -/

/-- The wall factor on a two-tie: `L_h = 2w + ST`. -/
def Lh (S T w : ℝ) : ℝ := 2 * w + S * T

/-- The nonwall quadratic `Q` of (5.1). -/
def Qtie (S T d0 d1 d2 w : ℝ) : ℝ :=
  (d0 ^ 2 + d1 ^ 2 + 4 * w - 8) * (4 * w + S ^ 2 + 2 * S * T - T ^ 2) +
    2 * d2 ^ 2 * (2 * w + S ^ 2)

/-- (4.6)/(5.1): on `s_0 = s_1 = S`, `s_2 = T`, `F = 2 L_h² Q`. -/
theorem quartic_two_tie (S T d0 d1 d2 w : ℝ) :
    quartic S S T d0 d1 d2 w = 2 * Lh S T w ^ 2 * Qtie S T d0 d1 d2 w := by
  unfold quartic L0 L1 L2 R0 R1 R2 wWall0 wWall1 wWall2 eTwo Lh Qtie; ring

/-- The collision residual `C(r)` of (5.2)/(D.1). -/
def collisionC (S T d0 d1 d2 : ℝ) : ℝ :=
  (S + T) * (d0 ^ 2 + d1 ^ 2 - 2 * S * T - 8) + 2 * S * d2 ^ 2

/-- (5.2): `Q(w_0) = (S - T) C(r)` at `w_0 = -ST/2`. -/
theorem Qtie_at_wall (S T d0 d1 d2 : ℝ) :
    Qtie S T d0 d1 d2 (-(S * T) / 2) = (S - T) * collisionC S T d0 d1 d2 := by
  unfold Qtie collisionC; ring

/-- `Q` has leading coefficient `16` in `w`. -/
theorem Qtie_expand (S T d0 d1 d2 w : ℝ) :
    Qtie S T d0 d1 d2 w =
      16 * w ^ 2 + (4 * (S ^ 2 + 2 * S * T - T ^ 2) + 4 * (d0 ^ 2 + d1 ^ 2 - 8) + 4 * d2 ^ 2) * w +
      ((d0 ^ 2 + d1 ^ 2 - 8) * (S ^ 2 + 2 * S * T - T ^ 2) + 2 * d2 ^ 2 * S ^ 2) := by
  unfold Qtie; ring

/-- The two-tie wall values: `w_0 = w_1 = -ST/2` and `w_2 = (T² - S² - 2ST)/4`. -/
theorem wWall0_two_tie (S T : ℝ) : wWall0 S S T = -(S * T) / 2 := by
  unfold wWall0 eTwo; ring

theorem wWall1_two_tie (S T : ℝ) : wWall1 S S T = -(S * T) / 2 := by
  unfold wWall1 eTwo; ring

/-- (5.5)/(5.8): `w_2 - w_0 = (T² - S²)/4` on the two-tie. -/
theorem wWall2_sub_wall_two_tie (S T : ℝ) :
    wWall2 S S T - (-(S * T) / 2) = (T ^ 2 - S ^ 2) / 4 := by
  unfold wWall2 eTwo; ring

/-- (4.8): on the all-tie, `F = 4 (s² + 2w)³ (Σ δ_i² + 4w - 8)`. -/
theorem quartic_all_tie (s d0 d1 d2 w : ℝ) :
    quartic s s s d0 d1 d2 w =
      4 * (s ^ 2 + 2 * w) ^ 3 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + 4 * w - 8) := by
  unfold quartic L0 L1 L2 R0 R1 R2 wWall0 wWall1 wWall2 eTwo; ring

/-- The all-tie nonwall root gap: `w_* - w_0 = (2s² + 8 - Σ δ_i²)/4`. -/
theorem all_tie_root_gap (s d0 d1 d2 : ℝ) :
    (8 - d0 ^ 2 - d1 ^ 2 - d2 ^ 2) / 4 - (-(s ^ 2) / 2) =
      (2 * s ^ 2 + 8 - d0 ^ 2 - d1 ^ 2 - d2 ^ 2) / 4 := by
  ring

/-! ## The tied scalar equation (4.5)/(4.7) -/

/-- `Δ² = (S-T)²/2`, `m² = δ_2²/2`, `E = (2S² + 8 - δ_0² - δ_1²)/8`. -/
def tiePhi (S T d2 a : ℝ) : ℝ := (S - T) ^ 2 / (2 * a) + d2 ^ 2 / (2 * (4 - a))

def tieE (S d0 d1 : ℝ) : ℝ := (2 * S ^ 2 + 8 - d0 ^ 2 - d1 ^ 2) / 8

/-- (4.7): with `w = σ/a - S²/2` and `σ = (S-T)²`,
`Q = 8 σ (4-a)/a (φ(a) - E)`. -/
theorem Qtie_eq_phi (S T d0 d1 d2 a : ℝ) (ha : a ≠ 0) (ha4 : 4 - a ≠ 0) :
    Qtie S T d0 d1 d2 ((S - T) ^ 2 / a - S ^ 2 / 2) =
      8 * (S - T) ^ 2 * (4 - a) / a * (tiePhi S T d2 a - tieE S d0 d1) := by
  unfold Qtie tiePhi tieE
  field_simp
  ring

/-! ## The four-half-angle threshold data of Section 5 -/

/-- `E_x = 2z + α² + β² - 1` at the larger endpoint `x = (S+d)/2` of the
wider tied pair, with `A = 2S + d`, `B = S + T + d`, `α = e/A`,
`β² = h²/B²`, `z = 4(x² - 1)/(AB)`; the argument is `h²`. -/
def halfExcess (S T d e h2 : ℝ) : ℝ :=
  2 * (4 * (((S + d) / 2) ^ 2 - 1) / ((2 * S + d) * (S + T + d))) +
    (e / (2 * S + d)) ^ 2 + h2 / (S + T + d) ^ 2 - 1

/-- (5.5): the collision value of `h²`. -/
def collisionH2 (S T d e : ℝ) : ℝ := (S + T) * (2 * S * T + 8 - d ^ 2 - e ^ 2) / (2 * S)

/-- The nonnegative numerator `N_c` of (5.7). -/
def collisionN (S T d e : ℝ) : ℝ :=
  (d ^ 2 - e ^ 2) * (2 * S ^ 2 + 2 * S * T - d ^ 2) +
    2 * d * (2 * S * (S ^ 2 - 4) + d * (S * (2 * S - T) - 4) + 2 * S * d ^ 2 + d ^ 3)

/-- (5.5) is `C(r) = 0`. -/
theorem collisionC_at_collisionH2 (S T d e : ℝ) (hS : S ≠ 0) :
    (S + T) * (d ^ 2 + e ^ 2 - 2 * S * T - 8) + 2 * S * collisionH2 S T d e = 0 := by
  unfold collisionH2
  field_simp
  ring

/-- (5.6)–(5.7): on the collision locus, `E_x = (S-T) N_c / (2 S A² B²)`. -/
theorem halfExcess_collision (S T d e : ℝ) (hS : S ≠ 0) (hA : 2 * S + d ≠ 0)
    (hB : S + T + d ≠ 0) :
    halfExcess S T d e (collisionH2 S T d e) =
      (S - T) * collisionN S T d e / (2 * S * (2 * S + d) ^ 2 * (S + T + d) ^ 2) := by
  unfold halfExcess collisionH2 collisionN
  field_simp
  ring

/-- (6.6a): `E_x(h²) - E_x(h_c²) = C(r) / (2 S B²)`, with
`C(r) = (S+T)(d² + e² - 2ST - 8) + 2 S h²`. -/
theorem halfExcess_sub_collision (S T d e h2 : ℝ) (hS : S ≠ 0) (hA : 2 * S + d ≠ 0)
    (hB : S + T + d ≠ 0) :
    halfExcess S T d e h2 - halfExcess S T d e (collisionH2 S T d e) =
      ((S + T) * (d ^ 2 + e ^ 2 - 2 * S * T - 8) + 2 * S * h2) / (2 * S * (S + T + d) ^ 2) := by
  unfold halfExcess collisionH2
  field_simp
  ring

/-- Every displayed term of `N_c` is nonnegative on the physical bounds. -/
theorem collisionN_nonneg {S T d e : ℝ} (hT : 2 < T) (hST : T ≤ S) (he : 0 ≤ e) (hed : e ≤ d)
    (hd : d < S - 2) : 0 ≤ collisionN S T d e := by
  unfold collisionN
  have h1 : 0 ≤ d ^ 2 - e ^ 2 := by nlinarith
  have h2 : 0 < 2 * S ^ 2 + 2 * S * T - d ^ 2 := by nlinarith
  have h3 : 0 < S ^ 2 - 4 := by nlinarith
  have h4 : 0 < S * (2 * S - T) - 4 := by nlinarith
  have hd0 : 0 ≤ d := le_trans he hed
  have hS : 0 < S := by linarith
  have t1 : 0 ≤ (d ^ 2 - e ^ 2) * (2 * S ^ 2 + 2 * S * T - d ^ 2) := mul_nonneg h1 h2.le
  have t2 : 0 ≤ 2 * S * (S ^ 2 - 4) := by positivity
  have t3 : 0 ≤ d * (S * (2 * S - T) - 4) := mul_nonneg hd0 h4.le
  have t4 : 0 ≤ 2 * S * d ^ 2 := by positivity
  have t5 : 0 ≤ d ^ 3 := pow_nonneg hd0 3
  have hsum : 0 ≤ 2 * S * (S ^ 2 - 4) + d * (S * (2 * S - T) - 4) + 2 * S * d ^ 2 + d ^ 3 := by
    linarith
  have t6 : 0 ≤ 2 * d * (2 * S * (S ^ 2 - 4) + d * (S * (2 * S - T) - 4) + 2 * S * d ^ 2 + d ^ 3) :=
    mul_nonneg (by linarith) hsum
  linarith

end

end Packing.Octahedron
