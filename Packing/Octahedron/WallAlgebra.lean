import Packing.Octahedron.CompletionAlgebra
import Mathlib

/-!
# Wall algebra: the on-chart two-tie wall and the collision derivative

Pure identities from Sections 5 and 6.2 of the preformal proof.

* The all-nonzero on-chart wall (5.9)–(5.14): on `s = (S,S,T)` with `S > T`,
  `y_0 + y_1 = -T/(2D)`, `y_2 = S/(2D)` with `D = S - T`; after the sign table
  gives equal half-widths `d_0/(4y_0-1) = d_1/(1-4y_1) = q`, write
  `d_1 = d_0 + p`, `q = Dp/(2S)`; the rank identity (8.6c) at `w_0` gives the
  explicit `h²` of (5.12), and the half-angle excess at the wider pair's larger
  endpoint factors as `d_1 D N_o / (4S² A_1² B_1²)` with the positive `N_o` of
  (5.14).
* The collision derivative (6.5a): at a unique-top equal-endpoint collision
  with `s_2 = 2a`, `δ_2 = 0`, `F'(w_2) = 2 σ_2 J` with
  `J/(A²B²) = -1 + α² + β² + 2z`.
-/

namespace Packing.Octahedron

noncomputable section

/-! ## The on-chart wall (5.9)–(5.14) -/

/-- `q = D p / (2S)`. -/
def wallQ (S T p : ℝ) : ℝ := (S - T) * p / (2 * S)

/-- `y_0 = (1 + d/q)/4`. -/
def wallY0 (S T d p : ℝ) : ℝ := (1 + d / wallQ S T p) / 4

/-- `y_1 = (1 - (d+p)/q)/4`. -/
def wallY1 (S T d p : ℝ) : ℝ := (1 - (d + p) / wallQ S T p) / 4

/-- `y_2 = S/(2D)`. -/
def wallY2 (S T : ℝ) : ℝ := S / (2 * (S - T))

/-- (5.9): `y_0 + y_1 = -T/(2D)`. -/
theorem wallY0_add_wallY1 (S T d p : ℝ) (_hS : S ≠ 0) (hD : S - T ≠ 0) (hp : p ≠ 0) :
    wallY0 S T d p + wallY1 S T d p = -T / (2 * (S - T)) := by
  unfold wallY0 wallY1 wallQ
  field_simp
  ring

/-- (5.10): `d_0/(4y_0 - 1) = q`. -/
theorem wall_split0 (S T d p : ℝ) (hS : S ≠ 0) (hD : S - T ≠ 0) (hp : p ≠ 0) (hd : d ≠ 0) :
    d / (4 * wallY0 S T d p - 1) = wallQ S T p := by
  unfold wallY0 wallQ
  field_simp
  ring

/-- (5.10): `d_1/(1 - 4y_1) = q`. -/
theorem wall_split1 (S T d p : ℝ) (hS : S ≠ 0) (hD : S - T ≠ 0) (hp : p ≠ 0) (hd : d + p ≠ 0) :
    (d + p) / (1 - 4 * wallY1 S T d p) = wallQ S T p := by
  unfold wallY1 wallQ
  field_simp
  ring

/-- `B_2 = 4 - 1/y_2 = 2(S+T)/S`. -/
theorem wallB2 (S T : ℝ) (hS : S ≠ 0) (_hD : S - T ≠ 0) :
    4 - 1 / wallY2 S T = 2 * (S + T) / S := by
  unfold wallY2
  field_simp
  ring

/-- (5.12): the value of `h²` forced by the rank identity (8.6c) at `w_0`. -/
def wallH2 (S T d p : ℝ) : ℝ :=
  (S + T) * (4 * S ^ 2 * T + 16 * S - S * (d + (d + p)) ^ 2 - T * (d - (d + p)) ^ 2) /
    (4 * S ^ 2)

/-- `B_0 = 4 - 1/y_0 = 4d/(q + d)` on the split `4y_0 - 1 = d/q`. -/
theorem wallB0 (S T d p : ℝ) (hq : wallQ S T p ≠ 0) (hqd : wallQ S T p + d ≠ 0) :
    4 - 1 / wallY0 S T d p = 4 * d / (wallQ S T p + d) := by
  unfold wallY0
  field_simp
  ring

/-- `B_1 = 4 - 1/y_1 = 4(d+p)/(d + p - q)` on the split `1 - 4y_1 = (d+p)/q`. -/
theorem wallB1 (S T d p : ℝ) (hq : wallQ S T p ≠ 0) (hqd : d + p - wallQ S T p ≠ 0) :
    4 - 1 / wallY1 S T d p = 4 * (d + p) / (d + p - wallQ S T p) := by
  unfold wallY1
  have : wallQ S T p - (d + p) ≠ 0 := by
    intro h; apply hqd; linarith
  field_simp
  ring

/-- `δ_0² / B_0 = d (q + d) / 4` and `δ_1² / B_1 = (d+p)(d + p - q)/4`. -/
theorem wall_term0 (d q : ℝ) (hd : d ≠ 0) (hqd : q + d ≠ 0) :
    d ^ 2 / (4 * d / (q + d)) = d * (q + d) / 4 := by
  field_simp

theorem wall_term1 (d p q : ℝ) (hd : d + p ≠ 0) (hqd : d + p - q ≠ 0) :
    (d + p) ^ 2 / (4 * (d + p) / (d + p - q)) = (d + p) * (d + p - q) / 4 := by
  field_simp

/-- (5.12) from (8.6c) at `w_0 = -ST/2`: `h² = B_2 (2 + ST/2 - δ_0²/B_0 - δ_1²/B_1)`
with the simplified terms above. -/
theorem wallH2_from_rank (S T d p : ℝ) (hS : S ≠ 0) :
    2 * (S + T) / S *
      (2 + S * T / 2 - d * (wallQ S T p + d) / 4 - (d + p) * (d + p - wallQ S T p) / 4) =
      wallH2 S T d p := by
  unfold wallH2 wallQ
  field_simp
  ring

/-- The positive numerator `N_o` of (5.14). -/
def wallN (S T d p : ℝ) : ℝ :=
  4 * S * (2 * S * (S ^ 2 - 4) + d * (S * (2 * S - T) - 4) + 2 * S * d ^ 2 + d ^ 3) +
    4 * S * p * (4 * S ^ 2 + S * T + 4 * S * d + 2 * d ^ 2 - 4) +
    p ^ 2 * (12 * S ^ 2 + 4 * S * T + (7 * S + T) * d) + p ^ 3 * (3 * S + T)

/-- (5.13)–(5.14): the half-angle excess at the larger endpoint of the wider
tied pair, with the other tied half-difference `d` and `h² = wallH2`. -/
theorem halfExcess_wall (S T d p : ℝ) (hS : S ≠ 0) (hA : 2 * S + (d + p) ≠ 0)
    (hB : S + T + (d + p) ≠ 0) :
    halfExcess S T (d + p) d (wallH2 S T d p) =
      (d + p) * (S - T) * wallN S T d p / (4 * S ^ 2 * (2 * S + (d + p)) ^ 2 * (S + T + (d + p)) ^ 2) := by
  unfold halfExcess wallH2 wallN
  field_simp
  ring

/-- Every term of `N_o` is positive for `S > T > 2`, `d ≥ 0`, `p > 0`. -/
theorem wallN_pos {S T d p : ℝ} (hT : 2 < T) (hST : T < S) (hd : 0 ≤ d) (hp : 0 < p) :
    0 < wallN S T d p := by
  unfold wallN
  have hS : 0 < S := by linarith
  have h1 : 0 < S ^ 2 - 4 := by nlinarith
  have h2 : 0 < S * (2 * S - T) - 4 := by nlinarith
  have t1 : 0 < 4 * S * (2 * S * (S ^ 2 - 4) + d * (S * (2 * S - T) - 4) + 2 * S * d ^ 2 + d ^ 3) := by
    have : 0 < 2 * S * (S ^ 2 - 4) := by positivity
    have : 0 ≤ d * (S * (2 * S - T) - 4) := mul_nonneg hd h2.le
    have : 0 ≤ 2 * S * d ^ 2 := by positivity
    have : 0 ≤ d ^ 3 := pow_nonneg hd 3
    have : 0 < 2 * S * (S ^ 2 - 4) + d * (S * (2 * S - T) - 4) + 2 * S * d ^ 2 + d ^ 3 := by linarith
    positivity
  have t2 : 0 < 4 * S * p * (4 * S ^ 2 + S * T + 4 * S * d + 2 * d ^ 2 - 4) := by
    have : 0 < 4 * S ^ 2 + S * T + 4 * S * d + 2 * d ^ 2 - 4 := by nlinarith
    positivity
  have t3 : 0 < p ^ 2 * (12 * S ^ 2 + 4 * S * T + (7 * S + T) * d) := by
    have : 0 < 12 * S ^ 2 + 4 * S * T + (7 * S + T) * d := by
      have : 0 ≤ (7 * S + T) * d := mul_nonneg (by linarith) hd
      nlinarith
    positivity
  have t4 : 0 < p ^ 3 * (3 * S + T) := by positivity
  linarith

/-! ## The collision derivative (6.5a) -/

/-- `J` of (6.5): the derivative of the quartic at the top wall of a
unique-top equal-endpoint collision, divided by `2 σ_2`.  With `s_2 = 2a`
and `δ_2 = 0`, `F(w) = R_2(w) · G(w)` and `F'(w_2) = 4 G(w_2)`; we record
`G(w_2)` directly. -/
def collisionG (s0 s1 a d0 d1 : ℝ) : ℝ :=
  d0 ^ 2 * L0 s0 s1 (2 * a) (wWall2 s0 s1 (2 * a)) * R1 s0 s1 (2 * a) (wWall2 s0 s1 (2 * a)) +
  d1 ^ 2 * L1 s0 s1 (2 * a) (wWall2 s0 s1 (2 * a)) * R0 s0 s1 (2 * a) (wWall2 s0 s1 (2 * a)) +
  2 * (wWall2 s0 s1 (2 * a) - 2) * R0 s0 s1 (2 * a) (wWall2 s0 s1 (2 * a)) *
    R1 s0 s1 (2 * a) (wWall2 s0 s1 (2 * a))

/-- With `δ_2 = 0`, the quartic factors through `R_2` and the cofactor at
`w_2` is `collisionG`. -/
theorem quartic_collision_factor (s0 s1 a d0 d1 w : ℝ) :
    quartic s0 s1 (2 * a) d0 d1 0 w =
      R2 s0 s1 (2 * a) w *
        (d0 ^ 2 * L0 s0 s1 (2 * a) w * R1 s0 s1 (2 * a) w +
         d1 ^ 2 * L1 s0 s1 (2 * a) w * R0 s0 s1 (2 * a) w +
         2 * (w - 2) * R0 s0 s1 (2 * a) w * R1 s0 s1 (2 * a) w) := by
  unfold quartic; ring

/-- (6.5a): since `R_2' = 4`, `F'(w_2) = 4 G(w_2) = 2 σ_2 J` with `J = 2 G(w_2)/σ_2`, and
`J / (A² B²) = -1 + α² + β² + 2z` with `A = 2a + s_0`, `B = 2a + s_1`, `α = δ_0/A`,
`β = δ_1/B`, `z = 4(a²-1)/(AB)`. -/
theorem collisionJ_identity (s0 s1 a d0 d1 : ℝ) (hA : 2 * a + s0 ≠ 0) (hB : 2 * a + s1 ≠ 0)
    (h0 : 2 * a - s0 ≠ 0) (h1 : 2 * a - s1 ≠ 0) :
    2 * collisionG s0 s1 a d0 d1 / sigma2 s0 s1 (2 * a) / ((2 * a + s0) ^ 2 * (2 * a + s1) ^ 2) =
      -1 + (d0 / (2 * a + s0)) ^ 2 + (d1 / (2 * a + s1)) ^ 2 +
        2 * (4 * (a ^ 2 - 1) / ((2 * a + s0) * (2 * a + s1))) := by
  unfold collisionG L0 L1 R0 R1 wWall0 wWall1 wWall2 sigma2 eTwo
  field_simp
  ring

end

end Packing.Octahedron
