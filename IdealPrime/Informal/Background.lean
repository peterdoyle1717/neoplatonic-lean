import IdealPrime.Faces
import IdealPrime.Cusp

/-!
# §1. Background: the surface and its integers

The informal proof, `neoconvex/top-level/ideal-prime-informal-proof-2026-11-05/review/corrected.md`, followed section by
section in `IdealPrime/Informal/`; `CONCORDANCE.md` there lists each label with its theorem.

**Dictionary** (the text's objects in the encoding of `IdealPrime/Rivin.lean`; no new definitions). The horoball at a
vertex `v` is the future null vector `R.vec v`, and `L(a,b)² = −mink (vec a) (vec b)`; so `q = min_{a≠b} L²` and
`μ = √q`. The chart at `x` is a `CuspFrame (vec x) m e₁ e₂`; the foot of `a` is `z_a = chart (vec x) e₁ e₂ (vec a)`,
and its diameter is `h_a = 1/ht (vec x) (vec a)`, where `ht x a = −mink a x = L(x,a)²`. (1.1) is
`CuspFrame.neg_mink_chart`: `−⟨a,b⟩ = ht a · ht b · ‖z_a − z_b‖²`. The Farey line is made of `Z2` points with
`λ(X,Y) = |det2 X Y|`. In the fan at `x` with base `X = F₀.pts.1` and `det2 X Y₀ = 1`, a Farey point `Z` has position
`p(Z) = −fanCoord X Y₀ Z = −det2 Y₀ Z / det2 X Z` and denominator `det2 X Z`; the marks are the integer positions
(sample index `ρ j`). `Q_x` is the sample polygon of `cusp_any_data`: translated by an interior point, or, at a closest
pair, taken in the frame whose second null vector is `q⁻¹ vec y`, so that `z = chart y = 0`. The surface's arcs are not
objects of the encoding: an arc is a pair of Farey points with `λ = |det2|`, and the edges of `T` carry
`−⟨a,b⟩ = det2²` (`R.lambda`).
-/

namespace IdealPrime.Informal

open FixedSep FixedSep.Nondeg FixedSep.Tests

variable {N : Net}

/-- **§1, Nets.** A prime 6-net has all degrees between 3 and 6, and a vertex of degree 3 means the tetrahedron
(its link is a 3-cycle bounding no face otherwise). -/
theorem nets_deg (hPr : N.IsPrimeSixNet) :
    (∀ v, 3 ≤ N.deg v ∧ N.deg v ≤ 6) ∧ ∀ v, N.deg v = 3 → N.V = 4 := by
  obtain ⟨hN, hC, hL, -, hpr, hM⟩ := isPrimeSixNet_parts hPr
  exact ⟨fun v => ⟨three_le_deg hN hC hL v, (deg_le_maxDeg v).trans hM⟩,
    fun v h => V_eq_four_of_deg_eq_three hN hC hL hpr v h⟩

/-- **§1, Euler.** `∑ deg = 6V − 12`. -/
theorem euler_deg (hN : N.ClosedOriented) (hE : N.eulerB = true) : ∑ v, (N.deg v : ℤ) = 6 * N.V - 12 :=
  sum_deg_sphere hN hE

/-- **(1.1)** In a chart, `L(a,b)² = |z_a − z_b|² / (h_a h_b)`, with `h = 1/ht`. -/
theorem eq_1_1 {ℓ m e₁ e₂ : Fin 4 → ℝ} (hF : CuspFrame ℓ m e₁ e₂) {v w : Fin 4 → ℝ} (hv0 : mink v v = 0)
    (hw0 : mink w w = 0) (hv : ht ℓ v ≠ 0) (hw : ht ℓ w ≠ 0) :
    -mink v w = ht ℓ v * ht ℓ w * ‖chart ℓ e₁ e₂ v - chart ℓ e₁ e₂ w‖ ^ 2 :=
  hF.neg_mink_chart hv0 hw0 hv hw

/-- **(1.2)** The arc between Farey points `X, Y` has `λ = |det2 X Y|`: on each side of a triangle of `T`,
`L² = det2²`, a positive integer squared. -/
theorem eq_1_2 (R : RivinWitness N) {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) (i : ℕ) :
    -mink (R.vec (rot3^[i] t).1) (R.vec (rot3^[i] t).2.1) = ((tlam R t i : ℤ) : ℝ) ^ 2 ∧ 0 < tlam R t i :=
  ⟨neg_mink_tlam R ht i, tlam_pos R ht i⟩

/-- **Key idea 1.** Arcs have positive integer lambda lengths, and Farey neighbours (`λ = 1`) are net edges: the
triangle `A, B, −A−B` of the Farey tessellation is a face of the net. -/
theorem key_idea_1 (R : RivinWitness N) {A B : Z2} (h : det2 A B = 1) :
    IsFaceRot N (R.lab A) (R.lab B) (R.lab (-A - B)) :=
  R.farey.tri A B h

end IdealPrime.Informal
