import FixedSep.LatChart
import FixedSep.ChartTests
/-!
# Lattice charts (C4c, part 1): controls

The seven-vertex torus labels the whole lattice by `(m, n) ↦ m + 3n` modulo 7, a lattice chart with
every hypothesis of `latChart_near` (positive control); the same labelling after the reflection
`(m, n) ↦ (n, m)` is not a lattice chart (orientation); around a vertex of the tetrahedron the six
sectors of a lattice vertex wrap a link of length 3 twice, so `deg_eq_six` needs its hop hypothesis;
and periodicity under `c` does not give injectivity modulo `c` on the whole lattice.
-/

set_option autoImplicit false

namespace FixedSep.LatChartTests

noncomputable section

open FixedSep Net FixedSep.LatChart FixedSep.Seam FixedSep.Tests FixedSep.LinkTests
  FixedSep.ChartTests Complex Fin.CommRing
open scoped Real

/-- The labelling of the lattice by the seven-vertex torus: `(m, n) ↦ m + 3n` modulo 7. -/
def φ7 (a : ℤ × ℤ) : Fin 7 := ((a.1 + 3 * a.2 : ℤ) : Fin 7)

theorem φ7_add (a b : ℤ × ℤ) : φ7 (a + b) = φ7 a + φ7 b := by
  simp only [φ7, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem torus7_arcs : ∀ x : Fin 7, (x + 1, x + 3) ∈ torus7.linkArcs x ∧
    (x + 3, x + 2) ∈ torus7.linkArcs x := by decide

/-- **A lattice chart of the whole lattice** (positive control). -/
theorem torus7_isLatChart : IsLatChart torus7 φ7 {F | IsLatFace F} := by
  intro F hF
  refine ⟨hF, ?_⟩
  obtain ⟨p, r, rfl | rfl⟩ := hF
  · have h1 : φ7 (p + 1, r) = φ7 (p, r) + 1 := by
      simp only [φ7]
      push_cast
      ring
    have h2 : φ7 (p, r + 1) = φ7 (p, r) + 3 := by
      simp only [φ7]
      push_cast
      ring
    simp only [upFace]
    rw [h1, h2]
    exact (torus7_arcs _).1
  · have h1 : φ7 (p + 1, r + 1) = φ7 (p + 1, r) + 3 := by
      simp only [φ7]
      push_cast
      ring
    have h2 : φ7 (p, r + 1) = φ7 (p + 1, r) + 2 := by
      simp only [φ7]
      push_cast
      ring
    simp only [downFace]
    rw [h1, h2]
    exact (torus7_arcs _).2

theorem latInt_univ : latInt {F | IsLatFace F} = Set.univ :=
  Set.eq_univ_of_forall fun v k => isLatFace_sector v k

theorem φ7_hop (v : ℤ × ℤ) : φ7 (v + ustep 3) ≠ φ7 (v + ustep 0) := by
  rw [φ7_add, φ7_add]
  intro h
  have h' := add_left_cancel h
  revert h'
  decide

/-- **Positive control**: on the torus every lattice vertex is interior, goes to a vertex of degree
6, and near it the lattice chart is the vertex chart after a rotation. -/
theorem torus7_latChart_near (v : ℤ × ℤ) :
    torus7.deg (φ7 v) = 6 ∧ ∃ k₀ : ℕ, ∀ w : ℂ, ‖w - latZ v‖ < √3 / 2 →
      latChart torus7_isTriSurface.1 φ7 w =
        torus7.chartInv torus7_isTriSurface.1 (φ7 v) (ω ^ k₀ * (w - latZ v)) := by
  obtain ⟨h6, k₀, hk⟩ := latChart_near torus7_isTriSurface torus7_isLatChart
    (by rw [latInt_univ]; trivial) (φ7_hop v)
  exact ⟨h6, k₀, fun w hw => (hk w hw).2.2⟩

/-- **Orientation is part of a lattice chart** (negative control): after the reflection
`(m, n) ↦ (n, m)` the up face at the origin goes to a negatively oriented face of the torus. -/
theorem torus7_swap_not_isLatChart : ¬ IsLatChart torus7 (φ7 ∘ Prod.swap) {F | IsLatFace F} := by
  intro h
  have h0 := (h (upFace 0 0) ⟨0, 0, Or.inl rfl⟩).2
  revert h0
  decide

/-- A labelling of the star of the origin by the tetrahedron, whose vertices have degree 3. -/
def φT (a : ℤ × ℤ) : Fin 4 :=
  if a = (0, 0) then 0 else if a = (1, 0) ∨ a = (-1, 0) then 1
  else if a = (0, 1) ∨ a = (0, -1) then 2 else 3

/-- The six sectors of the origin. -/
def secT : Set LatFace := Set.range fun k : Fin 6 => (sector (0, 0) k).1

theorem tetra_isLatChart : IsLatChart tetra φT secT := by
  rintro F ⟨k, rfl⟩
  exact ⟨isLatFace_sector _ k, by fin_cases k <;> decide⟩

theorem tetra_hop_fails : φT ((0, 0) + ustep 3) = φT ((0, 0) + ustep 0) := by decide

/-- **The hop hypothesis is needed** (negative control): the six sectors of the origin label the
star of a vertex of degree 3, wrapping its link twice. -/
theorem deg_eq_six_needs_hop : ¬ ∀ (N : Net), N.IsTriSurface → ∀ (φ : ℤ × ℤ → Fin N.V)
    (𝓡 : Set LatFace), IsLatChart N φ 𝓡 → ∀ v ∈ latInt 𝓡, N.deg (φ v) = 6 := by
  intro H
  have h6 := H tetra tetra_isTriSurface φT secT tetra_isLatChart (0, 0) fun k => ⟨k, rfl⟩
  revert h6
  decide

theorem φ7_periodic (a : ℤ × ℤ) : φ7 (a + (-3, 1)) = φ7 a := by
  rw [φ7_add, show φ7 (-3, 1) = 0 by decide, add_zero]

/-- **Injectivity modulo `c` is a hypothesis on the region** (negative control): `φ7` is periodic
under `c = (-3, 1)`, of length `√7 > 2`, but identifies lattice points that differ by no multiple
of `c`. -/
theorem φ7_not_mod : ¬ ∀ a b : ℤ × ℤ, φ7 a = φ7 b → ∃ n : ℤ, a - b = n • ((-3, 1) : ℤ × ℤ) := by
  intro H
  obtain ⟨n, hn⟩ := H (7, 0) (0, 0) (by decide)
  have h1 := congrArg Prod.fst hn
  have h2 := congrArg Prod.snd hn
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  omega

end

end FixedSep.LatChartTests
