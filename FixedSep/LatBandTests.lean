import FixedSep.LatBand
import FixedSep.LatDevTests
/-!
# The lattice chart of a flat cylinder (C4c, part 2b): controls

Every vertex of the seven-vertex torus has degree six, so the cone-free hypothesis holds for every
radius. For the lattice vector `c = (1, 2)`, of length `√7`, the development about the vertex `0`
closes up (`hclose`), and the band labelling is a periodic lattice chart of the band of every
half-height, with the hop (positive control). The lattice vector `(-3, 1)` also closes up and is no
multiple of `c`, so without the embedded-mod-`c` hypothesis the band labelling identifies vertices of
the band that do not differ by a multiple of `c` (negative control). For `c = (2, 1)`, of the same
length, the development does not close up, and the band labelling is not a lattice chart (negative
control).
-/

set_option autoImplicit false

namespace FixedSep.LatBandTests

noncomputable section

open FixedSep Net FixedSep.LatChart FixedSep.LatDev FixedSep.LatBand FixedSep.Seam FixedSep.Tests
  FixedSep.FlatTests FixedSep.ChartTests FixedSep.LatDevTests Complex
open scoped Real

theorem mem_bandFaces_ten {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖) {F : LatFace} (hF : IsLatFace F)
    (h : ∀ i, latQ (corner F i) < 100) : F ∈ bandFaces c 10 := by
  refine ⟨hF, fun i => ?_⟩
  have h1 := latQ_cast (corner F i)
  have h2 : ((latQ (corner F i) : ℕ) : ℝ) < 100 := by exact_mod_cast h i
  have h3 := abs_bandY_le hc (latZ (corner F i))
  have h4 : ‖latZ (corner F i)‖ < 10 := by nlinarith [norm_nonneg (latZ (corner F i))]
  linarith

theorem sq_norm_latZ_seven {c : ℤ × ℤ} (h : latQ c = 7) : ‖latZ c‖ ^ 2 = 7 := by
  rw [← latQ_cast, h]
  norm_num

theorem torus7_close : devLabel torus7 0 0 ((1 : ℤ), (2 : ℤ)) = 0 ∧
    devLabel torus7 0 0 (((1 : ℤ), (2 : ℤ)) + ustep 0) = torus7.lv 0 0 := by
  simp [devLabel, devQuad, devRay, ustep]; decide

/-- **The band chart of the torus** (positive control): for `c = (1, 2)` the band labelling is a
lattice chart of the band of every half-height, with the hop, and periodic. -/
theorem torus7_band {Y : ℝ} (hY : 0 ≤ Y) :
    IsLatChart torus7 (bandLabel torus7 0 0 ((1 : ℤ), (2 : ℤ))) (bandFaces ((1 : ℤ), (2 : ℤ)) Y) ∧
      (∀ v ∈ latInt (bandFaces ((1 : ℤ), (2 : ℤ)) Y),
        bandLabel torus7 0 0 ((1 : ℤ), (2 : ℤ)) (v + ustep 3) ≠
          bandLabel torus7 0 0 ((1 : ℤ), (2 : ℤ)) (v + ustep 0)) ∧
      ∀ a, bandLabel torus7 0 0 ((1 : ℤ), (2 : ℤ)) (a + ((1 : ℤ), (2 : ℤ))) =
        bandLabel torus7 0 0 ((1 : ℤ), (2 : ℤ)) a := by
  have hsq := sq_norm_latZ_seven (c := ((1 : ℤ), (2 : ℤ))) (by decide)
  have hn := norm_nonneg (latZ ((1 : ℤ), (2 : ℤ)))
  have hc : 0 < ‖latZ ((1 : ℤ), (2 : ℤ))‖ := by nlinarith
  have hc3 : ‖latZ ((1 : ℤ), (2 : ℤ))‖ < 3 := by nlinarith
  have hcR : ‖latZ ((1 : ℤ), (2 : ℤ))‖ + 1 ≤ Y + 4 := by linarith
  have hband : (‖latZ ((1 : ℤ), (2 : ℤ))‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (Y + 4 - 1) ^ 2 := by nlinarith
  exact ⟨isLatChart_band torus7_isTriSurface (torus7_deg 0) (fun v _ => torus7_deg v) hc hcR
      torus7_close hband,
    hop_band torus7_isTriSurface (torus7_deg 0) (fun v _ => torus7_deg v) hc hcR torus7_close hband,
    bandLabel_add hc⟩

/-- **Injectivity modulo `c` needs the embedded-mod-`c` hypothesis** (negative control): on the
torus, for `c = (1, 2)`, every other hypothesis of `hmod_band` holds, but the band labelling
identifies the vertices `(-3, 1)` and `0` of the band of half-height 10, which differ by no multiple
of `c`. -/
theorem hmod_band_needs_hembc : ¬ ∀ (N : Net) (h : N.IsTriSurface) (x₀ : Fin N.V) (k₀ : ℕ) (R : ℝ)
    (c : ℤ × ℤ) (Y : ℝ), N.deg x₀ = 6 →
    (∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R → N.deg v = 6) →
    2 < ‖latZ c‖ → ‖latZ c‖ + 1 ≤ R →
    (devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) →
    (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2 →
    ∀ a ∈ latVerts (bandFaces c Y), ∀ b ∈ latVerts (bandFaces c Y),
      bandLabel N x₀ k₀ c a = bandLabel N x₀ k₀ c b → ∃ n : ℤ, a - b = n • c := fun H => by
  have hsq := sq_norm_latZ_seven (c := ((1 : ℤ), (2 : ℤ))) (by decide)
  have hn := norm_nonneg (latZ ((1 : ℤ), (2 : ℤ)))
  have hc : 0 < ‖latZ ((1 : ℤ), (2 : ℤ))‖ := by nlinarith
  have hc2 : 2 < ‖latZ ((1 : ℤ), (2 : ℤ))‖ := by nlinarith
  have hc3 : ‖latZ ((1 : ℤ), (2 : ℤ))‖ < 3 := by nlinarith
  have ha : ((-3 : ℤ), (1 : ℤ)) ∈ latVerts (bandFaces ((1 : ℤ), (2 : ℤ)) 10) :=
    ⟨_, mem_bandFaces_ten hc ⟨-3, 1, Or.inl rfl⟩ (by decide), 0, by decide⟩
  have hb : ((0 : ℤ), (0 : ℤ)) ∈ latVerts (bandFaces ((1 : ℤ), (2 : ℤ)) 10) :=
    ⟨_, mem_bandFaces_ten hc ⟨0, 0, Or.inl rfl⟩ (by decide), 0, by decide⟩
  obtain ⟨n, hn⟩ := H torus7 torus7_isTriSurface 0 0 14 ((1 : ℤ), (2 : ℤ)) 10 (torus7_deg 0)
    (fun v _ => torus7_deg v) hc2 (by linarith) torus7_close (by nlinarith) _ ha _ hb
    (by simp [bandLabel, bandShift, cX, devLabel, devQuad, devRay]; decide)
  simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    at hn
  omega

/-- **The band chart needs the closing hypothesis** (negative control): on the torus, for
`c = (2, 1)`, every other hypothesis of `isLatChart_band` holds, but the band labelling sends the
face `upFace 1 0` of the band of half-height 10, which meets the seam, to no face of the torus. -/
theorem isLatChart_band_needs_hclose : ¬ ∀ (N : Net) (h : N.IsTriSurface) (x₀ : Fin N.V) (k₀ : ℕ)
    (R : ℝ) (c : ℤ × ℤ) (Y : ℝ), N.deg x₀ = 6 →
    (∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R → N.deg v = 6) →
    0 < ‖latZ c‖ → ‖latZ c‖ + 1 ≤ R →
    (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2 →
    IsLatChart N (bandLabel N x₀ k₀ c) (bandFaces c Y) := fun H => by
  have hsq := sq_norm_latZ_seven (c := ((2 : ℤ), (1 : ℤ))) (by decide)
  have hn := norm_nonneg (latZ ((2 : ℤ), (1 : ℤ)))
  have hc : 0 < ‖latZ ((2 : ℤ), (1 : ℤ))‖ := by nlinarith
  have hc3 : ‖latZ ((2 : ℤ), (1 : ℤ))‖ < 3 := by nlinarith
  have hF := H torus7 torus7_isTriSurface 0 0 14 ((2 : ℤ), (1 : ℤ)) 10 (torus7_deg 0)
    (fun v _ => torus7_deg v) hc (by linarith) (by nlinarith) (upFace 1 0)
    (mem_bandFaces_ten hc ⟨1, 0, Or.inl rfl⟩ (by decide))
  have e0 : bandLabel torus7 0 0 ((2 : ℤ), (1 : ℤ)) ((1 : ℤ), (0 : ℤ)) = 1 := by
    simp [bandLabel, bandShift, cX, devLabel, devQuad, devRay]; decide
  have e1 : bandLabel torus7 0 0 ((2 : ℤ), (1 : ℤ)) ((2 : ℤ), (0 : ℤ)) = 4 := by
    simp [bandLabel, bandShift, cX, devLabel, devQuad, devRay]; decide
  have e2 : bandLabel torus7 0 0 ((2 : ℤ), (1 : ℤ)) ((1 : ℤ), (1 : ℤ)) = 6 := by
    simp [bandLabel, bandShift, cX, devLabel, devQuad, devRay]; decide
  have h2 : (bandLabel torus7 0 0 ((2 : ℤ), (1 : ℤ)) ((2 : ℤ), (0 : ℤ)),
      bandLabel torus7 0 0 ((2 : ℤ), (1 : ℤ)) ((1 : ℤ), (1 : ℤ))) ∈
      torus7.linkArcs (bandLabel torus7 0 0 ((2 : ℤ), (1 : ℤ)) ((1 : ℤ), (0 : ℤ))) := hF.2
  rw [e0, e1, e2] at h2
  exact absurd h2 (by decide)

end

end FixedSep.LatBandTests
