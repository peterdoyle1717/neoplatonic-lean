import FixedSep.LatDev
import FixedSep.ChartTests
/-!
# Lattice development (C4c, part 2a): controls

Every vertex of the seven-vertex torus has degree six, so the cone-free hypothesis holds for every
radius: the chart about a vertex reaches every point of the flat ball of every radius (positive
control), but no labelling by seven vertices is injective on the corners of the faces in the disc of
radius 3, so injectivity needs the embedded hypothesis (negative control). In the prime 6-net `net14`
the degree-six vertex 1 has a neighbour of degree four, the label of a lattice point of norm 1 of the
development about it, so the degree bootstrap needs the cone-free hypothesis (negative control). On
the torus the straight ray from a vertex returns to it after seven steps, so without the embedded
hypothesis the chart does not preserve the distance between `0` and `7` (negative control).
-/

set_option autoImplicit false

namespace FixedSep.LatDevTests

noncomputable section

open FixedSep Net FixedSep.LatChart FixedSep.LatDev FixedSep.Seam FixedSep.Tests FixedSep.FlatTests
  FixedSep.ChartTests Complex
open scoped Real

theorem torus7_deg : ∀ v : Fin torus7.V, torus7.deg v = 6 := by decide

/-- **The chart reaches the whole flat ball** (positive control): on the torus every point within
flat distance `r` of the vertex `0` is the image of a point of the plane disc of radius `r`. -/
theorem torus7_exists_latChart_eq (k₀ : ℕ) (r : ℝ) (p : torus7.FlatPt)
    (hp : edist (torus7.vtxPt torus7_isTriSurface.1 0) p < ENNReal.ofReal r) :
    ∃ w : ℂ, ‖w‖ < r ∧ latChart torus7_isTriSurface.1 (devLabel torus7 0 k₀) w = p :=
  exists_latChart_eq_of_edist_lt torus7_isTriSurface (torus7_deg 0) (R := r + √3 / 3)
    (fun v _ => torus7_deg v) le_rfl hp

theorem mem_discFaces_three {F : LatFace} (hF : IsLatFace F) (h : ∀ i, latQ (corner F i) < 9) :
    F ∈ discFaces 3 := by
  refine ⟨hF, fun i => ?_⟩
  have h1 := latQ_cast (corner F i)
  have h2 : ((latQ (corner F i) : ℕ) : ℝ) < 9 := by exact_mod_cast h i
  nlinarith [norm_nonneg (latZ (corner F i))]

/-- Eight lattice points, corners of four faces in the disc of radius 3. -/
def eightPts : Finset (ℤ × ℤ) :=
  {(0, 0), (1, 0), (0, 1), (1, 1), (-1, 0), (-1, 1), (0, -1), (1, -1)}

theorem eightPts_subset : ∀ a ∈ eightPts, a ∈ latVerts (discFaces 3) := by
  have hu : upFace 0 0 ∈ discFaces 3 := mem_discFaces_three ⟨0, 0, Or.inl rfl⟩ (by decide)
  have hd : downFace 0 0 ∈ discFaces 3 := mem_discFaces_three ⟨0, 0, Or.inr rfl⟩ (by decide)
  have hl : upFace (-1) 0 ∈ discFaces 3 := mem_discFaces_three ⟨-1, 0, Or.inl rfl⟩ (by decide)
  have hb : upFace 0 (-1) ∈ discFaces 3 := mem_discFaces_three ⟨0, -1, Or.inl rfl⟩ (by decide)
  intro a ha
  simp only [eightPts, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hu, 0, by decide⟩
  · exact ⟨_, hu, 1, by decide⟩
  · exact ⟨_, hu, 2, by decide⟩
  · exact ⟨_, hd, 1, by decide⟩
  · exact ⟨_, hl, 0, by decide⟩
  · exact ⟨_, hl, 2, by decide⟩
  · exact ⟨_, hb, 0, by decide⟩
  · exact ⟨_, hb, 1, by decide⟩

theorem not_injOn_seven (φ : ℤ × ℤ → Fin 7) : ¬ Set.InjOn φ (latVerts (discFaces 3)) := by
  intro hinj
  have h := Finset.card_le_card_of_injOn φ (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (hinj.mono fun a ha => eightPts_subset a (Finset.mem_coe.1 ha))
  have e : eightPts.card = 8 := by decide
  rw [e, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- **Injectivity needs the embedded hypothesis** (negative control): the torus satisfies the
cone-free hypothesis for every radius, but the developed labelling is not injective on the corners of
the faces in the disc of radius 3. -/
theorem injOn_devLabel_needs_hemb : ¬ ∀ (N : Net) (h : N.IsTriSurface) (x₀ : Fin N.V) (k₀ : ℕ)
    (R : ℝ), N.deg x₀ = 6 →
    (∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R → N.deg v = 6) →
    Set.InjOn (devLabel N x₀ k₀) (latVerts (discFaces R)) := fun H =>
  not_injOn_seven _ (H torus7 torus7_isTriSurface 0 0 3 (torus7_deg 0) fun v _ => torus7_deg v)

/-- **The degree bootstrap needs the cone-free hypothesis** (negative control): the degree-six
vertex 1 of the prime 6-net `net14` has a neighbour of degree four, the label of a lattice point of
norm 1 of the development about it. -/
theorem net14_devLabel_cone : net14.deg 1 = 6 ∧
    ∃ u : ℤ × ℤ, ‖latZ u‖ = 1 ∧ net14.deg (devLabel net14 1 0 u) ≠ 6 := by
  have h6 : net14.deg 1 = 6 := by decide
  obtain ⟨j, hj⟩ : ∃ j : Fin 6, net14.deg (net14.lv 1 (j : ℕ)) ≠ 6 := by decide
  have e : secPt j 1 0 = ustep j := by simp [secPt]
  refine ⟨h6, secPt j 1 0, by rw [e, latZ_ustep, norm_ω_pow], ?_⟩
  rw [devLabel_secPt net14_isTriSurface h6 j 1 0, devQuad_zero_right]
  simpa [devRay] using hj

/-- **Distance preservation needs the embedded hypothesis** (negative control): on the torus the
straight ray from the vertex `0` returns to it after seven steps, so the chart sends `0` and `7` to
one point, though `‖0‖ + ‖0 - 7‖ + √3/3 < 8`. -/
theorem edist_latChart_eq_needs_hemb : ¬ ∀ (N : Net) (h : N.IsTriSurface) (x₀ : Fin N.V) (k₀ : ℕ)
    (R : ℝ), N.deg x₀ = 6 →
    (∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R → N.deg v = 6) →
    ∀ w₁ w₂ : ℂ, ‖w₁‖ + ‖w₁ - w₂‖ + √3 / 3 < R →
      edist (latChart h.1 (devLabel N x₀ k₀) w₁) (latChart h.1 (devLabel N x₀ k₀) w₂) =
        edist w₁ w₂ := fun H => by
  have hray : devRay torus7 0 0 7 = 0 := by decide
  have hlab : devLabel torus7 0 0 ((7 : ℤ), (0 : ℤ)) = 0 := by
    have e : devLabel torus7 0 0 ((7 : ℤ), (0 : ℤ)) = devQuad torus7 0 0 7 0 := by
      simp [devLabel]
    rw [e, devQuad_zero_right, hray]
  have hz : latZ ((7 : ℤ), (0 : ℤ)) = 7 := by simp [latZ, latPt]
  have h7 : latChart torus7_isTriSurface.1 (devLabel torus7 0 0) 7 =
      torus7.vtxPt torus7_isTriSurface.1 0 := by
    rw [← hz, latChart_latZ_vtxPt, hlab]
  have hs : √3 < 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hn : ‖(0 : ℂ)‖ + ‖(0 : ℂ) - 7‖ + √3 / 3 < 8 := by
    rw [norm_zero, zero_sub, norm_neg]
    norm_num
    linarith
  have e := H torus7 torus7_isTriSurface 0 0 8 (torus7_deg 0) (fun v _ => torus7_deg v) 0 7 hn
  rw [latChart_devLabel_zero, h7, edist_self, edist_dist, dist_eq_norm, zero_sub, norm_neg] at e
  norm_num at e

end

end FixedSep.LatDevTests
