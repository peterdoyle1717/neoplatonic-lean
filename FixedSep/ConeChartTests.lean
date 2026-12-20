import FixedSep.ConeChart
import FixedSep.ChartTests
import FixedSep.DiscBound

/-!
# The cone charts (C4d, part 1): controls

At the octahedron's vertex `0`, of degree 4, the face of planar sector 5 at the origin of the developed
labelling is not a face of the net, though no quadrant label has norm `< 1`: the upper region is needed in
`devLabel_arc_up` (negative control). The quadrant labels of norm `< 3/2` there are the neighbours of `0`, none of
them `0` and all of degree 4, so the bootstrap needs the cone hypothesis (negative control). On the seven-vertex
torus, all of degree 6, the cone hypothesis holds at every radius, but the straight ray from the vertex `0` returns
to it after seven steps, so the cone chart at `0` is not injective on `ball 0 8` (negative control: the embedded
hypothesis is not implied by the cone hypothesis). At the octahedron's vertex `0` the cone chart reaches the
neighbour `1` at a point of norm 1 (positive control). In the coordinate `u₀`, the conclusions of
`cone_disc_of_disc` are the hypotheses of `DiscBound.mobius_matching` at `x = 0` (positive control).
-/

set_option autoImplicit false

namespace FixedSep.ConeChartTests

noncomputable section

open FixedSep Net FixedSep.LatChart FixedSep.LatDev FixedSep.Seam FixedSep.Tests FixedSep.FlatTests
  FixedSep.ChartTests FixedSep.ConeChart Complex
open scoped Real

/-- **The upper region is needed** (negative control): at the octahedron's vertex `0`, of degree 4, the face
of planar sector 5 at the origin carries no link arc, though no quadrant label has norm `< 1`. -/
theorem devLabel_arc_up_needs_hup : ¬ ∀ (N : Net) (_ : N.IsTriSurface) (x₀ : Fin N.V) (k₀ : ℕ) (M : ℝ),
    (∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → N.deg (devQuad N x₀ k a b) = 6) →
    ∀ F : LatFace, IsLatFace F → ∀ z : ℂ, InLatFace F z → ‖z‖ < M →
      (devLabel N x₀ k₀ F.2.1, devLabel N x₀ k₀ F.2.2) ∈ N.linkArcs (devLabel N x₀ k₀ F.1) := fun H => by
  have hdeg : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < 1 → octa.deg (devQuad octa 0 k a b) = 6 := by
    intro k a b ha hn
    exfalso
    have h1 := norm_latPt_sq a b
    push_cast at h1
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have h2 : ‖latPt a b‖ ^ 2 < 1 := by
      have := norm_nonneg (latPt a b)
      nlinarith
    nlinarith
  have h := H octa octa_isTriSurface 0 0 1 hdeg (downFace 0 (-1)) ⟨0, -1, Or.inr rfl⟩
    (latZ (corner (downFace 0 (-1)) 2)) (inLatFace_corner _ 2) (by simp [corner, downFace, latZ, latPt])
  have e1 : devLabel octa 0 0 (downFace 0 (-1)).1 = octa.lv 0 5 := by
    rw [show (downFace 0 (-1)).1 = secPt 5 1 0 by simp [downFace, secPt, ustep],
      devLabel_secPt_pos 5 le_rfl 0, devQuad_zero_right]
    rfl
  have e2 : devLabel octa 0 0 (downFace 0 (-1)).2.1 = octa.lv 0 0 := by
    rw [show (downFace 0 (-1)).2.1 = secPt 0 1 0 by simp [downFace, secPt, ustep],
      devLabel_secPt_pos 0 le_rfl 0, devQuad_zero_right]
    rfl
  have e3 : devLabel octa 0 0 (downFace 0 (-1)).2.2 = 0 := by
    rw [show (downFace 0 (-1)).2.2 = 0 by simp [downFace]]
    exact devLabel_zero
  rw [e1, e2, e3] at h
  revert h
  decide

/-- **The bootstrap needs the cone hypothesis** (negative control): at the octahedron's vertex `0` the
quadrant labels of norm `< 3/2` are its neighbours, none of them `0`, all of degree 4. -/
theorem deg_devQuad_needs_hcone : ¬ ∀ (N : Net) (_ : N.IsTriSurface) (o : Fin N.V) (R : ℝ),
    (∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < R → devQuad N o k a b ≠ o) →
    ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < R → N.deg (devQuad N o k a b) = 6 := fun H => by
  have hab : ∀ a b : ℕ, 1 ≤ a → ‖latPt a b‖ < 3 / 2 → a = 1 ∧ b = 0 := by
    intro a b ha hn
    have h1 := norm_latPt_sq a b
    push_cast at h1
    have h2 : ‖latPt a b‖ ^ 2 < 9 / 4 := by
      have := norm_nonneg (latPt a b)
      nlinarith
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have h3 : (a : ℝ) < 2 := by nlinarith
    have h4 : (b : ℝ) < 1 := by nlinarith
    have h5 : a < 2 := by exact_mod_cast h3
    have h6 : b < 1 := by exact_mod_cast h4
    omega
  have hlv : ∀ k : ℕ, octa.lv 0 k ≠ 0 := by
    intro k
    rw [lv_mod octa_isTriSurface.1 (octa_isTriSurface.2.1 0)]
    have hk : k % octa.deg 0 < 4 := by
      rw [(by decide : octa.deg 0 = 4)]
      exact Nat.mod_lt _ (by norm_num)
    generalize k % octa.deg 0 = j at hk ⊢
    interval_cases j <;> decide
  have hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < 3 / 2 → devQuad octa 0 k a b ≠ 0 := by
    intro k a b ha hn
    obtain ⟨rfl, rfl⟩ := hab a b ha hn
    rw [devQuad_zero_right]
    simpa [devRay] using hlv k
  have h := H octa octa_isTriSurface 0 (3 / 2) hret 0 1 0 le_rfl (by norm_num [latPt])
  rw [devQuad_zero_right] at h
  revert h
  decide

/-- **The embedded hypothesis is not implied by the cone hypothesis** (negative control): every vertex of the
seven-vertex torus has degree 6, so the cone hypothesis holds at every radius, but the straight ray from the
vertex `0` returns to it after seven steps, so no-return fails at radius 8 and the cone chart at `0` is not
injective on `ball 0 8`. -/
theorem hemb_not_of_hcone : ¬ ∀ (N : Net) (h : N.IsTriSurface) (o : Fin N.V) (R : ℝ),
    (∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal R → N.deg v = 6) →
    Set.InjOn (coneChart N h.1 o) (Metric.ball 0 (R ^ N.coneExp o)) := fun H => by
  have hinj := H torus7 torus7_isTriSurface 0 8
    (fun v _ _ => (by decide : ∀ v : Fin torus7.V, torus7.deg v = 6) v)
  exact devQuad_ne_of_injOn torus7_isTriSurface hinj 0 7 0 (by norm_num) (by norm_num [latPt])
    (by rw [devQuad_zero_right]; decide)

/-- **The cone chart reaches the neighbours** (positive control): at the octahedron's vertex `0`, of degree 4,
the cone chart sends a point of norm 1 to the neighbour `1`. -/
theorem octa_coneChart_one : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
    coneChart octa octa_isTriSurface.1 0 ζ = octa.vtxPt octa_isTriSurface.1 1 := by
  obtain ⟨ζ, hn, he⟩ := coneChart_vtx (o := 0) octa_isTriSurface 0 1 0 le_rfl
  refine ⟨ζ, by rw [hn]; norm_num [latPt], ?_⟩
  rw [he, devQuad_zero_right]
  congr 1

/-- The cone chart through the uniformizer, in the coordinate `u₀ = ζ / p`. -/
def coneZ (N : Net) (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (o : Fin N.V) (u₀ : ℂ) : ℂ :=
  f (coneChart N hN o (N.coneExp o * u₀))

/-- **The interface with the disc bound** (positive control): at `x = 0` the conclusions of
`cone_disc_of_disc` are the hypotheses of `DiscBound.mobius_matching` with `p = N.coneExp o`; here its
second-order expansion of the cone chart in `u₀`. -/
theorem cone_mobius {N : Net} {hP : N.IsPrimeSixNet} {h₀ : Fin N.V} {Φ : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} {o : Fin N.V} {R ρ r s : ℝ} {u : ℂ} (hU : IsUniformizer hP h₀ Φ f)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : Set.InjOn (coneChart N hP.1 o) (Metric.ball 0 (R ^ N.coneExp o)))
    (hR : ENNReal.ofReal R ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 h₀)) (hρ0 : 0 < ρ)
    (hρ : ρ + 1 + √3 / 3 ≤ R) (hs : 328050 ≤ s) (hρs : 2 * (s / 50) - 162 ≤ ρ) (hr : 0 ≤ r)
    (hr4 : r ≤ 4 * √(s / 50)) (hu : ‖u‖ ≤ r ^ N.coneExp o / N.coneExp o) :
    ‖coneZ N hP.1 f o u - coneZ N hP.1 f o 0 -
        deriv (coneZ N hP.1 f o) 0 * u * (1 + Germ.germCoeff (coneZ N hP.1 f o) 0 * u)‖ ≤
      227 * ‖deriv (coneZ N hP.1 f o) 0‖ * ‖u‖ * ((r / ρ) ^ N.coneExp o) ^ 2 := by
  obtain ⟨hp, hZ, hinj⟩ := cone_disc_of_disc hU hcone hemb hR hρ0 hρ
  have h := (DiscBound.mobius_matching (Z := coneZ N hP.1 f o) (x := 0) hp hs hρs hZ hinj hr hr4
    hu).2.2.2.1
  rwa [zero_add] at h

end

end FixedSep.ConeChartTests
