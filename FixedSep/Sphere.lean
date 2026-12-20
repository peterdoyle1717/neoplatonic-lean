import FixedSep.ChartMetric
import FixedSep.FlatPath

/-!
# The flat surface is a sphere, through the uniformizer (blueprint node B1d, reduced to C0)

G1 spec `notes/g1-specs/2026-10-18-fixedsep-sphere.md` (APPROVE WITH FIXES; the fixes in its §7). The statement of
the uniformizer, blueprint node C0, and the reduction of B1d to it: `FlatSphereTarget` follows from
`UniformizerTarget`, which C0.6 proves; B1d is reduced to C0 here, not proved.

* `IsUniformizer hP v Z f`: the homeomorphism `Z : FlatPt ≃ₜ OnePoint ℂ` sends the vertex `v` to `∞` and every other
  point `p` to `f p`; `f` is holomorphic in every vertex chart away from `v`, and `ζ f → 1` at `0` in the chart at `v`
  (a simple pole of residue one). `UniformizerTarget`: one exists at every vertex of every prime 6-net.
* `flatSphere_of_uniformizer`: `UniformizerTarget → FlatSphereTarget`, by `onePointEquivSphereOfFinrankEq`.
* `uniformizer_unique`: the finite parts of two uniformizers at `v` differ by a constant off `v` (their difference,
  completed at the pole, is holomorphic on the compact connected surface); `uniformizer_eq_map_add`: the
  homeomorphisms differ by a translation of `ℂ`, extended by `∞ ↦ ∞` (§7, fix 1; it uses all four clauses).
* `chartInv_eq_vtxPt_iff`, `pathConnectedSpace_flatPt`, `mdifferentiableAt_of_chart`, and
  `IsUniformizer.mdifferentiableAt`: a uniformizer's finite part is holomorphic on the manifold off the pole (derived
  from the chart clause, not a further clause).
-/

set_option autoImplicit false

open scoped ENNReal Real Manifold ContDiff Topology OnePoint
open Complex Filter Set

namespace FixedSep

open Net

variable {N : Net}

/-- The clauses of a normalized uniformizer with its pole at the vertex `v`. -/
def IsUniformizer (hP : N.IsPrimeSixNet) (v : Fin N.V) (Z : N.FlatPt ≃ₜ OnePoint ℂ)
    (f : N.FlatPt → ℂ) : Prop :=
  Z (N.vtxPt hP.1 v) = OnePoint.infty ∧
  (∀ p, p ≠ N.vtxPt hP.1 v → Z p = (f p : OnePoint ℂ)) ∧
  (∀ w, DifferentiableOn ℂ (f ∘ N.chartInv hP.1 w)
    {ζ | ζ ∈ (N.vertexChart (isTriSurface_of_isPrimeSixNet hP) w).target ∧
      N.chartInv hP.1 w ζ ≠ N.vtxPt hP.1 v}) ∧
  Tendsto (fun ζ => ζ * f (N.chartInv hP.1 v ζ)) (𝓝[≠] 0) (𝓝 1)

/-- **The uniformizer** (target; blueprint node C0). -/
def UniformizerTarget : Prop :=
  ∀ (N : Net) (hP : N.IsPrimeSixNet) (v : Fin N.V),
    ∃ (Z : N.FlatPt ≃ₜ OnePoint ℂ) (f : N.FlatPt → ℂ), IsUniformizer hP v Z f

theorem flatSphere_of_uniformizer (hU : UniformizerTarget) : FlatSphereTarget := by
  intro N hP
  have hV := four_le_of_closedOriented hP.1
  obtain ⟨Z, -, -⟩ := hU N hP ⟨0, by omega⟩
  exact ⟨Z.trans (onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex]))⟩

/-- In the chart at `v`, the inverse chart meets the vertex only at `0`. -/
theorem chartInv_eq_vtxPt_iff (h : N.IsTriSurface) {v : Fin N.V} {ζ : ℂ}
    (hζ : ζ ∈ (N.vertexChart h v).target) : N.chartInv h.1 v ζ = N.vtxPt h.1 v ↔ ζ = 0 := by
  have hs : N.chartInv h.1 v ζ ∈ (N.vertexChart h v).source := (N.vertexChart h v).map_target hζ
  rw [← vertexChart_eq_zero_iff h hs]
  have hr := (N.vertexChart h v).right_inv hζ
  rw [vertexChart_symm_coe] at hr
  rw [hr]

/-- The flat surface of a prime 6-net is path connected. -/
theorem pathConnectedSpace_flatPt (hP : N.IsPrimeSixNet) : PathConnectedSpace N.FlatPt := by
  obtain ⟨hN, hC, -⟩ := isPrimeSixNet_parts hP
  have hV := four_le_of_closedOriented hN
  refine ⟨⟨N.vtxPt hN ⟨0, by omega⟩⟩, fun p q => ?_⟩
  obtain ⟨γ, -⟩ := exists_shortest_path (Net.FlatPt.edist_ne_top hC p q)
  exact ⟨γ⟩

example [Fact N.IsTriSurface] : IsManifold 𝓘(ℂ) 1 N.FlatPt := inferInstance

/-- Holomorphy in one vertex chart gives holomorphy on the manifold. -/
theorem mdifferentiableAt_of_chart [hF : Fact N.IsTriSurface] {g : N.FlatPt → ℂ} {w : Fin N.V}
    {p : N.FlatPt} (hp : p ∈ (N.vertexChart hF.out w).source)
    (hg : DifferentiableAt ℂ (g ∘ N.chartInv hF.out.1 w) (N.starChart w p)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g p := by
  have he : N.vertexChart hF.out w ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 N.FlatPt :=
    IsManifold.subset_maximalAtlas ⟨w, rfl⟩
  rw [← mdifferentiableWithinAt_univ, mdifferentiableWithinAt_iff_source_of_mem_maximalAtlas he hp,
    mdifferentiableWithinAt_iff_differentiableWithinAt]
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    range_id, preimage_univ, univ_inter, vertexChart_coe, vertexChart_symm_coe]
  exact hg.differentiableWithinAt

/-- **Uniqueness**: two normalized uniformizers with the pole at `v` differ by a constant away
from `v`. -/
theorem uniformizer_unique (hP : N.IsPrimeSixNet) {v : Fin N.V} {Z₁ Z₂ : N.FlatPt ≃ₜ OnePoint ℂ}
    {f₁ f₂ : N.FlatPt → ℂ} (h₁ : IsUniformizer hP v Z₁ f₁) (h₂ : IsUniformizer hP v Z₂ f₂) :
    ∃ c : ℂ, ∀ p, p ≠ N.vtxPt hP.1 v → f₁ p = f₂ p + c := by
  haveI hF : Fact N.IsTriSurface := fact_isTriSurface hP
  haveI := pathConnectedSpace_flatPt hP
  have h : N.IsTriSurface := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨-, -, hd₁, hr₁⟩ := h₁
  obtain ⟨-, -, hd₂, hr₂⟩ := h₂
  set hub := N.vtxPt hP.1 v with hhub
  set G : ℂ → ℂ := fun ζ => f₁ (N.chartInv hP.1 v ζ) - f₂ (N.chartInv hP.1 v ζ) with hG
  set T := (N.vertexChart h v).target with hTdef
  have hT : T ∈ 𝓝 (0 : ℂ) := (N.vertexChart h v).open_target.mem_nhds (by
    rw [vertexChart_target]
    exact Metric.mem_ball_self (Real.rpow_pos_of_pos (by positivity) _))
  have hset : ∀ w : Fin N.V, IsOpen {ζ | ζ ∈ (N.vertexChart h w).target ∧
      N.chartInv hP.1 w ζ ≠ hub} := fun w =>
    ((N.vertexChart h w).continuousOn_symm.isOpen_inter_preimage (N.vertexChart h w).open_target
      isOpen_compl_singleton)
  have hGd : DifferentiableOn ℂ G (T \ {0}) := by
    have e : T \ {0} = {ζ | ζ ∈ T ∧ N.chartInv hP.1 v ζ ≠ hub} := by
      ext ζ
      simp only [mem_diff, mem_singleton_iff, mem_setOf_eq]
      constructor
      · rintro ⟨hζ, h0⟩
        exact ⟨hζ, fun he => h0 ((chartInv_eq_vtxPt_iff h hζ).1 he)⟩
      · rintro ⟨hζ, hne⟩
        exact ⟨hζ, fun h0 => hne ((chartInv_eq_vtxPt_iff h hζ).2 h0)⟩
    rw [e]
    exact (hd₁ v).sub (hd₂ v)
  have hGo : (fun ζ => G ζ - G 0) =o[𝓝[≠] (0 : ℂ)] fun ζ => (ζ - 0)⁻¹ := by
    rw [Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [self_mem_nhdsWithin] with ζ hζ h0
      rw [sub_zero, inv_eq_zero] at h0
      exact absurd h0 hζ)]
    have h0 : Tendsto (fun ζ : ℂ => ζ) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have key : Tendsto (fun ζ => ζ * f₁ (N.chartInv hP.1 v ζ) - ζ * f₂ (N.chartInv hP.1 v ζ)
        - ζ * G 0) (𝓝[≠] (0 : ℂ)) (𝓝 (1 - 1 - 0 * G 0)) :=
      (hr₁.sub hr₂).sub (h0.mul_const _)
    rw [show (1 : ℂ) - 1 - 0 * G 0 = 0 by ring] at key
    refine key.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [sub_zero, div_inv_eq_mul, hG]
    ring
  have hext := differentiableOn_update_limUnder_of_isLittleO hT hGd hGo
  set L := limUnder (𝓝[≠] (0 : ℂ)) G
  classical
  let g : N.FlatPt → ℂ := fun p => if p = hub then L else f₁ p - f₂ p
  have hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
    intro p
    by_cases hp : p = hub
    · have hsrc : hub ∈ (N.vertexChart hF.out v).source := by
        rw [mem_vertexChart_source, edist_self]
        exact ENNReal.ofReal_pos.2 (by positivity)
      have h0 : N.starChart v hub = 0 := by
        rw [← vertexChart_coe hF.out v]
        exact (vertexChart_eq_zero_iff hF.out hsrc).2 rfl
      rw [hp]
      refine mdifferentiableAt_of_chart hsrc ?_
      rw [h0]
      refine ((hext.differentiableAt hT).congr_of_eventuallyEq ?_)
      filter_upwards [hT] with ζ hζ
      by_cases hz : ζ = 0
      · subst hz
        simp [g, (chartInv_eq_vtxPt_iff h hζ).2 rfl, hhub]
      · have hne : N.chartInv hP.1 v ζ ≠ hub := fun he => hz ((chartInv_eq_vtxPt_iff h hζ).1 he)
        simp [g, hne, Function.update_of_ne hz, hG]
    · obtain ⟨w, hw⟩ := exists_near_vtx hF.out p
      refine mdifferentiableAt_of_chart hw ?_
      have hmem : N.starChart w p ∈ {ζ | ζ ∈ (N.vertexChart h w).target ∧
          N.chartInv hP.1 w ζ ≠ hub} := by
        refine ⟨(N.vertexChart h w).map_source hw, ?_⟩
        have hl := (N.vertexChart h w).left_inv hw
        rw [vertexChart_symm_coe, vertexChart_coe] at hl
        rw [hl]
        exact hp
      have hnhd := (hset w).mem_nhds hmem
      refine (((hd₁ w).sub (hd₂ w)).differentiableAt hnhd).congr_of_eventuallyEq ?_
      filter_upwards [hnhd] with ζ hζ
      simp [g, hζ.2]
  obtain ⟨c, hc⟩ := hg.exists_eq_const_of_compactSpace
  refine ⟨c, fun p hp => ?_⟩
  have := congr_fun hc p
  simp only [g, hp, if_false, Function.const_apply] at this
  linear_combination this

/-- **Uniqueness, global form**: two normalized uniformizers with the pole at `v` differ by a translation of
`ℂ`, extended by `∞ ↦ ∞`. -/
theorem uniformizer_eq_map_add (hP : N.IsPrimeSixNet) {v : Fin N.V} {Z₁ Z₂ : N.FlatPt ≃ₜ OnePoint ℂ}
    {f₁ f₂ : N.FlatPt → ℂ} (h₁ : IsUniformizer hP v Z₁ f₁) (h₂ : IsUniformizer hP v Z₂ f₂) :
    ∃ c : ℂ, ∀ p, Z₁ p = OnePoint.map (· + c) (Z₂ p) := by
  obtain ⟨c, hc⟩ := uniformizer_unique hP h₁ h₂
  refine ⟨c, fun p => ?_⟩
  by_cases hp : p = N.vtxPt hP.1 v
  · rw [hp, h₁.1, h₂.1, OnePoint.map_infty]
  · rw [h₁.2.1 p hp, h₂.2.1 p hp, OnePoint.map_some, hc p hp]

/-- The finite part of a uniformizer is holomorphic on the manifold away from the pole. -/
theorem IsUniformizer.mdifferentiableAt [hF : Fact N.IsTriSurface] {hP : N.IsPrimeSixNet} {v : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP v Z f) {p : N.FlatPt}
    (hp : p ≠ N.vtxPt hP.1 v) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p := by
  have h : N.IsTriSurface := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨w, hw⟩ := exists_near_vtx hF.out p
  refine mdifferentiableAt_of_chart hw ?_
  have hset : IsOpen {ζ | ζ ∈ (N.vertexChart h w).target ∧ N.chartInv hP.1 w ζ ≠ N.vtxPt hP.1 v} :=
    (N.vertexChart h w).continuousOn_symm.isOpen_inter_preimage (N.vertexChart h w).open_target
      isOpen_compl_singleton
  have hmem : N.starChart w p ∈ {ζ | ζ ∈ (N.vertexChart h w).target ∧
      N.chartInv hP.1 w ζ ≠ N.vtxPt hP.1 v} := by
    refine ⟨(N.vertexChart h w).map_source hw, ?_⟩
    have hl := (N.vertexChart h w).left_inv hw
    rw [vertexChart_symm_coe, vertexChart_coe] at hl
    rw [hl]
    exact hp
  exact (hU.2.2.1 w).differentiableAt (hset.mem_nhds hmem)

end FixedSep
