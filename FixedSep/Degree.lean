import FixedSep.LocalDegree
import FixedSep.Sphere
import FixedSep.Dipole

/-!
# One simple pole gives a homeomorphism onto the sphere (blueprint node C0.6)

G1 spec `notes/g1-specs/2026-10-18-fixedsep-degree.md` (APPROVE WITH FIXES; the fixes in its §7).
`FixedSep.Dipole` is imported for the chart facts `vtxPt_mem_source` and `vertexChart_vtxPt`.

* `IsSimplePole v f`: `f` is holomorphic off the vertex `v` in every vertex chart, and `f − 1/ζ` is holomorphic at
  `0` in the chart at `v` (residue one; Lean's `0⁻¹ = 0` makes the clause fix `f` at `v` too, a value `extInfty`
  ignores). `extInfty v f`: `f` with `∞` at `v`.
* Chart transfer (`continuousAt_of_chart`, `image_mem_nhds_of_chart`, `injOn_or_two_of_chart`) for any open partial
  homeomorphism to `ℂ`, used only on its source and target.
* At the pole, `G = 1/f` is analytic with `G 0 = 0`, `G′(0) = 1` (`exists_inv`), so `extInfty` is continuous
  (`continuous_extInfty`) and `f` is injective near the pole (`exists_injOn_vtx`).
* On a preconnected surface `f` is not locally constant at any point off the pole (`not_eventually_const`; the clopen
  argument runs on all of `FlatPt`, through `G` at the pole), so it is open there (`image_mem_nhds`); `f` takes every
  value off the pole (`image_compl_eq_univ`: the image is open, and closed by compactness) and takes each value once
  (`injOn_compl`: the values with two preimages, or taken where `f` is not locally injective, form an open and closed
  set that misses the large values); so `extInfty` is a homeomorphism (`exists_homeomorph`) and a uniformizer
  (`exists_isUniformizer`, B1d's four clauses).
-/

section Degree

set_option autoImplicit false

open Complex Metric Set Filter Topology OnePoint

namespace FixedSep

open Net

variable {N : Net} [hF : Fact N.IsTriSurface]

/-- `f` is holomorphic off the vertex `v` in every vertex chart, and `f − 1/ζ` is holomorphic at
`0` in the chart at `v`. -/
def IsSimplePole (v : Fin N.V) (f : N.FlatPt → ℂ) : Prop :=
  (∀ w, ∀ x ∈ (N.vertexChart hF.out w).source, x ≠ N.vtxPt hF.out.1 v →
      AnalyticAt ℂ (f ∘ (N.vertexChart hF.out w).symm) (N.vertexChart hF.out w x)) ∧
    AnalyticAt ℂ (fun ζ => f ((N.vertexChart hF.out v).symm ζ) - ζ⁻¹) 0

open Classical in
/-- `f` extended by `∞` at the vertex `v`. -/
noncomputable def extInfty (v : Fin N.V) (f : N.FlatPt → ℂ) : N.FlatPt → OnePoint ℂ :=
  fun x => if x = N.vtxPt hF.out.1 v then OnePoint.infty else (f x : OnePoint ℂ)

variable {v : Fin N.V} {f : N.FlatPt → ℂ}

theorem extInfty_vtx : extInfty v f (N.vtxPt hF.out.1 v) = OnePoint.infty := if_pos rfl

theorem extInfty_of_ne {x : N.FlatPt} (hx : x ≠ N.vtxPt hF.out.1 v) :
    extInfty v f x = (f x : OnePoint ℂ) := if_neg hx

section ChartTransfer

variable {X : Type*} [TopologicalSpace X] {g : X → ℂ} (e : OpenPartialHomeomorph X ℂ) {x : X}

theorem eventuallyEq_comp_chart (hx : x ∈ e.source) : (g ∘ e.symm) ∘ e =ᶠ[𝓝 x] g := by
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply, e.left_inv hy]

theorem continuousAt_of_chart (hx : x ∈ e.source) (han : AnalyticAt ℂ (g ∘ e.symm) (e x)) :
    ContinuousAt g x :=
  (han.continuousAt.comp (e.continuousAt hx)).congr (eventuallyEq_comp_chart e hx)

theorem not_eventually_const_chart (hx : x ∈ e.source) (hnc : ¬ ∀ᶠ y in 𝓝 x, g y = g x) :
    ¬ ∀ᶠ ζ in 𝓝 (e x), (g ∘ e.symm) ζ = (g ∘ e.symm) (e x) := by
  intro hc
  apply hnc
  filter_upwards [(e.continuousAt hx).tendsto.eventually hc, e.open_source.mem_nhds hx]
    with y hy hys
  simpa [e.left_inv hys, e.left_inv hx] using hy

/-- Open mapping, through a chart. -/
theorem image_mem_nhds_of_chart (hx : x ∈ e.source) (han : AnalyticAt ℂ (g ∘ e.symm) (e x))
    (hnc : ¬ ∀ᶠ y in 𝓝 x, g y = g x) {U : Set X} (hU : U ∈ 𝓝 x) : g '' U ∈ 𝓝 (g x) := by
  have hle := han.eventually_constant_or_nhds_le_map_nhds.resolve_left
    (not_eventually_const_chart e hx hnc)
  have hFx : (g ∘ e.symm) (e x) = g x := by simp [e.left_inv hx]
  rw [hFx] at hle
  refine mem_of_superset
    (hle (image_mem_map (e.image_mem_nhds hx (inter_mem hU (e.open_source.mem_nhds hx))))) ?_
  rintro _ ⟨_, ⟨y, ⟨hyU, hys⟩, rfl⟩, rfl⟩
  exact ⟨y, hyU, by simp [e.left_inv hys]⟩

/-- `injOn_or_two_preimages`, through a chart. -/
theorem injOn_or_two_of_chart (hx : x ∈ e.source) (han : AnalyticAt ℂ (g ∘ e.symm) (e x))
    (hnc : ¬ ∀ᶠ y in 𝓝 x, g y = g x) :
    (∃ U ∈ 𝓝 x, InjOn g U) ∨
      ∀ U ∈ 𝓝 x, ∀ᶠ a in 𝓝[≠] (g x), ∃ y₁ ∈ U, ∃ y₂ ∈ U, y₁ ≠ y₂ ∧ g y₁ = a ∧ g y₂ = a := by
  have hFx : (g ∘ e.symm) (e x) = g x := by simp [e.left_inv hx]
  rcases injOn_or_two_preimages han (not_eventually_const_chart e hx hnc) with
    ⟨U, hU, hinj⟩ | h2
  · left
    refine ⟨e.source ∩ e ⁻¹' U, inter_mem (e.open_source.mem_nhds hx)
      ((e.continuousAt hx).preimage_mem_nhds hU), fun y₁ hy₁ y₂ hy₂ hf => ?_⟩
    refine e.injOn hy₁.1 hy₂.1 (hinj hy₁.2 hy₂.2 ?_)
    simp [e.left_inv hy₁.1, e.left_inv hy₂.1, hf]
  · right
    intro U hU
    have h3 := h2 _ (e.image_mem_nhds hx (inter_mem hU (e.open_source.mem_nhds hx)))
    rw [hFx] at h3
    filter_upwards [h3] with a ha
    obtain ⟨_, ⟨y₁, ⟨hy₁U, hy₁s⟩, rfl⟩, _, ⟨y₂, ⟨hy₂U, hy₂s⟩, rfl⟩, hne, h₁, h₂⟩ := ha
    refine ⟨y₁, hy₁U, y₂, hy₂U, fun h => hne (by rw [h]), ?_, ?_⟩
    · simpa [e.left_inv hy₁s] using h₁
    · simpa [e.left_inv hy₂s] using h₂

end ChartTransfer

namespace IsSimplePole

theorem analyticAt (hS : IsSimplePole v f) {w : Fin N.V} {ζ : ℂ}
    (hζ : ζ ∈ (N.vertexChart hF.out w).target)
    (hne : (N.vertexChart hF.out w).symm ζ ≠ N.vtxPt hF.out.1 v) :
    AnalyticAt ℂ (f ∘ (N.vertexChart hF.out w).symm) ζ := by
  have h := hS.1 w _ ((N.vertexChart hF.out w).map_target hζ) hne
  rwa [(N.vertexChart hF.out w).right_inv hζ] at h

theorem continuousAt (hS : IsSimplePole v f) {x : N.FlatPt} (hx : x ≠ N.vtxPt hF.out.1 v) :
    ContinuousAt f x := by
  obtain ⟨w, hw⟩ := exists_near_vtx hF.out x
  exact continuousAt_of_chart _ hw (hS.1 w x hw hx)

/-- At the pole: `G = 1/f` in the chart at `v` is holomorphic at `0`, with `G 0 = 0` and
`G' 0 = 1`. -/
theorem exists_inv (hS : IsSimplePole v f) :
    ∃ (G : ℂ → ℂ) (r : ℝ), 0 < r ∧ ball 0 r ⊆ (N.vertexChart hF.out v).target ∧
      (∀ ζ ∈ ball (0 : ℂ) r, AnalyticAt ℂ G ζ) ∧ G 0 = 0 ∧ HasStrictDerivAt G 1 0 ∧
      ∀ ζ ∈ ball (0 : ℂ) r, ζ ≠ 0 → G ζ ≠ 0 ∧ f ((N.vertexChart hF.out v).symm ζ) = (G ζ)⁻¹ := by
  set e := N.vertexChart hF.out v
  set g : ℂ → ℂ := fun ζ => f (e.symm ζ) - ζ⁻¹ with hgdef
  have hg : AnalyticAt ℂ g 0 := hS.2
  set d : ℂ → ℂ := fun ζ => 1 + ζ * g ζ with hddef
  have hd : AnalyticAt ℂ d 0 := analyticAt_const.add (analyticAt_id.mul hg)
  have hd0 : d 0 = 1 := by simp [hddef]
  have hd0' : d 0 ≠ 0 := by rw [hd0]; exact one_ne_zero
  set G : ℂ → ℂ := fun ζ => ζ / d ζ with hGdef
  have hG : AnalyticAt ℂ G 0 := analyticAt_id.div hd hd0'
  have hT : e.target ∈ 𝓝 (0 : ℂ) := e.open_target.mem_nhds (by
    rw [vertexChart_target]
    exact Metric.mem_ball_self (Real.rpow_pos_of_pos (by positivity) _))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hG.eventually_analyticAt (hd.continuousAt.eventually_ne hd0')) hT)
  refine ⟨G, r, hr, fun ζ hζ => (hball hζ).2, fun ζ hζ => (hball hζ).1.1, by simp [hGdef], ?_, ?_⟩
  · have hD : HasDerivAt G ((1 * d 0 - 0 * deriv d 0) / d 0 ^ 2) 0 :=
      (hasDerivAt_id' 0).div hd.differentiableAt.hasDerivAt hd0'
    have hs := hG.hasStrictDerivAt
    rw [hD.deriv, hd0] at hs
    simpa using hs
  · intro ζ hζ hζ0
    have hdz : d ζ ≠ 0 := (hball hζ).1.2
    have hdz' : d ζ = ζ * f (e.symm ζ) := by
      show 1 + ζ * (f (e.symm ζ) - ζ⁻¹) = ζ * f (e.symm ζ)
      rw [mul_sub, mul_inv_cancel₀ hζ0]
      ring
    rw [hdz'] at hdz
    have hf0 : f (e.symm ζ) ≠ 0 := right_ne_zero_of_mul hdz
    refine ⟨?_, ?_⟩
    · show ζ / d ζ ≠ 0
      rw [hdz']
      exact div_ne_zero hζ0 hdz
    · show f (e.symm ζ) = (ζ / d ζ)⁻¹
      rw [hdz']
      field_simp

theorem tendsto_infty (hS : IsSimplePole v f) :
    Tendsto (fun x => (f x : OnePoint ℂ)) (𝓝[≠] (N.vtxPt hF.out.1 v)) (𝓝 OnePoint.infty) := by
  obtain ⟨G, r, hr, -, hGan, hG0, -, hGf⟩ := hS.exists_inv
  have hsrc := vtxPt_mem_source v
  have he0 := vertexChart_vtxPt v
  set e := N.vertexChart hF.out v
  set p := N.vtxPt hF.out.1 v
  have hce : Tendsto e (𝓝 p) (𝓝 0) := by
    have h := (e.continuousAt hsrc).tendsto
    rwa [he0] at h
  have hGe : Tendsto (fun x => G (e x)) (𝓝 p) (𝓝 0) := by
    have h := (hGan 0 (mem_ball_self hr)).continuousAt.tendsto.comp hce
    rwa [Function.comp_def, hG0] at h
  have hnear : ∀ᶠ x in 𝓝 p, x ∈ e.source ∧ e x ∈ ball (0 : ℂ) r :=
    Filter.Eventually.and (e.open_source.mem_nhds hsrc) (hce (ball_mem_nhds 0 hr))
  have hval : ∀ᶠ x in 𝓝[≠] p, G (e x) ≠ 0 ∧ f x = (G (e x))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with x hxp hx
    have hne : e x ≠ 0 := fun h0 => hxp ((vertexChart_eq_zero_iff hF.out hx.1).1 h0)
    obtain ⟨h1, h2⟩ := hGf (e x) hx.2 hne
    rw [e.left_inv hx.1] at h2
    exact ⟨h1, h2⟩
  have hnorm : Tendsto (fun x => ‖f x‖) (𝓝[≠] p) atTop := by
    have h0 : Tendsto (fun x => ‖G (e x)‖) (𝓝[≠] p) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, hval.mono fun x hx => norm_pos_iff.2 hx.1⟩
      simpa using hGe.norm.mono_left nhdsWithin_le_nhds
    refine (tendsto_inv_nhdsGT_zero.comp h0).congr' ?_
    filter_upwards [hval] with x hx
    simp [hx.2, norm_inv]
  have hcc : Tendsto f (𝓝[≠] p) (comap ((↑) : ℂ → OnePoint ℂ) (𝓝 OnePoint.infty)) := by
    rw [comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
    exact hnorm
  exact tendsto_comap_iff.1 hcc

theorem continuous_extInfty (hS : IsSimplePole v f) : Continuous (extInfty v f) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x = N.vtxPt hF.out.1 v
  · subst hx
    show Tendsto (extInfty v f) _ _
    rw [extInfty_vtx, ← nhdsNE_sup_pure, tendsto_sup]
    refine ⟨hS.tendsto_infty.congr' ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (extInfty_of_ne hy).symm
    · rw [tendsto_pure_left]
      intro s hs
      rw [extInfty_vtx]
      exact mem_of_mem_nhds hs
  · refine (continuous_coe.continuousAt.comp (hS.continuousAt hx)).congr ?_
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (extInfty_of_ne hy).symm

/-- `f` is not constant near any point off the vertex (identity principle in the charts; at the
vertex, `1/f`; `FlatPt` is connected). -/
theorem not_eventually_const [PreconnectedSpace N.FlatPt] (hS : IsSimplePole v f) {x : N.FlatPt}
    (hx : x ≠ N.vtxPt hF.out.1 v) : ¬ ∀ᶠ y in 𝓝 x, f y = f x := by
  set p := N.vtxPt hF.out.1 v
  set E : Set N.FlatPt := {x | x ≠ p ∧ ∀ᶠ y in 𝓝 x, f y = f x} with hEdef
  have hEo : IsOpen E := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    filter_upwards [eventually_eventually_nhds.2 hx.2, hx.2, eventually_ne_nhds hx.1]
      with y hy1 hy2 hy3
    exact ⟨hy3, hy1.mono fun z hz => hz.trans hy2.symm⟩
  have hEc : IsClosed E := by
    refine isClosed_iff_frequently.2 fun x hx => ?_
    by_cases hxp : x = p
    · exfalso
      rw [hxp] at hx
      obtain ⟨G, r, hr, -, hGan, hG0, -, hGf⟩ := hS.exists_inv
      have hsrc := vtxPt_mem_source v
      have he0 := vertexChart_vtxPt v
      set e := N.vertexChart hF.out v
      have hce : Tendsto e (𝓝 p) (𝓝 0) := by
        have h := (e.continuousAt hsrc).tendsto
        rwa [he0] at h
      have hS' : ∀ᶠ y in 𝓝 p, y ∈ e.source ∧ e y ∈ ball (0 : ℂ) r :=
        Filter.Eventually.and (e.open_source.mem_nhds hsrc) (hce (ball_mem_nhds 0 hr))
      obtain ⟨y, hyE, hys, hyb⟩ := (hx.and_eventually hS').exists
      have hy0 : e y ≠ 0 := fun h0 => hyE.1 ((vertexChart_eq_zero_iff hF.out hys).1 h0)
      have hloc : G =ᶠ[𝓝 (e y)] fun _ => G (e y) := by
        have hc := (e.continuousAt_symm (e.map_source hys)).tendsto
        rw [e.left_inv hys] at hc
        filter_upwards [hc.eventually hyE.2, isOpen_ball.mem_nhds hyb,
          isOpen_compl_singleton.mem_nhds hy0] with ζ h1 h2 h3
        have e1 := (hGf ζ h2 h3).2
        have e2 := (hGf (e y) hyb hy0).2
        rw [e.left_inv hys] at e2
        rw [← inv_inj, ← e1, ← e2]
        exact h1
      have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hGan analyticOnNhd_const
        (convex_ball _ _).isPreconnected hyb hloc
      have h0 := heq (mem_ball_self hr)
      rw [hG0] at h0
      exact (hGf (e y) hyb hy0).1 h0.symm
    · obtain ⟨w, hw⟩ := exists_near_vtx hF.out x
      set e := N.vertexChart hF.out w
      have hOo : IsOpen {ζ | ζ ∈ e.target ∧ e.symm ζ ≠ p} :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target isOpen_compl_singleton
      have hxO : e x ∈ {ζ | ζ ∈ e.target ∧ e.symm ζ ≠ p} :=
        ⟨e.map_source hw, by rw [e.left_inv hw]; exact hxp⟩
      obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hOo _ hxO
      have hFan : AnalyticOnNhd ℂ (f ∘ e.symm) (ball (e x) ρ) :=
        fun ζ hζ => hS.analyticAt (hρO hζ).1 (hρO hζ).2
      have hS' : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ e y ∈ ball (e x) ρ :=
        Filter.Eventually.and (e.open_source.mem_nhds hw)
          ((e.continuousAt hw).preimage_mem_nhds (ball_mem_nhds _ hρ))
      obtain ⟨y, hyE, hys, hyb⟩ := (hx.and_eventually hS').exists
      have hloc : (f ∘ e.symm) =ᶠ[𝓝 (e y)] fun _ => f y := by
        have hc := (e.continuousAt_symm (e.map_source hys)).tendsto
        rw [e.left_inv hys] at hc
        exact hc.eventually hyE.2
      have heq := hFan.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ _).isPreconnected hyb hloc
      have hfx : f x = f y := by
        have h1 := heq (mem_ball_self hρ)
        simpa [Function.comp_apply, e.left_inv hw] using h1
      refine ⟨hxp, ?_⟩
      filter_upwards [hS'] with z hz
      have h1 := heq hz.2
      simp only [Function.comp_apply, e.left_inv hz.1] at h1
      rw [h1, hfx]
  rcases isClopen_iff.1 ⟨hEc, hEo⟩ with h | h
  · intro hc
    have hxE : x ∈ E := ⟨hx, hc⟩
    rw [h] at hxE
    exact hxE
  · have hpE : p ∈ E := h ▸ mem_univ p
    exact absurd rfl hpE.1

/-- **Open mapping** at points off the vertex. -/
theorem image_mem_nhds [PreconnectedSpace N.FlatPt] (hS : IsSimplePole v f) {x : N.FlatPt}
    (hx : x ≠ N.vtxPt hF.out.1 v) {U : Set N.FlatPt} (hU : U ∈ 𝓝 x) : f '' U ∈ 𝓝 (f x) := by
  obtain ⟨w, hw⟩ := exists_near_vtx hF.out x
  exact image_mem_nhds_of_chart _ hw (hS.1 w x hw hx) (hS.not_eventually_const hx) hU

/-- At a point off the vertex, `f` is injective nearby, or every nearby value other than `f x` is
taken twice in any given neighbourhood. -/
theorem injOn_or_two [PreconnectedSpace N.FlatPt] (hS : IsSimplePole v f) {x : N.FlatPt}
    (hx : x ≠ N.vtxPt hF.out.1 v) :
    (∃ U ∈ 𝓝 x, InjOn f U) ∨
      ∀ U ∈ 𝓝 x, ∀ᶠ a in 𝓝[≠] (f x), ∃ y₁ ∈ U, ∃ y₂ ∈ U, y₁ ≠ y₂ ∧ f y₁ = a ∧ f y₂ = a := by
  obtain ⟨w, hw⟩ := exists_near_vtx hF.out x
  exact injOn_or_two_of_chart _ hw (hS.1 w x hw hx) (hS.not_eventually_const hx)

/-- Near the vertex, `f` is injective (`G = 1/f` has `G' 0 = 1`). -/
theorem exists_injOn_vtx (hS : IsSimplePole v f) :
    ∃ V : Set N.FlatPt, IsOpen V ∧ N.vtxPt hF.out.1 v ∈ V ∧
      InjOn f (V \ {N.vtxPt hF.out.1 v}) := by
  obtain ⟨G, r, hr, -, -, -, hGd, hGf⟩ := hS.exists_inv
  have hsrc := vtxPt_mem_source v
  have he0 := vertexChart_vtxPt v
  set e := N.vertexChart hF.out v
  obtain ⟨U₀, hU₀, hinj⟩ := exists_injOn_of_hasStrictDerivAt hGd one_ne_zero
  obtain ⟨t, ht, hto, ht0⟩ := _root_.mem_nhds_iff.1 (inter_mem hU₀ (ball_mem_nhds (0 : ℂ) hr))
  refine ⟨e.source ∩ e ⁻¹' t, e.continuousOn.isOpen_inter_preimage e.open_source hto,
    ⟨hsrc, by rw [mem_preimage, he0]; exact ht0⟩, ?_⟩
  rintro y₁ ⟨⟨hy₁s, hy₁t⟩, hy₁p⟩ y₂ ⟨⟨hy₂s, hy₂t⟩, hy₂p⟩ hf
  have hne₁ : e y₁ ≠ 0 := fun h0 => hy₁p ((vertexChart_eq_zero_iff hF.out hy₁s).1 h0)
  have hne₂ : e y₂ ≠ 0 := fun h0 => hy₂p ((vertexChart_eq_zero_iff hF.out hy₂s).1 h0)
  have e₁ := (hGf _ (ht hy₁t).2 hne₁).2
  have e₂ := (hGf _ (ht hy₂t).2 hne₂).2
  rw [e.left_inv hy₁s] at e₁
  rw [e.left_inv hy₂s] at e₂
  refine e.injOn hy₁s hy₂s (hinj (ht hy₁t).1 (ht hy₂t).1 ?_)
  rw [← inv_inj, ← e₁, ← e₂, hf]

theorem isClosed_image (hS : IsSimplePole v f) {K : Set N.FlatPt} (hK : IsClosed K) :
    IsClosed (f '' (K \ {N.vtxPt hF.out.1 v})) := by
  have hc := (hK.isCompact.image hS.continuous_extInfty).isClosed
  convert hc.preimage continuous_coe using 1
  ext a
  constructor
  · rintro ⟨y, ⟨hyK, hyp⟩, rfl⟩
    exact ⟨y, hyK, extInfty_of_ne hyp⟩
  · rintro ⟨y, hyK, hy⟩
    by_cases hyp : y = N.vtxPt hF.out.1 v
    · rw [hyp, extInfty_vtx] at hy
      exact absurd hy (infty_ne_coe a)
    · rw [extInfty_of_ne hyp] at hy
      exact ⟨y, ⟨hyK, hyp⟩, coe_injective hy⟩

/-- Every complex number is a value of `f` off the vertex. -/
theorem image_compl_eq_univ [PreconnectedSpace N.FlatPt] (hS : IsSimplePole v f) :
    f '' {N.vtxPt hF.out.1 v}ᶜ = univ := by
  set p := N.vtxPt hF.out.1 v
  have hcl : IsClosed (f '' {p}ᶜ) := by
    have h := hS.isClosed_image isClosed_univ
    rwa [← compl_eq_univ_diff] at h
  have hop : IsOpen (f '' {p}ᶜ) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hS.image_mem_nhds hx (isOpen_compl_singleton.mem_nhds hx)
  refine (isClopen_iff.1 ⟨hcl, hop⟩).resolve_left fun h => ?_
  obtain ⟨G, r, hr, hball, -⟩ := hS.exists_inv
  have hζ : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hne : (N.vertexChart hF.out v).symm ((r / 2 : ℝ) : ℂ) ≠ p := fun he => by
    have h0 := (chartInv_eq_vtxPt_iff hF.out (hball hζ)).1 he
    rw [Complex.ofReal_eq_zero] at h0
    linarith
  have hmem : f ((N.vertexChart hF.out v).symm ((r / 2 : ℝ) : ℂ)) ∈ f '' {p}ᶜ := ⟨_, hne, rfl⟩
  rw [h] at hmem
  exact hmem

/-- `f` is injective off the vertex: the values taken twice, or at a point where `f` is not
injective nearby, form a clopen set of complex numbers that misses the large ones. -/
theorem injOn_compl [PreconnectedSpace N.FlatPt] (hS : IsSimplePole v f) :
    InjOn f {N.vtxPt hF.out.1 v}ᶜ := by
  set p := N.vtxPt hF.out.1 v
  set C : Set ℂ := {a | (∃ x y, x ≠ p ∧ y ≠ p ∧ x ≠ y ∧ f x = a ∧ f y = a) ∨
    ∃ x, x ≠ p ∧ f x = a ∧ ∀ U ∈ 𝓝 x, ¬ InjOn f U} with hCdef
  have hCo : IsOpen C := by
    refine isOpen_iff_mem_nhds.2 fun a ha => ?_
    rcases ha with ⟨x, y, hxp, hyp, hxy, hxa, hya⟩ | ⟨x, hxp, hxa, hni⟩
    · obtain ⟨u, u', hu, hu', hxu, hyu', huu'⟩ := t2_separation hxy
      have h1 := hS.image_mem_nhds hxp
        (inter_mem (hu.mem_nhds hxu) (isOpen_compl_singleton.mem_nhds hxp))
      have h2 := hS.image_mem_nhds hyp
        (inter_mem (hu'.mem_nhds hyu') (isOpen_compl_singleton.mem_nhds hyp))
      rw [hxa] at h1
      rw [hya] at h2
      filter_upwards [h1, h2] with b hb1 hb2
      obtain ⟨x', ⟨hx'u, hx'p⟩, hx'b⟩ := hb1
      obtain ⟨y', ⟨hy'u, hy'p⟩, hy'b⟩ := hb2
      exact Or.inl ⟨x', y', hx'p, hy'p, huu'.ne_of_mem hx'u hy'u, hx'b, hy'b⟩
    · rcases hS.injOn_or_two hxp with ⟨U, hU, hinj⟩ | h2
      · exact absurd hinj (hni U hU)
      · have h3 := h2 _ (isOpen_compl_singleton.mem_nhds hxp)
        rw [hxa] at h3
        rw [← nhdsNE_sup_pure a, mem_sup]
        refine ⟨?_, mem_pure.2 (Or.inr ⟨x, hxp, hxa, hni⟩)⟩
        filter_upwards [h3] with b hb
        obtain ⟨y₁, hy₁, y₂, hy₂, hne, h₁, h₂⟩ := hb
        exact Or.inl ⟨y₁, y₂, hy₁, hy₂, hne, h₁, h₂⟩
  have hCc : IsClosed C := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun a ha => ?_)
    have hU : ∃ U : Set N.FlatPt, IsOpen U ∧ InjOn f U ∧ ∀ x, x ≠ p → f x = a → x ∈ U := by
      by_cases hpre : ∃ x, x ≠ p ∧ f x = a
      · obtain ⟨x, hxp, hxa⟩ := hpre
        have hloc : ∃ U ∈ 𝓝 x, InjOn f U := by
          by_contra hcon
          push Not at hcon
          exact ha (Or.inr ⟨x, hxp, hxa, hcon⟩)
        obtain ⟨U, hU, hinj⟩ := hloc
        obtain ⟨t, ht, hto, hxt⟩ := _root_.mem_nhds_iff.1 hU
        refine ⟨t, hto, hinj.mono ht, fun y hyp hya => ?_⟩
        by_contra hyt
        have hxy : y ≠ x := fun h => hyt (h ▸ hxt)
        exact ha (Or.inl ⟨y, x, hyp, hxp, hxy, hya, hxa⟩)
      · push Not at hpre
        exact ⟨∅, isOpen_empty, injOn_empty f, fun x hxp hxa => absurd hxa (hpre x hxp)⟩
    obtain ⟨U, hUo, hinj, hpre⟩ := hU
    have hT := hS.isClosed_image hUo.isClosed_compl
    have haT : a ∉ f '' (Uᶜ \ {p}) := by
      rintro ⟨x, ⟨hxU, hxp⟩, hxa⟩
      exact hxU (hpre x hxp hxa)
    filter_upwards [hT.isOpen_compl.mem_nhds haT] with b hb hbC
    have hin : ∀ x, x ≠ p → f x = b → x ∈ U := fun x hxp hxb =>
      Classical.byContradiction fun h => hb ⟨x, ⟨h, hxp⟩, hxb⟩
    rcases hbC with ⟨x, y, hxp, hyp, hxy, hxb, hyb⟩ | ⟨x, hxp, hxb, hni⟩
    · exact hxy (hinj (hin x hxp hxb) (hin y hyp hyb) (hxb.trans hyb.symm))
    · exact hni U (hUo.mem_nhds (hin x hxp hxb)) hinj
  have hCne : C ≠ univ := by
    obtain ⟨V, hVo, hpV, hVinj⟩ := hS.exists_injOn_vtx
    have hKc : IsCompact (f '' Vᶜ) := hVo.isClosed_compl.isCompact.image_of_continuousOn
      fun x hx => (hS.continuousAt (x := x) fun h => hx (by rw [h]; exact hpV)).continuousWithinAt
    obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
    set a : ℂ := ((|R| + 1 : ℝ) : ℂ)
    have ha : R < ‖a‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [le_abs_self R]
    have hpre : ∀ x, x ≠ p → f x = a → x ∈ V \ {p} := fun x hxp hxa => by
      refine ⟨Classical.byContradiction fun hxV => ?_, hxp⟩
      have h1 := hR _ ⟨x, hxV, rfl⟩
      rw [hxa] at h1
      linarith
    intro hC'
    have haC : a ∈ C := hC' ▸ mem_univ a
    rcases haC with ⟨x, y, hxp, hyp, hxy, hxa, hya⟩ | ⟨x, hxp, hxa, hni⟩
    · exact hxy (hVinj (hpre x hxp hxa) (hpre y hyp hya) (hxa.trans hya.symm))
    · exact hni _ ((hVo.sdiff isClosed_singleton).mem_nhds (hpre x hxp hxa)) hVinj
  have hCe : C = ∅ := (isClopen_iff.1 ⟨hCc, hCo⟩).resolve_right hCne
  intro x hx y hy hxy
  by_contra hne
  have hmem : f x ∈ C := Or.inl ⟨x, y, hx, hy, hne, rfl, hxy.symm⟩
  rw [hCe] at hmem
  exact hmem

theorem bijective_extInfty [PreconnectedSpace N.FlatPt] (hS : IsSimplePole v f) :
    Function.Bijective (extInfty v f) := by
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · by_cases hx : x = N.vtxPt hF.out.1 v <;> by_cases hy : y = N.vtxPt hF.out.1 v
    · rw [hx, hy]
    · rw [hx, extInfty_vtx, extInfty_of_ne hy] at hxy
      exact absurd hxy (infty_ne_coe _)
    · rw [hy, extInfty_vtx, extInfty_of_ne hx] at hxy
      exact absurd hxy (coe_ne_infty _)
    · rw [extInfty_of_ne hx, extInfty_of_ne hy] at hxy
      exact hS.injOn_compl hx hy (coe_injective hxy)
  · cases z with
    | infty => exact ⟨_, extInfty_vtx⟩
    | coe a =>
      have ha : a ∈ f '' {N.vtxPt hF.out.1 v}ᶜ := hS.image_compl_eq_univ ▸ mem_univ a
      obtain ⟨x, hx, hxa⟩ := ha
      exact ⟨x, by rw [extInfty_of_ne hx, hxa]⟩

/-- **Degree one**: `f`, extended by `∞` at the vertex, is a homeomorphism onto the sphere. -/
theorem exists_homeomorph [PreconnectedSpace N.FlatPt] (hS : IsSimplePole v f) :
    ∃ Z : N.FlatPt ≃ₜ OnePoint ℂ, ⇑Z = extInfty v f :=
  ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hS.bijective_extInfty)
    hS.continuous_extInfty, rfl⟩

end IsSimplePole

/-- **C0.6.** A function with a simple pole at `v` and holomorphic elsewhere, in the charts, is a
normalized uniformizer with its pole at `v`. -/
theorem exists_isUniformizer (hP : N.IsPrimeSixNet) (hS : IsSimplePole v f) :
    ∃ Z : N.FlatPt ≃ₜ OnePoint ℂ, IsUniformizer hP v Z f := by
  haveI := pathConnectedSpace_flatPt hP
  obtain ⟨Z, hZ⟩ := hS.exists_homeomorph
  refine ⟨Z, ?_, fun x hx => ?_, fun w ζ hζ => ?_, ?_⟩
  · rw [hZ]
    exact extInfty_vtx (N := N) (v := v) (f := f)
  · rw [hZ]
    exact extInfty_of_ne (N := N) (v := v) (f := f) hx
  · exact (hS.analyticAt hζ.1 hζ.2).differentiableAt.differentiableWithinAt
  · have h0 : Tendsto (fun ζ : ℂ => ζ) (𝓝 0) (𝓝 0) := tendsto_id
    have h1 := ((h0.mul hS.2.continuousAt.tendsto).add_const 1).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [zero_mul, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [mul_sub, mul_inv_cancel₀ hζ, sub_add_cancel]
    rfl

end FixedSep

end Degree
