import FixedSep.Chart
import FixedSep.Disc

/-!
# Harmonic and sub-mean-value functions on the flat surface (blueprint node C0.2)

G1 spec `notes/g1-specs/2026-10-18-fixedsep-harmonic.md` (APPROVE WITH FIXES; the fix that concerns this step, a
Lean control for the nonemptiness hypothesis of the maximum principles, in its §7 and `FixedSep/HarmonicTests.lean`).
The surface layer of the potential theory that C0.3–C0.6 use; the plane facts are C0.1, `FixedSep/Disc.lean`.

* `HarmonicAtPt u p`: `u` is harmonic at `p` in the chart at `p`. By `harmonicAtPt_iff` this is harmonicity in any
  vertex chart containing `p` (the transitions are holomorphic, `harmonicAt_chart_of_chart`), so nothing depends on
  the choice made by `nearVtx`. Openness, continuity, sums, differences, scalar multiples, constants, locality.
* The maximum principle (`exists_mem_frontier_isMaxOn`): on an open, nonempty `W ≠ univ` of a preconnected surface, a
  function harmonic on `W` and continuous on `closure W` attains its maximum over `closure W` on the frontier.
  Harnack's principle for increasing sequences (`harmonicAtPt_of_monotone`) and uniform limits
  (`harmonicAtPt_of_tendstoUniformlyOn`) on an open `W`.
* `SubmeanAt s p`: continuity on a closed chart disc about `p`, in the chart at `p`, and the sub-mean-value inequality
  on every circle of smaller radius about `p`. Harmonic functions are sub-mean (`HarmonicAtPt.submeanAt`); the class
  is closed under `max` and under subtracting harmonic functions, is local (`SubmeanAt.congr_nhds`), and passes to any
  function above it that agrees with it at the point and is continuous near it (`SubmeanAt.of_le`). Its maximum
  principle (`exists_mem_frontier_isMaxOn_of_submean`) and the comparison principle with harmonic functions
  (`le_of_submean_of_harmonic`) are what C0.3's Perron construction uses.
-/

set_option autoImplicit false

open Complex Metric Real Set Filter Topology InnerProductSpace

namespace FixedSep

open Net
open scoped Manifold

variable {N : Net} [hF : Fact N.IsTriSurface]

/-- `u` is harmonic at `p`: harmonic in the chart at `p`. -/
def HarmonicAtPt (u : N.FlatPt → ℝ) (p : N.FlatPt) : Prop :=
  HarmonicAt (u ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)

omit hF in
/-- Harmonicity in one vertex chart gives harmonicity in any other vertex chart at the same point. -/
theorem harmonicAt_chart_of_chart (h : N.IsTriSurface) {u : N.FlatPt → ℝ} {v w : Fin N.V}
    {p : N.FlatPt} (hpv : p ∈ (N.vertexChart h v).source) (hpw : p ∈ (N.vertexChart h w).source)
    (hu : HarmonicAt (u ∘ (N.vertexChart h v).symm) (N.vertexChart h v p)) :
    HarmonicAt (u ∘ (N.vertexChart h w).symm) (N.vertexChart h w p) := by
  set e := N.vertexChart h v
  set e' := N.vertexChart h w
  have hsrc : e' p ∈ (e'.symm ≫ₕ e).source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨e'.map_source hpw, ?_⟩
    rw [Set.mem_preimage, e'.left_inv hpw]
    exact hpv
  have hopen : IsOpen (e'.symm ≫ₕ e).source := (e'.symm ≫ₕ e).open_source
  have hφ : AnalyticAt ℂ (e'.symm ≫ₕ e) (e' p) :=
    (transition_differentiableOn h w v).analyticAt (hopen.mem_nhds hsrc)
  have hφp : (e'.symm ≫ₕ e) (e' p) = e p := by
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, e'.left_inv hpw]
  have hu' : HarmonicAt (u ∘ e.symm) ((e'.symm ≫ₕ e) (e' p)) := by
    rw [hφp]
    exact hu
  have hcomp := harmonicAt_comp hu' hφ
  have he : u ∘ e'.symm =ᶠ[𝓝 (e' p)] (u ∘ e.symm) ∘ (e'.symm ≫ₕ e) := by
    filter_upwards [hopen.mem_nhds hsrc] with ζ hζ
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hζ
    simp only [Function.comp_apply, OpenPartialHomeomorph.coe_trans]
    rw [e.left_inv hζ.2]
  exact (harmonicAt_congr_nhds he).2 hcomp

theorem mem_chartAt_source (p : N.FlatPt) :
    p ∈ (N.vertexChart hF.out (N.nearVtx hF.out p)).source :=
  (exists_near_vtx hF.out p).choose_spec

/-- **Independence of the chart.** -/
theorem harmonicAtPt_iff {u : N.FlatPt → ℝ} {w : Fin N.V} {p : N.FlatPt}
    (hp : p ∈ (N.vertexChart hF.out w).source) :
    HarmonicAtPt u p ↔
      HarmonicAt (u ∘ (N.vertexChart hF.out w).symm) (N.vertexChart hF.out w p) :=
  ⟨harmonicAt_chart_of_chart hF.out (mem_chartAt_source p) hp,
    harmonicAt_chart_of_chart hF.out hp (mem_chartAt_source p)⟩

theorem isOpen_setOf_harmonicAtPt (u : N.FlatPt → ℝ) : IsOpen {p : N.FlatPt | HarmonicAtPt u p} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  set e := N.vertexChart hF.out (N.nearVtx hF.out p)
  have hps : p ∈ e.source := mem_chartAt_source p
  have hh : HarmonicAt (u ∘ e.symm) (e p) := hp
  have h2 : ∀ᶠ q in 𝓝 p, e q ∈ {ζ | HarmonicAt (u ∘ e.symm) ζ} :=
    (e.continuousAt hps).eventually_mem ((isOpen_setOf_harmonicAt _).mem_nhds hh)
  filter_upwards [e.open_source.mem_nhds hps, h2] with q hq hq2
  exact (harmonicAtPt_iff hq).2 hq2

theorem HarmonicAtPt.continuousAt {u : N.FlatPt → ℝ} {p : N.FlatPt} (hu : HarmonicAtPt u p) :
    ContinuousAt u p := by
  set e := N.vertexChart hF.out (N.nearVtx hF.out p)
  have hps : p ∈ e.source := mem_chartAt_source p
  have h0 : HarmonicAt (u ∘ e.symm) (e p) := hu
  have h1 : ContinuousAt (u ∘ e.symm) (e p) := h0.1.continuousAt
  have h2 : ContinuousAt ((u ∘ e.symm) ∘ e) p := h1.comp (e.continuousAt hps)
  refine h2.congr ?_
  filter_upwards [e.open_source.mem_nhds hps] with q hq
  simp [e.left_inv hq]

theorem HarmonicAtPt.sub {u₁ u₂ : N.FlatPt → ℝ} {p : N.FlatPt} (h₁ : HarmonicAtPt u₁ p)
    (h₂ : HarmonicAtPt u₂ p) : HarmonicAtPt (u₁ - u₂) p :=
  InnerProductSpace.HarmonicAt.sub h₁ h₂

theorem harmonicAtPt_const (a : ℝ) (p : N.FlatPt) : HarmonicAtPt (fun _ => a) p :=
  harmonicAt_const a

/-- **Local maximum principle** on the flat surface. -/
theorem HarmonicAtPt.eventually_eq_of_isLocalMax {u : N.FlatPt → ℝ} {p : N.FlatPt}
    (hu : HarmonicAtPt u p) (hmax : IsLocalMax u p) : ∀ᶠ q in 𝓝 p, u q = u p := by
  set e := N.vertexChart hF.out (N.nearVtx hF.out p)
  have hps : p ∈ e.source := mem_chartAt_source p
  have h0 : HarmonicAt (u ∘ e.symm) (e p) := hu
  have hT : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    have := (e.continuousAt_symm (e.map_source hps)).tendsto
    rwa [e.left_inv hps] at this
  have hmax' : IsLocalMax (u ∘ e.symm) (e p) := by
    show ∀ᶠ ζ in 𝓝 (e p), (u ∘ e.symm) ζ ≤ (u ∘ e.symm) (e p)
    filter_upwards [hT.eventually (hmax : ∀ᶠ x in 𝓝 p, u x ≤ u p)] with ζ hζ
    simp only [Function.comp_apply, e.left_inv hps]
    exact hζ
  have hev := FixedSep.eventually_eq_of_isLocalMax h0 hmax'
  filter_upwards [(e.continuousAt hps).tendsto.eventually hev, e.open_source.mem_nhds hps] with q hq hqs
  simp only [Function.comp_apply, e.left_inv hqs, e.left_inv hps] at hq
  exact hq

/-- **Maximum principle** on an open proper subset of the connected flat surface: the maximum over the
closure is attained on the frontier. -/
theorem exists_mem_frontier_isMaxOn [PreconnectedSpace N.FlatPt] {u : N.FlatPt → ℝ}
    {W : Set N.FlatPt} (hW : IsOpen W) (hWu : W ≠ univ) (hWne : W.Nonempty)
    (hu : ∀ p ∈ W, HarmonicAtPt u p) (hc : ContinuousOn u (closure W)) :
    ∃ q ∈ frontier W, IsMaxOn u (closure W) q := by
  have hK : IsCompact (closure W) := isClosed_closure.isCompact
  obtain ⟨q₀, hq₀, hmax⟩ := hK.exists_isMaxOn (hWne.mono subset_closure) hc
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  set A := closure W ∩ u ⁻¹' {u q₀}
  have hAW : A ⊆ W := fun x hx => by
    by_contra hxW
    have hfr : x ∈ frontier W := by
      rw [frontier, Set.mem_diff, hW.interior_eq]
      exact ⟨hx.1, hxW⟩
    apply hcon x hfr
    rw [isMaxOn_iff]
    intro y hy
    rw [show u x = u q₀ from hx.2]
    exact hmax hy
  have hAclosed : IsClosed A := hc.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hAopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hxW := hAW hx
    have hxM : u x = u q₀ := hx.2
    have hloc : IsLocalMax u x := by
      show ∀ᶠ y in 𝓝 x, u y ≤ u x
      filter_upwards [hW.mem_nhds hxW] with y hy
      rw [hxM]
      exact hmax (subset_closure hy)
    filter_upwards [(hu x hxW).eventually_eq_of_isLocalMax hloc, hW.mem_nhds hxW] with y hy hyW
    exact ⟨subset_closure hyW, by rw [Set.mem_preimage, Set.mem_singleton_iff, hy, hxM]⟩
  have hAne : A.Nonempty := ⟨q₀, hq₀, rfl⟩
  have hAuniv : A = univ := IsClopen.eq_univ ⟨hAclosed, hAopen⟩ hAne
  exact hWu (eq_univ_of_univ_subset (hAuniv ▸ hAW))

/-- **Harnack's principle** on the flat surface. -/
theorem harmonicAtPt_of_monotone {u : ℕ → N.FlatPt → ℝ} {v : N.FlatPt → ℝ} {W : Set N.FlatPt}
    (hW : IsOpen W) (hu : ∀ n, ∀ p ∈ W, HarmonicAtPt (u n) p)
    (hmono : ∀ p ∈ W, Monotone fun n => u n p)
    (hlim : ∀ p ∈ W, Tendsto (fun n => u n p) atTop (𝓝 (v p))) :
    ∀ p ∈ W, HarmonicAtPt v p := by
  intro p hp
  set e := N.vertexChart hF.out (N.nearVtx hF.out p)
  have hps : p ∈ e.source := mem_chartAt_source p
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' (W ∩ e.source)) :=
    e.isOpen_inter_preimage_symm (hW.inter e.open_source)
  have hpO : e p ∈ e.target ∩ e.symm ⁻¹' (W ∩ e.source) := by
    refine ⟨e.map_source hps, ?_⟩
    rw [Set.mem_preimage, e.left_inv hps]
    exact ⟨hp, hps⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO (e p) hpO
  have hmem : ∀ ζ ∈ ball (e p) r, e.symm ζ ∈ W ∧ e.symm ζ ∈ e.source ∧ e (e.symm ζ) = ζ :=
    fun ζ hζ => ⟨(hball hζ).2.1, (hball hζ).2.2, e.right_inv (hball hζ).1⟩
  have hharm : ∀ n, HarmonicOnNhd (u n ∘ e.symm) (ball (e p) r) := fun n ζ hζ => by
    obtain ⟨hW', hs', hr'⟩ := hmem ζ hζ
    have := (harmonicAtPt_iff hs').1 (hu n _ hW')
    rwa [hr'] at this
  have hv : HarmonicOnNhd (v ∘ e.symm) (ball (e p) r) :=
    harmonicOnNhd_of_monotone hharm (fun ζ hζ => hmono _ (hmem ζ hζ).1)
      (fun ζ hζ => hlim _ (hmem ζ hζ).1)
  exact hv (e p) (mem_ball_self hr)

/-! ## Subharmonic functions in the sub-mean-value form -/

/-- `s` has the sub-mean-value property at `p`: in the chart at `p`, on a closed disc about `p` inside the
chart, `s` is continuous and `s p` is at most its average over every circle about `p`. -/
def SubmeanAt (s : N.FlatPt → ℝ) (p : N.FlatPt) : Prop :=
  ∃ ρ₀ > 0, closedBall (chartAt ℂ p p) ρ₀ ⊆ (chartAt ℂ p).target ∧
    ContinuousOn (s ∘ (chartAt ℂ p).symm) (closedBall (chartAt ℂ p p) ρ₀) ∧
    ∀ ρ ∈ Ioo 0 ρ₀, s p ≤ Real.circleAverage (s ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ρ

theorem SubmeanAt.mono {s : N.FlatPt → ℝ} {p : N.FlatPt} {ρ₀ ρ₁ : ℝ} (h : ρ₁ ≤ ρ₀)
    (hs : closedBall (chartAt ℂ p p) ρ₀ ⊆ (chartAt ℂ p).target ∧
      ContinuousOn (s ∘ (chartAt ℂ p).symm) (closedBall (chartAt ℂ p p) ρ₀) ∧
      ∀ ρ ∈ Ioo 0 ρ₀, s p ≤ Real.circleAverage (s ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ρ) :
    closedBall (chartAt ℂ p p) ρ₁ ⊆ (chartAt ℂ p).target ∧
      ContinuousOn (s ∘ (chartAt ℂ p).symm) (closedBall (chartAt ℂ p p) ρ₁) ∧
      ∀ ρ ∈ Ioo 0 ρ₁, s p ≤ Real.circleAverage (s ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ρ :=
  ⟨(closedBall_subset_closedBall h).trans hs.1, hs.2.1.mono (closedBall_subset_closedBall h),
    fun ρ hρ => hs.2.2 ρ ⟨hρ.1, hρ.2.trans_le h⟩⟩

/-- Harmonic functions have the mean value property in the chart. -/
theorem HarmonicAtPt.exists_circleAverage_eq {u : N.FlatPt → ℝ} {p : N.FlatPt} (hu : HarmonicAtPt u p) :
    ∃ ρ₀ > 0, closedBall (chartAt ℂ p p) ρ₀ ⊆ (chartAt ℂ p).target ∧
      HarmonicOnNhd (u ∘ (chartAt ℂ p).symm) (closedBall (chartAt ℂ p p) ρ₀) ∧
      ∀ ρ ∈ Ioo 0 ρ₀, Real.circleAverage (u ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ρ = u p := by
  set e := chartAt ℂ p
  have hps : p ∈ e.source := mem_chart_source ℂ p
  have hO : IsOpen (e.target ∩ {ζ | HarmonicAt (u ∘ e.symm) ζ}) :=
    e.open_target.inter (isOpen_setOf_harmonicAt _)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hO (e p) ⟨e.map_source hps, hu⟩
  refine ⟨ε / 2, half_pos hε, fun ζ hζ => (hsub ((closedBall_subset_ball (half_lt_self hε)) hζ)).1,
    fun ζ hζ => (hsub ((closedBall_subset_ball (half_lt_self hε)) hζ)).2, fun ρ hρ => ?_⟩
  have hH : HarmonicOnNhd (u ∘ e.symm) (closedBall (e p) |ρ|) := fun ζ hζ => by
    rw [abs_of_pos hρ.1] at hζ
    exact (hsub ((closedBall_subset_ball (hρ.2.trans (half_lt_self hε))) hζ)).2
  rw [HarmonicOnNhd.circleAverage_eq hH, Function.comp_apply, e.left_inv hps]

theorem HarmonicAtPt.submeanAt {u : N.FlatPt → ℝ} {p : N.FlatPt} (hu : HarmonicAtPt u p) :
    SubmeanAt u p := by
  obtain ⟨ρ₀, hρ₀, hsub, hH, hmean⟩ := hu.exists_circleAverage_eq
  exact ⟨ρ₀, hρ₀, hsub, hH.continuousOn, fun ρ hρ => (hmean ρ hρ).ge⟩

theorem circleIntegrable_of_continuousOn_closedBall {f : ℂ → ℝ} {ζ₀ : ℂ} {ρ₀ ρ : ℝ}
    (hf : ContinuousOn f (closedBall ζ₀ ρ₀)) (hρ : ρ ∈ Ioo 0 ρ₀) : CircleIntegrable f ζ₀ ρ :=
  (hf.mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall hρ.2.le))).circleIntegrable
    hρ.1.le

theorem SubmeanAt.max {s t : N.FlatPt → ℝ} {p : N.FlatPt} (hs : SubmeanAt s p) (ht : SubmeanAt t p) :
    SubmeanAt (fun q => max (s q) (t q)) p := by
  obtain ⟨ρ₁, hρ₁, hs'⟩ := hs
  obtain ⟨ρ₂, hρ₂, ht'⟩ := ht
  have hs'' := SubmeanAt.mono (min_le_left ρ₁ ρ₂) hs'
  have ht'' := SubmeanAt.mono (min_le_right ρ₁ ρ₂) ht'
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, hs''.1, hs''.2.1.sup ht''.2.1, fun ρ hρ => ?_⟩
  have hIs := circleIntegrable_of_continuousOn_closedBall hs''.2.1 hρ
  have hIt := circleIntegrable_of_continuousOn_closedBall ht''.2.1 hρ
  have hIm := circleIntegrable_of_continuousOn_closedBall (hs''.2.1.sup ht''.2.1) hρ
  have h1 := Real.circleAverage_mono hIs hIm (fun z _ => le_max_left _ _)
  have h2 := Real.circleAverage_mono hIt hIm (fun z _ => le_max_right _ _)
  exact max_le ((hs''.2.2 ρ hρ).trans h1) ((ht''.2.2 ρ hρ).trans h2)

theorem SubmeanAt.sub_harmonic {s h : N.FlatPt → ℝ} {p : N.FlatPt} (hs : SubmeanAt s p)
    (hh : HarmonicAtPt h p) : SubmeanAt (s - h) p := by
  obtain ⟨ρ₁, hρ₁, hs'⟩ := hs
  obtain ⟨ρ₂, hρ₂, hsub₂, hH, hmean⟩ := hh.exists_circleAverage_eq
  have hs'' := SubmeanAt.mono (min_le_left ρ₁ ρ₂) hs'
  have hHc : ContinuousOn (h ∘ (chartAt ℂ p).symm) (closedBall (chartAt ℂ p p) (min ρ₁ ρ₂)) :=
    hH.continuousOn.mono (closedBall_subset_closedBall (min_le_right _ _))
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, hs''.1, hs''.2.1.sub hHc, fun ρ hρ => ?_⟩
  have hIs := circleIntegrable_of_continuousOn_closedBall hs''.2.1 hρ
  have hIh := circleIntegrable_of_continuousOn_closedBall hHc hρ
  have e : ((s - h) ∘ (chartAt ℂ p).symm) =
      fun z => (s ∘ (chartAt ℂ p).symm) z - (h ∘ (chartAt ℂ p).symm) z := rfl
  rw [e, Real.circleAverage_fun_sub hIs hIh, hmean ρ ⟨hρ.1, hρ.2.trans_le (min_le_right _ _)⟩]
  simp only [Pi.sub_apply]
  linarith [hs''.2.2 ρ hρ]

/-- At a point of `W` where a sub-mean function attains its maximum over `W`, it is constant nearby. -/
theorem SubmeanAt.eventually_eq_of_isMaxOn {s : N.FlatPt → ℝ} {W : Set N.FlatPt} {x : N.FlatPt}
    (hW : IsOpen W) (hx : x ∈ W) (hs : SubmeanAt s x) (hmax : ∀ y ∈ W, s y ≤ s x) :
    ∀ᶠ q in 𝓝 x, q ∈ W ∧ s q = s x := by
  set e := chartAt ℂ x
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨ρ₀, hρ₀, hsub, hcont, hmean⟩ := hs
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' (W ∩ e.source)) :=
    e.isOpen_inter_preimage_symm (hW.inter e.open_source)
  have hxO : e x ∈ e.target ∩ e.symm ⁻¹' (W ∩ e.source) := by
    refine ⟨e.map_source hxs, ?_⟩
    rw [Set.mem_preimage, e.left_inv hxs]
    exact ⟨hx, hxs⟩
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.isOpen_iff.1 hO (e x) hxO
  set ρ₂ := min ρ₀ ρ₁
  have hρ₂ : 0 < ρ₂ := lt_min hρ₀ hρ₁
  have hval : ∀ ζ ∈ ball (e x) ρ₂, s (e.symm ζ) = s x := by
    intro ζ hζ
    rcases eq_or_ne ζ (e x) with rfl | hne
    · rw [e.left_inv hxs]
    set ρ := dist ζ (e x)
    have hρpos : 0 < ρ := dist_pos.2 hne
    have hρlt : ρ < ρ₂ := hζ
    have hρI : ρ ∈ Ioo 0 ρ₀ := ⟨hρpos, hρlt.trans_le (min_le_left _ _)⟩
    have hsph : ∀ z ∈ sphere (e x) ρ, z ∈ ball (e x) ρ₁ := fun z hz => by
      rw [mem_sphere] at hz
      rw [mem_ball, hz]
      exact hρlt.trans_le (min_le_right _ _)
    have hEq := eqOn_of_le_of_le_circleAverage hρpos
      (hcont.mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall hρI.2.le)))
      (fun z hz => hmax _ (hball (hsph z hz)).2.1) (hmean ρ hρI)
    exact hEq (show ζ ∈ sphere (e x) ρ from mem_sphere.2 rfl)
  filter_upwards [e.open_source.mem_nhds hxs,
    (e.continuousAt hxs).eventually_mem (ball_mem_nhds _ hρ₂)] with q hqs hqb
  have hq1 : e.symm (e q) ∈ W ∩ e.source := (hball (ball_subset_ball (min_le_right _ _) hqb)).2
  rw [e.left_inv hqs] at hq1
  refine ⟨hq1.1, ?_⟩
  have := hval _ hqb
  rwa [e.left_inv hqs] at this

/-- **Maximum principle for sub-mean functions** on an open proper subset of the connected flat surface. -/
theorem exists_mem_frontier_isMaxOn_of_submean [PreconnectedSpace N.FlatPt] {s : N.FlatPt → ℝ}
    {W : Set N.FlatPt} (hW : IsOpen W) (hWu : W ≠ univ) (hWne : W.Nonempty)
    (hs : ∀ p ∈ W, SubmeanAt s p) (hc : ContinuousOn s (closure W)) :
    ∃ q ∈ frontier W, IsMaxOn s (closure W) q := by
  have hK : IsCompact (closure W) := isClosed_closure.isCompact
  obtain ⟨q₀, hq₀, hmax⟩ := hK.exists_isMaxOn (hWne.mono subset_closure) hc
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  set A := closure W ∩ s ⁻¹' {s q₀}
  have hAW : A ⊆ W := fun x hx => by
    by_contra hxW
    have hfr : x ∈ frontier W := by
      rw [frontier, Set.mem_diff, hW.interior_eq]
      exact ⟨hx.1, hxW⟩
    apply hcon x hfr
    rw [isMaxOn_iff]
    intro y hy
    rw [show s x = s q₀ from hx.2]
    exact hmax hy
  have hAclosed : IsClosed A := hc.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hAopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hxW := hAW hx
    have hxM : s x = s q₀ := hx.2
    have hle : ∀ y ∈ W, s y ≤ s x := fun y hy => by
      rw [hxM]
      exact hmax (subset_closure hy)
    filter_upwards [(hs x hxW).eventually_eq_of_isMaxOn hW hxW hle] with y hy
    exact ⟨subset_closure hy.1, by rw [Set.mem_preimage, Set.mem_singleton_iff, hy.2, hxM]⟩
  have hAne : A.Nonempty := ⟨q₀, hq₀, rfl⟩
  have hAuniv : A = univ := IsClopen.eq_univ ⟨hAclosed, hAopen⟩ hAne
  exact hWu (eq_univ_of_univ_subset (hAuniv ▸ hAW))

/-- **Comparison**: a sub-mean function below a harmonic one on the frontier stays below it. -/
theorem le_of_submean_of_harmonic [PreconnectedSpace N.FlatPt] {s h : N.FlatPt → ℝ}
    {W : Set N.FlatPt} (hW : IsOpen W) (hWu : W ≠ univ)
    (hs : ∀ p ∈ W, SubmeanAt s p) (hh : ∀ p ∈ W, HarmonicAtPt h p)
    (hsc : ContinuousOn s (closure W)) (hhc : ContinuousOn h (closure W))
    (hfr : ∀ q ∈ frontier W, s q ≤ h q) : ∀ x ∈ closure W, s x ≤ h x := by
  intro x hx
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · simp at hx
  obtain ⟨q, hq, hmax⟩ := exists_mem_frontier_isMaxOn_of_submean hW hWu hWne
    (fun p hp => (hs p hp).sub_harmonic (hh p hp)) (hsc.sub hhc)
  have h1 : (s - h) x ≤ (s - h) q := hmax hx
  have h2 := hfr q hq
  simp only [Pi.sub_apply] at h1
  linarith

/-! ## Locality, linear combinations, uniform limits -/

theorem HarmonicAtPt.add {u₁ u₂ : N.FlatPt → ℝ} {p : N.FlatPt} (h₁ : HarmonicAtPt u₁ p)
    (h₂ : HarmonicAtPt u₂ p) : HarmonicAtPt (u₁ + u₂) p :=
  InnerProductSpace.HarmonicAt.add h₁ h₂

theorem HarmonicAtPt.const_smul {u : N.FlatPt → ℝ} {p : N.FlatPt} (a : ℝ) (hu : HarmonicAtPt u p) :
    HarmonicAtPt (a • u) p :=
  InnerProductSpace.HarmonicAt.const_smul hu

theorem tendsto_chartAt_symm (p : N.FlatPt) :
    Tendsto (chartAt ℂ p).symm (𝓝 (chartAt ℂ p p)) (𝓝 p) := by
  have hps : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have := ((chartAt ℂ p).continuousAt_symm ((chartAt ℂ p).map_source hps)).tendsto
  rwa [(chartAt ℂ p).left_inv hps] at this

theorem HarmonicAtPt.congr_nhds {u₁ u₂ : N.FlatPt → ℝ} {p : N.FlatPt} (hu : HarmonicAtPt u₁ p)
    (h : u₁ =ᶠ[𝓝 p] u₂) : HarmonicAtPt u₂ p := by
  have h' : u₁ ∘ (chartAt ℂ p).symm =ᶠ[𝓝 (chartAt ℂ p p)] u₂ ∘ (chartAt ℂ p).symm :=
    (tendsto_chartAt_symm p).eventually (p := fun q => u₁ q = u₂ q) h
  exact (harmonicAt_congr_nhds h').1 hu

theorem SubmeanAt.congr_nhds {s t : N.FlatPt → ℝ} {p : N.FlatPt} (hs : SubmeanAt s p)
    (h : s =ᶠ[𝓝 p] t) : SubmeanAt t p := by
  set e := chartAt ℂ p
  obtain ⟨ρ₀, hρ₀, hsub, hcont, hmean⟩ := hs
  have h' : ∀ᶠ ζ in 𝓝 (e p), s (e.symm ζ) = t (e.symm ζ) := (tendsto_chartAt_symm p).eventually h
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.mem_nhds_iff.1 h'
  set ρ₂ := min ρ₀ (ρ₁ / 2)
  have hρ₂ : 0 < ρ₂ := lt_min hρ₀ (half_pos hρ₁)
  have hcb : closedBall (e p) ρ₂ ⊆ ball (e p) ρ₁ :=
    (closedBall_subset_closedBall (min_le_right _ _)).trans (closedBall_subset_ball (half_lt_self hρ₁))
  have heq : EqOn (s ∘ e.symm) (t ∘ e.symm) (closedBall (e p) ρ₂) := fun ζ hζ => hball (hcb hζ)
  refine ⟨ρ₂, hρ₂, (closedBall_subset_closedBall (min_le_left _ _)).trans hsub,
    (hcont.mono (closedBall_subset_closedBall (min_le_left _ _))).congr heq.symm, fun ρ hρ => ?_⟩
  have hρ' : ρ ∈ Ioo 0 ρ₀ := ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩
  have hsph : EqOn (s ∘ e.symm) (t ∘ e.symm) (sphere (e p) |ρ|) := fun ζ hζ => by
    rw [abs_of_pos hρ.1] at hζ
    exact heq ((sphere_subset_closedBall.trans (closedBall_subset_closedBall hρ.2.le)) hζ)
  rw [← h.eq_of_nhds, ← Real.circleAverage_congr_sphere hsph]
  exact hmean ρ hρ'

/-- A function above a sub-mean function, equal to it at `p` and continuous near `p`, is sub-mean at
`p` (the Poisson modification at the boundary circle). -/
theorem SubmeanAt.of_le {s t : N.FlatPt → ℝ} {p : N.FlatPt} {U : Set N.FlatPt} (hs : SubmeanAt s p)
    (hle : ∀ q, s q ≤ t q) (heq : t p = s p) (hU : U ∈ 𝓝 p) (hc : ContinuousOn t U) :
    SubmeanAt t p := by
  set e := chartAt ℂ p
  have hps : p ∈ e.source := mem_chart_source ℂ p
  obtain ⟨ρ₀, hρ₀, hsub, hcont, hmean⟩ := hs
  obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.1 hU
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' (V ∩ e.source)) :=
    e.isOpen_inter_preimage_symm (hVo.inter e.open_source)
  have hpO : e p ∈ e.target ∩ e.symm ⁻¹' (V ∩ e.source) := by
    refine ⟨e.map_source hps, ?_⟩
    rw [Set.mem_preimage, e.left_inv hps]
    exact ⟨hpV, hps⟩
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.isOpen_iff.1 hO (e p) hpO
  set ρ₂ := min ρ₀ (ρ₁ / 2)
  have hρ₂ : 0 < ρ₂ := lt_min hρ₀ (half_pos hρ₁)
  have hcb : closedBall (e p) ρ₂ ⊆ ball (e p) ρ₁ :=
    (closedBall_subset_closedBall (min_le_right _ _)).trans (closedBall_subset_ball (half_lt_self hρ₁))
  have htc : ContinuousOn (t ∘ e.symm) (closedBall (e p) ρ₂) :=
    hc.comp (e.continuousOn_symm.mono fun ζ hζ => (hball (hcb hζ)).1)
      fun ζ hζ => hVU (hball (hcb hζ)).2.1
  refine ⟨ρ₂, hρ₂, (closedBall_subset_closedBall (min_le_left _ _)).trans hsub, htc, fun ρ hρ => ?_⟩
  have hρ' : ρ ∈ Ioo 0 ρ₀ := ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩
  have hIs := circleIntegrable_of_continuousOn_closedBall hcont hρ'
  have hIt := circleIntegrable_of_continuousOn_closedBall htc hρ
  rw [heq]
  exact (hmean ρ hρ').trans (Real.circleAverage_mono hIs hIt fun z _ => hle _)

/-- Uniform limits of harmonic functions on an open set are harmonic. -/
theorem harmonicAtPt_of_tendstoUniformlyOn {u : ℕ → N.FlatPt → ℝ} {v : N.FlatPt → ℝ}
    {W : Set N.FlatPt} (hW : IsOpen W) (hu : ∀ n, ∀ p ∈ W, HarmonicAtPt (u n) p)
    (hlim : TendstoUniformlyOn u v atTop W) : ∀ p ∈ W, HarmonicAtPt v p := by
  intro p hp
  set e := N.vertexChart hF.out (N.nearVtx hF.out p)
  have hps : p ∈ e.source := mem_chartAt_source p
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' (W ∩ e.source)) :=
    e.isOpen_inter_preimage_symm (hW.inter e.open_source)
  have hpO : e p ∈ e.target ∩ e.symm ⁻¹' (W ∩ e.source) := by
    refine ⟨e.map_source hps, ?_⟩
    rw [Set.mem_preimage, e.left_inv hps]
    exact ⟨hp, hps⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO (e p) hpO
  have hr2 : 0 < r / 2 := half_pos hr
  have hcb : closedBall (e p) (r / 2) ⊆ ball (e p) r := closedBall_subset_ball (half_lt_self hr)
  have hharm : ∀ n, HarmonicContOnCl (u n ∘ e.symm) (ball (e p) (r / 2)) := fun n => by
    apply InnerProductSpace.HarmonicOnNhd.harmonicContOnCl
    rw [closure_ball (e p) hr2.ne']
    intro ζ hζ
    have hζ' := hball (hcb hζ)
    have := (harmonicAtPt_iff hζ'.2.2).1 (hu n _ hζ'.2.1)
    rwa [e.right_inv hζ'.1] at this
  have hlim' : TendstoUniformlyOn (fun n => u n ∘ e.symm) (v ∘ e.symm) atTop
      (closedBall (e p) (r / 2)) :=
    (hlim.comp e.symm).mono fun ζ hζ => (hball (hcb hζ)).2.1
  have hv := harmonicContOnCl_of_tendstoUniformlyOn hr2 hharm hlim'
  exact hv.harmonicOnNhd (e p) (mem_ball_self hr2)

end FixedSep
