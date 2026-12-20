import FixedSep.Harmonic

/-!
# The Dirichlet problem off a chart disc, by Perron's method (blueprint node C0.3)

G1 spec `notes/g1-specs/2026-10-18-fixedsep-perron.md` (APPROVE WITH FIXES; the fixes in its §7: a whole-disc margin
in the checker, two Lean controls in `FixedSep/PerronTests.lean`, corrections of the plan and of the pins). The
exterior problem that C0.4's dipole iterates: on the complement of a closed chart disc about a vertex, the harmonic
function with given continuous values on its circle.

* Chart discs for a partial homeomorphism to `ℂ` (`chartBall`, `chartClosedBall`, `chartSphere`, `chartExterior`),
  with their closures and frontiers in a Hausdorff space (`closure_chartExterior`, `frontier_chartExterior`).
* The Perron family `perronFamily W g` (continuous on `closure W`, sub-mean on `W`, at most `g` on the frontier) and
  its envelope `perron W g`, used only on `closure W`. The Poisson modification `poissonMod` (C0.1's `dirichletDisc`
  in a vertex chart disc) lies above a sub-mean function (`le_poissonMod`) and keeps the family
  (`poissonMod_mem_perronFamily`), so the envelope is harmonic on `W` (`perron_harmonicAtPt`) for open `W ≠ univ` of a
  preconnected surface and data continuous on the frontier.
* Barriers (`IsBarrier`) give the boundary values (`abs_perron_sub_le`, `perron_solves`); uniqueness is
  `dirichlet_unique`. At a vertex the barrier is explicit, `chartBarrier` (`isBarrier_chartBarrier`), so
  `dirichletExt v r g`, the envelope on the exterior of the chart disc of radius `r < (√3/2)^{coneExp v}`, solves the
  problem for continuous data (`dirichletExt_spec`, `eqOn_dirichletExt`), with the comparison, difference and
  constant-shift lemmas C0.4 uses (`dirichletExt_le`, `le_dirichletExt`, `dirichletExt_sub`, `dirichletExt_add_const`).
-/

set_option autoImplicit false

open Complex Metric Real Set Filter Topology InnerProductSpace

namespace FixedSep

open Net
open scoped Manifold

/-! ## Chart discs -/

section ChartDisc

variable {X : Type*} [TopologicalSpace X]

/-- The open chart disc: the points of the source whose chart value lies in `ball c ρ`. -/
def chartBall (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (ρ : ℝ) : Set X := e.source ∩ e ⁻¹' ball c ρ

/-- The closed chart disc: the image of `closedBall c ρ` under the inverse chart. -/
def chartClosedBall (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (ρ : ℝ) : Set X := e.symm '' closedBall c ρ

/-- The chart circle: the image of `sphere c ρ` under the inverse chart. -/
def chartSphere (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (ρ : ℝ) : Set X := e.symm '' sphere c ρ

/-- The complement of the closed chart disc. -/
def chartExterior (e : OpenPartialHomeomorph X ℂ) (c : ℂ) (ρ : ℝ) : Set X := (chartClosedBall e c ρ)ᶜ

variable {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {ρ : ℝ}

theorem isOpen_chartBall : IsOpen (chartBall e c ρ) := e.isOpen_inter_preimage isOpen_ball

theorem mem_chartClosedBall (hsub : closedBall c ρ ⊆ e.target) {x : X} :
    x ∈ chartClosedBall e c ρ ↔ x ∈ e.source ∧ e x ∈ closedBall c ρ := by
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨e.map_target (hsub hζ), by rw [e.right_inv (hsub hζ)]; exact hζ⟩
  · rintro ⟨hx, hζ⟩
    exact ⟨e x, hζ, e.left_inv hx⟩

theorem mem_chartSphere (hsub : closedBall c ρ ⊆ e.target) {x : X} :
    x ∈ chartSphere e c ρ ↔ x ∈ e.source ∧ e x ∈ sphere c ρ := by
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    have hζ' := hsub (sphere_subset_closedBall hζ)
    exact ⟨e.map_target hζ', by rw [e.right_inv hζ']; exact hζ⟩
  · rintro ⟨hx, hζ⟩
    exact ⟨e x, hζ, e.left_inv hx⟩

theorem chartBall_eq_image (hsub : closedBall c ρ ⊆ e.target) : chartBall e c ρ = e.symm '' ball c ρ := by
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    exact ⟨e x, hb, e.left_inv hx⟩
  · rintro ⟨ζ, hζ, rfl⟩
    have hζ' := hsub (ball_subset_closedBall hζ)
    exact ⟨e.map_target hζ', by rw [mem_preimage, e.right_inv hζ']; exact hζ⟩

theorem chartBall_subset_chartClosedBall (hsub : closedBall c ρ ⊆ e.target) :
    chartBall e c ρ ⊆ chartClosedBall e c ρ := fun _ hx =>
  (mem_chartClosedBall hsub).2 ⟨hx.1, ball_subset_closedBall hx.2⟩

theorem chartSphere_subset_chartClosedBall : chartSphere e c ρ ⊆ chartClosedBall e c ρ :=
  image_mono sphere_subset_closedBall

theorem isCompact_chartClosedBall (hsub : closedBall c ρ ⊆ e.target) :
    IsCompact (chartClosedBall e c ρ) :=
  (isCompact_closedBall c ρ).image_of_continuousOn (e.continuousOn_symm.mono hsub)

theorem isCompact_chartSphere (hsub : closedBall c ρ ⊆ e.target) : IsCompact (chartSphere e c ρ) :=
  (isCompact_sphere c ρ).image_of_continuousOn
    (e.continuousOn_symm.mono (sphere_subset_closedBall.trans hsub))

theorem isClosed_chartClosedBall [T2Space X] (hsub : closedBall c ρ ⊆ e.target) :
    IsClosed (chartClosedBall e c ρ) := (isCompact_chartClosedBall hsub).isClosed

theorem isOpen_chartExterior [T2Space X] (hsub : closedBall c ρ ⊆ e.target) :
    IsOpen (chartExterior e c ρ) := (isClosed_chartClosedBall hsub).isOpen_compl

theorem closure_chartBall [T2Space X] (hρ : 0 < ρ) (hsub : closedBall c ρ ⊆ e.target) :
    closure (chartBall e c ρ) = chartClosedBall e c ρ := by
  apply subset_antisymm
  · exact closure_minimal (chartBall_subset_chartClosedBall hsub) (isClosed_chartClosedBall hsub)
  · rw [chartBall_eq_image hsub, chartClosedBall, ← closure_ball c hρ.ne']
    exact ContinuousOn.image_closure (by rw [closure_ball c hρ.ne']; exact e.continuousOn_symm.mono hsub)

theorem frontier_chartBall [T2Space X] (hρ : 0 < ρ) (hsub : closedBall c ρ ⊆ e.target) :
    frontier (chartBall e c ρ) = chartSphere e c ρ := by
  rw [frontier, closure_chartBall hρ hsub, isOpen_chartBall.interior_eq]
  ext x
  rw [mem_diff, mem_chartClosedBall hsub, mem_chartSphere hsub, chartBall, mem_inter_iff, mem_preimage,
    mem_closedBall, mem_sphere, mem_ball]
  constructor
  · rintro ⟨⟨hx, hc⟩, hb⟩
    exact ⟨hx, le_antisymm hc (not_lt.1 fun h => hb ⟨hx, h⟩)⟩
  · rintro ⟨hx, hs⟩
    exact ⟨⟨hx, hs.le⟩, fun h => h.2.ne hs⟩

/-- Every point of the chart circle is a limit of points outside the closed chart disc. -/
theorem chartSphere_subset_closure_chartExterior (hρ : 0 < ρ) (hsub : closedBall c ρ ⊆ e.target) :
    chartSphere e c ρ ⊆ closure (chartExterior e c ρ) := by
  intro x hx
  obtain ⟨hxs, hζ⟩ := (mem_chartSphere hsub).1 hx
  have hζt : e x ∈ e.target := e.map_source hxs
  let γ : ℝ → ℂ := fun t => c + ((1 + t : ℝ) : ℂ) * (e x - c)
  have hγc : Continuous γ := by fun_prop
  have hγ0 : γ 0 = e x := by simp [γ]
  have hT : Tendsto (fun t => e.symm (γ t)) (𝓝[>] 0) (𝓝 x) := by
    have h1 : Tendsto γ (𝓝 0) (𝓝 (e x)) := hγ0 ▸ hγc.tendsto 0
    have h2 := (e.continuousAt_symm hζt).tendsto.comp h1
    rw [e.left_inv hxs] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have htar : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ e.target :=
    hγc.continuousAt.preimage_mem_nhds (hγ0 ▸ e.open_target.mem_nhds hζt)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), e.symm (γ t) ∈ chartExterior e c ρ := by
    filter_upwards [nhdsWithin_le_nhds htar, self_mem_nhdsWithin] with t ht htpos
    intro hmem
    rw [mem_chartClosedBall hsub, e.right_inv ht, mem_closedBall, dist_eq_norm] at hmem
    have hn : ‖γ t - c‖ = (1 + t) * ρ := by
      have : γ t - c = ((1 + t : ℝ) : ℂ) * (e x - c) := by simp [γ]
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [mem_Ioi.1 htpos]),
        ← dist_eq_norm, mem_sphere.1 hζ]
    rw [hn] at hmem
    nlinarith [mem_Ioi.1 htpos]
  exact mem_closure_of_tendsto hT hev

theorem closure_chartExterior [T2Space X] (hρ : 0 < ρ) (hsub : closedBall c ρ ⊆ e.target) :
    closure (chartExterior e c ρ) = (chartBall e c ρ)ᶜ := by
  apply subset_antisymm
  · exact closure_minimal (compl_subset_compl.2 (chartBall_subset_chartClosedBall hsub))
      isOpen_chartBall.isClosed_compl
  · intro x hx
    by_cases hK : x ∈ chartClosedBall e c ρ
    · apply chartSphere_subset_closure_chartExterior hρ hsub
      rw [← frontier_chartBall hρ hsub, frontier, closure_chartBall hρ hsub, isOpen_chartBall.interior_eq]
      exact ⟨hK, hx⟩
    · exact subset_closure hK

theorem frontier_chartExterior [T2Space X] (hρ : 0 < ρ) (hsub : closedBall c ρ ⊆ e.target) :
    frontier (chartExterior e c ρ) = chartSphere e c ρ := by
  rw [frontier, closure_chartExterior hρ hsub, (isOpen_chartExterior hsub).interior_eq,
    ← frontier_chartBall hρ hsub, frontier, closure_chartBall hρ hsub, isOpen_chartBall.interior_eq,
    chartExterior]
  ext x
  simp only [mem_diff, mem_compl_iff, not_not]
  tauto

theorem frontier_chartClosedBall [T2Space X] (hρ : 0 < ρ) (hsub : closedBall c ρ ⊆ e.target) :
    frontier (chartClosedBall e c ρ) = chartSphere e c ρ := by
  rw [← frontier_compl]
  exact frontier_chartExterior hρ hsub

theorem chartBall_ne_univ (hρ : 0 < ρ) (hsub : closedBall c ρ ⊆ e.target) : chartBall e c ρ ≠ univ := by
  intro h
  have hz : c + (ρ : ℂ) ∈ sphere c ρ := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hzt := hsub (sphere_subset_closedBall hz)
  have hmem : e.symm (c + (ρ : ℂ)) ∈ chartBall e c ρ := h ▸ mem_univ _
  have h2 := hmem.2
  rw [mem_preimage, e.right_inv hzt] at h2
  exact (ne_of_lt (mem_ball.1 h2)) (mem_sphere.1 hz)

end ChartDisc

/-! ## More on sub-mean-value functions -/

variable {N : Net} [hF : Fact N.IsTriSurface]

theorem SubmeanAt.add {s t : N.FlatPt → ℝ} {p : N.FlatPt} (hs : SubmeanAt s p) (ht : SubmeanAt t p) :
    SubmeanAt (s + t) p := by
  obtain ⟨ρ₁, hρ₁, hs'⟩ := hs
  obtain ⟨ρ₂, hρ₂, ht'⟩ := ht
  have hs'' := SubmeanAt.mono (min_le_left ρ₁ ρ₂) hs'
  have ht'' := SubmeanAt.mono (min_le_right ρ₁ ρ₂) ht'
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, hs''.1, hs''.2.1.add ht''.2.1, fun ρ hρ => ?_⟩
  have hIs := circleIntegrable_of_continuousOn_closedBall hs''.2.1 hρ
  have hIt := circleIntegrable_of_continuousOn_closedBall ht''.2.1 hρ
  have e : ((s + t) ∘ (chartAt ℂ p).symm) =
      fun z => (s ∘ (chartAt ℂ p).symm) z + (t ∘ (chartAt ℂ p).symm) z := rfl
  rw [e, Real.circleAverage_fun_add hIs hIt]
  simp only [Pi.add_apply]
  linarith [hs''.2.2 ρ hρ, ht''.2.2 ρ hρ]

theorem SubmeanAt.const_smul {s : N.FlatPt → ℝ} {p : N.FlatPt} {a : ℝ} (ha : 0 ≤ a) (hs : SubmeanAt s p) :
    SubmeanAt (a • s) p := by
  obtain ⟨ρ₀, hρ₀, hsub, hc, hmean⟩ := hs
  refine ⟨ρ₀, hρ₀, hsub, hc.const_smul a, fun ρ hρ => ?_⟩
  have e : ((a • s) ∘ (chartAt ℂ p).symm) = a • (s ∘ (chartAt ℂ p).symm) := rfl
  rw [e, Real.circleAverage_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hmean ρ hρ) ha

theorem SubmeanAt.add_const {s : N.FlatPt → ℝ} {p : N.FlatPt} (hs : SubmeanAt s p) (a : ℝ) :
    SubmeanAt (fun q => s q + a) p :=
  hs.add (harmonicAtPt_const a p).submeanAt

/-! ## The Poisson modification in a chart disc -/

section PoissonMod

variable {w : Fin N.V} {c : ℂ} {ρ : ℝ}

open Classical in
/-- The Poisson modification of `s` in the chart disc `ball c ρ` of the vertex chart at `w`: the Poisson
integral of `s ∘ (vertexChart w).symm` over the circle inside the disc, `s` elsewhere. -/
noncomputable def poissonMod (w : Fin N.V) (c : ℂ) (ρ : ℝ) (s : N.FlatPt → ℝ) (x : N.FlatPt) : ℝ :=
  if x ∈ chartBall (N.vertexChart hF.out w) c ρ then
    dirichletDisc c ρ (s ∘ (N.vertexChart hF.out w).symm) (N.vertexChart hF.out w x)
  else s x

theorem poissonMod_of_not_mem {s : N.FlatPt → ℝ} {x : N.FlatPt}
    (hx : x ∉ chartBall (N.vertexChart hF.out w) c ρ) : poissonMod w c ρ s x = s x := by
  simp [poissonMod, hx]

theorem poissonMod_of_mem {s : N.FlatPt → ℝ} {x : N.FlatPt}
    (hx : x ∈ chartBall (N.vertexChart hF.out w) c ρ) :
    poissonMod w c ρ s x =
      poissonInt c ρ (s ∘ (N.vertexChart hF.out w).symm) (N.vertexChart hF.out w x) := by
  simp only [poissonMod, if_pos hx]
  exact dirichletDisc_of_mem_ball hx.2

theorem continuousOn_comp_symm_sphere (hsub : closedBall c ρ ⊆ (N.vertexChart hF.out w).target)
    {s : N.FlatPt → ℝ} (hs : ContinuousOn s (chartSphere (N.vertexChart hF.out w) c ρ)) :
    ContinuousOn (s ∘ (N.vertexChart hF.out w).symm) (sphere c ρ) :=
  hs.comp ((N.vertexChart hF.out w).continuousOn_symm.mono (sphere_subset_closedBall.trans hsub))
    (mapsTo_image _ _)

theorem harmonicAtPt_poissonMod (hρ : 0 < ρ) (hsub : closedBall c ρ ⊆ (N.vertexChart hF.out w).target)
    {s : N.FlatPt → ℝ} (hs : ContinuousOn s (chartSphere (N.vertexChart hF.out w) c ρ)) {x : N.FlatPt}
    (hx : x ∈ chartBall (N.vertexChart hF.out w) c ρ) : HarmonicAtPt (poissonMod w c ρ s) x := by
  set e := N.vertexChart hF.out w
  rw [harmonicAtPt_iff hx.1]
  have hH := harmonicOnNhd_poissonInt hρ (continuousOn_comp_symm_sphere hsub hs) (e x) hx.2
  refine (harmonicAt_congr_nhds ?_).1 hH
  filter_upwards [isOpen_ball.mem_nhds hx.2] with ζ hζ
  have hζt : ζ ∈ e.target := hsub (ball_subset_closedBall hζ)
  have hmem : e.symm ζ ∈ chartBall e c ρ :=
    ⟨e.map_target hζt, by rw [mem_preimage, e.right_inv hζt]; exact hζ⟩
  simp only [Function.comp_apply]
  rw [poissonMod_of_mem hmem, e.right_inv hζt]

theorem continuousOn_poissonMod (hρ : 0 < ρ) (hsub : closedBall c ρ ⊆ (N.vertexChart hF.out w).target)
    {s : N.FlatPt → ℝ} {A : Set N.FlatPt} (hs : ContinuousOn s A)
    (hA : chartClosedBall (N.vertexChart hF.out w) c ρ ⊆ A) : ContinuousOn (poissonMod w c ρ s) A := by
  classical
  set e := N.vertexChart hF.out w
  have hsph : ContinuousOn s (chartSphere e c ρ) := hs.mono (chartSphere_subset_chartClosedBall.trans hA)
  have hD := dirichletDisc_spec hρ (continuousOn_comp_symm_sphere hsub hsph)
  have hDc : ContinuousOn (dirichletDisc c ρ (s ∘ e.symm)) (closedBall c ρ) := by
    have h := hD.1.continuousOn
    rwa [closure_ball c hρ.ne'] at h
  have hf : ContinuousOn (fun x => dirichletDisc c ρ (s ∘ e.symm) (e x)) (chartClosedBall e c ρ) := by
    refine hDc.comp (e.continuousOn.mono ?_) ?_
    · intro x hx; exact ((mem_chartClosedBall hsub).1 hx).1
    · intro x hx; exact ((mem_chartClosedBall hsub).1 hx).2
  unfold poissonMod
  apply ContinuousOn.if
  · rintro x ⟨-, hx⟩
    rw [setOf_mem_eq, frontier_chartBall hρ hsub] at hx
    obtain ⟨hxs, hxsph⟩ := (mem_chartSphere hsub).1 hx
    rw [dirichletDisc_of_not_mem_ball (fun hb => (ne_of_lt (mem_ball.1 hb)) (mem_sphere.1 hxsph))]
    exact congrArg s (e.left_inv hxs)
  · rw [setOf_mem_eq, closure_chartBall hρ hsub]
    exact hf.mono inter_subset_right
  · exact hs.mono inter_subset_left

theorem poissonMod_mono (hsub : closedBall c ρ ⊆ (N.vertexChart hF.out w).target) {s₁ s₂ : N.FlatPt → ℝ}
    (hs₁ : ContinuousOn s₁ (chartSphere (N.vertexChart hF.out w) c ρ))
    (hs₂ : ContinuousOn s₂ (chartSphere (N.vertexChart hF.out w) c ρ)) (h : ∀ x, s₁ x ≤ s₂ x)
    (x : N.FlatPt) : poissonMod w c ρ s₁ x ≤ poissonMod w c ρ s₂ x := by
  by_cases hx : x ∈ chartBall (N.vertexChart hF.out w) c ρ
  · rw [poissonMod_of_mem hx, poissonMod_of_mem hx]
    exact poissonInt_mono hx.2 (continuousOn_comp_symm_sphere hsub hs₁)
      (continuousOn_comp_symm_sphere hsub hs₂) (fun z _ => h _)
  · rw [poissonMod_of_not_mem hx, poissonMod_of_not_mem hx]
    exact h x

/-- A function with the sub-mean-value property in a chart disc lies below its Poisson modification. -/
theorem le_poissonMod [PreconnectedSpace N.FlatPt] (hρ : 0 < ρ)
    (hsub : closedBall c ρ ⊆ (N.vertexChart hF.out w).target) {s : N.FlatPt → ℝ}
    (hsm : ∀ x ∈ chartBall (N.vertexChart hF.out w) c ρ, SubmeanAt s x)
    (hsc : ContinuousOn s (chartClosedBall (N.vertexChart hF.out w) c ρ)) (x : N.FlatPt) :
    s x ≤ poissonMod w c ρ s x := by
  by_cases hx : x ∈ chartBall (N.vertexChart hF.out w) c ρ
  · have hsph := hsc.mono chartSphere_subset_chartClosedBall
    refine le_of_submean_of_harmonic isOpen_chartBall (chartBall_ne_univ hρ hsub) hsm
      (fun p hp => harmonicAtPt_poissonMod hρ hsub hsph hp) ?_ ?_ ?_ x (subset_closure hx)
    · rw [closure_chartBall hρ hsub]; exact hsc
    · rw [closure_chartBall hρ hsub]; exact continuousOn_poissonMod hρ hsub hsc subset_rfl
    · intro q hq
      rw [frontier_chartBall hρ hsub] at hq
      have hq' : q ∉ chartBall (N.vertexChart hF.out w) c ρ := fun hb =>
        (ne_of_lt (mem_ball.1 hb.2)) (mem_sphere.1 ((mem_chartSphere hsub).1 hq).2)
      rw [poissonMod_of_not_mem hq']
  · rw [poissonMod_of_not_mem hx]

end PoissonMod

/-! ## The Perron family and its envelope -/

/-- The Perron family of `g` on `W`: functions continuous on `closure W`, with the sub-mean-value property at
every point of `W`, and at most `g` on `frontier W`. -/
def perronFamily (W : Set N.FlatPt) (g : N.FlatPt → ℝ) : Set (N.FlatPt → ℝ) :=
  {s | ContinuousOn s (closure W) ∧ (∀ x ∈ W, SubmeanAt s x) ∧ ∀ x ∈ frontier W, s x ≤ g x}

/-- The Perron envelope: the pointwise supremum of the Perron family. -/
noncomputable def perron (W : Set N.FlatPt) (g : N.FlatPt → ℝ) (x : N.FlatPt) : ℝ :=
  ⨆ s : perronFamily W g, (s : N.FlatPt → ℝ) x

section Family

variable {W : Set N.FlatPt} {g : N.FlatPt → ℝ}

theorem max_mem_perronFamily {s t : N.FlatPt → ℝ} (hs : s ∈ perronFamily W g) (ht : t ∈ perronFamily W g) :
    (fun x => max (s x) (t x)) ∈ perronFamily W g :=
  ⟨ContinuousOn.sup hs.1 ht.1, fun x hx => (hs.2.1 x hx).max (ht.2.1 x hx),
    fun x hx => max_le (hs.2.2 x hx) (ht.2.2 x hx)⟩

theorem const_mem_perronFamily {m : ℝ} (hm : ∀ x ∈ frontier W, m ≤ g x) :
    (fun _ => m) ∈ perronFamily W g :=
  ⟨continuousOn_const, fun x _ => (harmonicAtPt_const m x).submeanAt, hm⟩

/-- Members of the Perron family are bounded by any bound for `g` on the frontier. -/
theorem le_of_mem_perronFamily [PreconnectedSpace N.FlatPt] (hW : IsOpen W) (hWu : W ≠ univ) {M : ℝ}
    (hM : ∀ x ∈ frontier W, g x ≤ M) {s : N.FlatPt → ℝ} (hs : s ∈ perronFamily W g) :
    ∀ x ∈ closure W, s x ≤ M :=
  le_of_submean_of_harmonic hW hWu hs.2.1 (fun p _ => harmonicAtPt_const M p) hs.1 continuousOn_const
    (fun q hq => (hs.2.2 q hq).trans (hM q hq))

omit hF in
theorem exists_bounds (hg : ContinuousOn g (frontier W)) :
    ∃ m M : ℝ, (∀ x ∈ frontier W, m ≤ g x) ∧ ∀ x ∈ frontier W, g x ≤ M := by
  have hK : IsCompact (frontier W) := isClosed_frontier.isCompact
  obtain ⟨M, hM⟩ := hK.bddAbove_image hg
  obtain ⟨m, hm⟩ := hK.bddBelow_image hg
  exact ⟨m, M, fun x hx => hm (mem_image_of_mem g hx), fun x hx => hM (mem_image_of_mem g hx)⟩

theorem perronFamily_nonempty (hg : ContinuousOn g (frontier W)) : (perronFamily W g).Nonempty := by
  obtain ⟨m, M, hm, -⟩ := exists_bounds hg
  exact ⟨_, const_mem_perronFamily hm⟩

theorem bddAbove_perron [PreconnectedSpace N.FlatPt] (hW : IsOpen W) (hWu : W ≠ univ)
    (hg : ContinuousOn g (frontier W)) {x : N.FlatPt} (hx : x ∈ closure W) :
    BddAbove (range fun s : perronFamily W g => (s : N.FlatPt → ℝ) x) := by
  obtain ⟨m, M, -, hM⟩ := exists_bounds hg
  exact ⟨M, by rintro _ ⟨s, rfl⟩; exact le_of_mem_perronFamily hW hWu hM s.2 x hx⟩

theorem le_perron [PreconnectedSpace N.FlatPt] (hW : IsOpen W) (hWu : W ≠ univ)
    (hg : ContinuousOn g (frontier W)) {s : N.FlatPt → ℝ} (hs : s ∈ perronFamily W g) {x : N.FlatPt}
    (hx : x ∈ closure W) : s x ≤ perron W g x :=
  le_ciSup (f := fun s : perronFamily W g => (s : N.FlatPt → ℝ) x) (bddAbove_perron hW hWu hg hx) ⟨s, hs⟩

theorem perron_le (hg : ContinuousOn g (frontier W)) {x : N.FlatPt} {B : ℝ}
    (h : ∀ s ∈ perronFamily W g, s x ≤ B) : perron W g x ≤ B :=
  haveI := (perronFamily_nonempty hg).to_subtype
  ciSup_le fun s => h s s.2

/-- The Poisson modification in a chart disc whose closure lies in `W` preserves the Perron family. -/
theorem poissonMod_mem_perronFamily [PreconnectedSpace N.FlatPt] {w : Fin N.V} {c : ℂ} {ρ : ℝ}
    (hW : IsOpen W) (hρ : 0 < ρ) (hsub : closedBall c ρ ⊆ (N.vertexChart hF.out w).target)
    (hKW : chartClosedBall (N.vertexChart hF.out w) c ρ ⊆ W) {s : N.FlatPt → ℝ}
    (hs : s ∈ perronFamily W g) : poissonMod w c ρ s ∈ perronFamily W g := by
  obtain ⟨hsc, hsm, hsg⟩ := hs
  have hBW : chartBall (N.vertexChart hF.out w) c ρ ⊆ W :=
    (chartBall_subset_chartClosedBall hsub).trans hKW
  have hcl : chartClosedBall (N.vertexChart hF.out w) c ρ ⊆ closure W := hKW.trans subset_closure
  have hcont := continuousOn_poissonMod hρ hsub hsc hcl
  have hle := le_poissonMod hρ hsub (fun x hx => hsm x (hBW hx)) (hsc.mono hcl)
  refine ⟨hcont, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxB : x ∈ chartBall (N.vertexChart hF.out w) c ρ
    · exact (harmonicAtPt_poissonMod hρ hsub
        (hsc.mono (chartSphere_subset_chartClosedBall.trans hcl)) hxB).submeanAt
    · exact (hsm x hx).of_le hle (poissonMod_of_not_mem hxB) (hW.mem_nhds hx) (hcont.mono subset_closure)
  · have hxW : x ∉ W := (hW.frontier_eq ▸ hx).2
    rw [poissonMod_of_not_mem (fun hb => hxW (hBW hb))]
    exact hsg x hx

end Family

/-! ## Running maxima -/

/-- The running maximum of a sequence of functions. -/
def runMax {α : Type*} (f : ℕ → α → ℝ) : ℕ → α → ℝ
  | 0 => f 0
  | n + 1 => fun x => max (runMax f n x) (f (n + 1) x)

theorem le_runMax_self {α : Type*} (f : ℕ → α → ℝ) (n : ℕ) (x : α) : f n x ≤ runMax f n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

theorem runMax_mono {α : Type*} (f : ℕ → α → ℝ) (x : α) : Monotone fun n => runMax f n x :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

theorem runMax_mem_perronFamily {W : Set N.FlatPt} {g : N.FlatPt → ℝ} {f : ℕ → N.FlatPt → ℝ}
    (hf : ∀ k, f k ∈ perronFamily W g) (n : ℕ) : runMax f n ∈ perronFamily W g := by
  induction n with
  | zero => exact hf 0
  | succ n ih => exact max_mem_perronFamily ih (hf (n + 1))

/-! ## Harmonicity of the envelope -/

/-- **The approximating sequences.** For a chart disc with closure in `W`, a point `y ∈ W` and a sequence `a`
in the Perron family: an increasing sequence in the family, harmonic in the disc, above `a`, and converging to
the envelope at `y`. -/
theorem exists_perron_seq [PreconnectedSpace N.FlatPt] {W : Set N.FlatPt} {g : N.FlatPt → ℝ}
    (hW : IsOpen W) (hWu : W ≠ univ) (hg : ContinuousOn g (frontier W)) {w : Fin N.V} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hsub : closedBall c ρ ⊆ (N.vertexChart hF.out w).target)
    (hKW : chartClosedBall (N.vertexChart hF.out w) c ρ ⊆ W) {y : N.FlatPt} (hy : y ∈ W)
    {a : ℕ → N.FlatPt → ℝ} (ha : ∀ n, a n ∈ perronFamily W g) :
    ∃ b : ℕ → N.FlatPt → ℝ, (∀ n, b n ∈ perronFamily W g) ∧
      (∀ n, ∀ x ∈ chartBall (N.vertexChart hF.out w) c ρ, HarmonicAtPt (b n) x) ∧
      (∀ x, Monotone fun n => b n x) ∧ (∀ n x, a n x ≤ b n x) ∧
      Tendsto (fun n => b n y) atTop (𝓝 (perron W g y)) := by
  haveI := (perronFamily_nonempty hg).to_subtype
  have ht : ∀ n : ℕ, ∃ t ∈ perronFamily W g, perron W g y - 1 / ((n : ℝ) + 1) < t y := by
    intro n
    have hlt : perron W g y - 1 / ((n : ℝ) + 1) < perron W g y := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨⟨t, htS⟩, ht⟩ := exists_lt_of_lt_ciSup hlt
    exact ⟨t, htS, ht⟩
  choose t htS hty using ht
  set f : ℕ → N.FlatPt → ℝ := fun k x => max (a k x) (t k x) with hf
  have hfS : ∀ k, f k ∈ perronFamily W g := fun k => max_mem_perronFamily (ha k) (htS k)
  have hrS := runMax_mem_perronFamily hfS
  have hcl : chartClosedBall (N.vertexChart hF.out w) c ρ ⊆ closure W := hKW.trans subset_closure
  have hBW : chartBall (N.vertexChart hF.out w) c ρ ⊆ W :=
    (chartBall_subset_chartClosedBall hsub).trans hKW
  have hsph : ∀ n, ContinuousOn (runMax f n) (chartSphere (N.vertexChart hF.out w) c ρ) := fun n =>
    (hrS n).1.mono (chartSphere_subset_chartClosedBall.trans hcl)
  have hle : ∀ n x, runMax f n x ≤ poissonMod w c ρ (runMax f n) x := fun n =>
    le_poissonMod hρ hsub (fun x hx => (hrS n).2.1 x (hBW hx)) ((hrS n).1.mono hcl)
  have hbS : ∀ n, poissonMod w c ρ (runMax f n) ∈ perronFamily W g := fun n =>
    poissonMod_mem_perronFamily hW hρ hsub hKW (hrS n)
  refine ⟨fun n => poissonMod w c ρ (runMax f n), hbS,
    fun n x hx => harmonicAtPt_poissonMod hρ hsub (hsph n) hx, fun x => ?_, fun n x => ?_, ?_⟩
  · exact monotone_nat_of_le_succ fun n => poissonMod_mono hsub (hsph n) (hsph (n + 1))
      (fun z => runMax_mono f z (Nat.le_succ n)) x
  · exact ((le_max_left _ _).trans (le_runMax_self f n x)).trans (hle n x)
  · have hup : ∀ n, poissonMod w c ρ (runMax f n) y ≤ perron W g y := fun n =>
      le_perron hW hWu hg (hbS n) (subset_closure hy)
    have hlow : ∀ n : ℕ, perron W g y - 1 / ((n : ℝ) + 1) ≤ poissonMod w c ρ (runMax f n) y := fun n =>
      ((hty n).le.trans (le_max_right _ _)).trans ((le_runMax_self f n y).trans (hle n y))
    have hlim : Tendsto (fun n : ℕ => perron W g y - 1 / ((n : ℝ) + 1)) atTop (𝓝 (perron W g y)) := by
      have h2 := (tendsto_const_nhds (x := perron W g y) (f := (atTop : Filter ℕ))).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at h2
      exact h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow hup

/-- **Perron's theorem.** The envelope of the Perron family is harmonic in `W`. -/
theorem perron_harmonicAtPt [PreconnectedSpace N.FlatPt] {W : Set N.FlatPt} {g : N.FlatPt → ℝ}
    (hW : IsOpen W) (hWu : W ≠ univ) (hg : ContinuousOn g (frontier W)) {x₀ : N.FlatPt} (hx₀ : x₀ ∈ W) :
    HarmonicAtPt (perron W g) x₀ := by
  set e := N.vertexChart hF.out (N.nearVtx hF.out x₀)
  have hx₀s : x₀ ∈ e.source := mem_chartAt_source x₀
  -- a chart disc about `x₀` with closure in `W`
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' (W ∩ e.source)) :=
    e.isOpen_inter_preimage_symm (hW.inter e.open_source)
  have hx₀O : e x₀ ∈ e.target ∩ e.symm ⁻¹' (W ∩ e.source) :=
    ⟨e.map_source hx₀s, by rw [mem_preimage, e.left_inv hx₀s]; exact ⟨hx₀, hx₀s⟩⟩
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO (e x₀) hx₀O
  have hρ : 0 < ε / 2 := half_pos hε
  have hcb : closedBall (e x₀) (ε / 2) ⊆ e.target ∩ e.symm ⁻¹' (W ∩ e.source) :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεO
  have hsub : closedBall (e x₀) (ε / 2) ⊆ e.target := fun z hz => (hcb hz).1
  have hKW : chartClosedBall e (e x₀) (ε / 2) ⊆ W := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact (hcb hζ).2.1
  have hx₀U : x₀ ∈ chartBall e (e x₀) (ε / 2) := ⟨hx₀s, mem_ball_self hρ⟩
  have hUW : chartBall e (e x₀) (ε / 2) ⊆ W := (chartBall_subset_chartClosedBall hsub).trans hKW
  obtain ⟨m, M, hm, hM⟩ := exists_bounds hg
  have hbdd : ∀ b : ℕ → N.FlatPt → ℝ, (∀ n, b n ∈ perronFamily W g) → ∀ z ∈ closure W,
      BddAbove (range fun n => b n z) := fun b hb z hz =>
    ⟨M, by rintro _ ⟨n, rfl⟩; exact le_of_mem_perronFamily hW hWu hM (hb n) z hz⟩
  -- the limit of an approximating sequence is harmonic in the disc and below the envelope
  have hlimit : ∀ b : ℕ → N.FlatPt → ℝ, (∀ n, b n ∈ perronFamily W g) →
      (∀ n, ∀ x ∈ chartBall e (e x₀) (ε / 2), HarmonicAtPt (b n) x) → (∀ x, Monotone fun n => b n x) →
      (∀ z ∈ chartBall e (e x₀) (ε / 2),
        Tendsto (fun n => b n z) atTop (𝓝 (⨆ n, b n z))) ∧
      (∀ z ∈ chartBall e (e x₀) (ε / 2), HarmonicAtPt (fun z => ⨆ n, b n z) z) ∧
      ∀ z ∈ chartBall e (e x₀) (ε / 2), (⨆ n, b n z) ≤ perron W g z := by
    intro b hbS hbH hbmono
    have hlim : ∀ z ∈ chartBall e (e x₀) (ε / 2), Tendsto (fun n => b n z) atTop (𝓝 (⨆ n, b n z)) :=
      fun z hz => tendsto_atTop_ciSup (hbmono z) (hbdd b hbS z (subset_closure (hUW hz)))
    exact ⟨hlim, harmonicAtPt_of_monotone isOpen_chartBall hbH (fun z _ => hbmono z) hlim,
      fun z hz => ciSup_le fun n => le_perron hW hWu hg (hbS n) (subset_closure (hUW hz))⟩
  obtain ⟨b, hbS, hbH, hbmono, -, hblim⟩ :=
    exists_perron_seq hW hWu hg hρ hsub hKW hx₀ (fun _ => const_mem_perronFamily hm)
  obtain ⟨hVlim, hVH, hVle⟩ := hlimit b hbS hbH hbmono
  have hVx₀ : (⨆ n, b n x₀) = perron W g x₀ := tendsto_nhds_unique (hVlim x₀ hx₀U) hblim
  have hEq : ∀ z ∈ chartBall e (e x₀) (ε / 2), perron W g z = ⨆ n, b n z := by
    intro z hz
    obtain ⟨b', hb'S, hb'H, hb'mono, hbb', hb'lim⟩ :=
      exists_perron_seq hW hWu hg hρ hsub hKW (hUW hz) hbS
    obtain ⟨hV'lim, hV'H, hV'le⟩ := hlimit b' hb'S hb'H hb'mono
    have hVV' : ∀ z ∈ chartBall e (e x₀) (ε / 2), (⨆ n, b n z) ≤ ⨆ n, b' n z := fun z hz =>
      le_of_tendsto_of_tendsto' (hVlim z hz) (hV'lim z hz) (fun n => hbb' n z)
    have hV'z : (⨆ n, b' n z) = perron W g z := tendsto_nhds_unique (hV'lim z hz) hb'lim
    have h0 : (⨆ n, b n x₀) - ⨆ n, b' n x₀ = 0 := by
      have h1 := hVV' x₀ hx₀U
      have h2 := hV'le x₀ hx₀U
      linarith
    -- strong maximum principle for the difference, in the chart
    set u : ℂ → ℝ := fun ζ => (⨆ n, b n (e.symm ζ)) - ⨆ n, b' n (e.symm ζ) with hu
    have hmemU : ∀ ζ ∈ ball (e x₀) (ε / 2), e.symm ζ ∈ chartBall e (e x₀) (ε / 2) := fun ζ hζ =>
      ⟨e.map_target (hsub (ball_subset_closedBall hζ)), by
        rw [mem_preimage, e.right_inv (hsub (ball_subset_closedBall hζ))]; exact hζ⟩
    have hmax : EqOn u (Function.const ℂ (u (e x₀))) (ball (e x₀) (ε / 2)) := by
      apply eqOn_of_isPreconnected_of_isMaxOn (convex_ball _ _).isPreconnected isOpen_ball
      · intro ζ hζ
        have hζt : ζ ∈ e.target := hsub (ball_subset_closedBall hζ)
        have hH := (harmonicAtPt_iff (e.map_target hζt)).1
          ((hVH _ (hmemU ζ hζ)).sub (hV'H _ (hmemU ζ hζ)))
        rw [e.right_inv hζt] at hH
        exact hH
      · exact mem_ball_self hρ
      · refine isMaxOn_iff.2 fun ζ hζ => ?_
        have hux : u (e x₀) = 0 := by simp only [hu, e.left_inv hx₀s]; exact h0
        rw [hux]
        have := hVV' _ (hmemU ζ hζ)
        simp only [hu]
        linarith
    have hz' := hmax hz.2
    simp only [hu, Function.const_apply, e.left_inv hz.1, e.left_inv hx₀s] at hz'
    linarith
  refine (hVH x₀ hx₀U).congr_nhds ?_
  filter_upwards [isOpen_chartBall.mem_nhds hx₀U] with z hz
  exact (hEq z hz).symm

/-! ## Barriers and boundary values -/

/-- A barrier for `W` at `x₁`: continuous on `closure W`, with `-β` sub-mean at every point of `W`, zero at
`x₁` and positive at the other points of `frontier W`. -/
def IsBarrier (W : Set N.FlatPt) (x₁ : N.FlatPt) (β : N.FlatPt → ℝ) : Prop :=
  ContinuousOn β (closure W) ∧ (∀ x ∈ W, SubmeanAt (-β) x) ∧ β x₁ = 0 ∧
    ∀ x ∈ frontier W, x ≠ x₁ → 0 < β x

/-- **The barrier estimate.** -/
theorem abs_perron_sub_le [PreconnectedSpace N.FlatPt] {W : Set N.FlatPt} {g : N.FlatPt → ℝ}
    (hW : IsOpen W) (hWu : W ≠ univ) (hg : ContinuousOn g (frontier W)) {x₁ : N.FlatPt}
    (hx₁ : x₁ ∈ frontier W) {β : N.FlatPt → ℝ} (hβ : IsBarrier W x₁ β) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ closure W, |perron W g x - g x₁| ≤ ε + K * β x := by
  obtain ⟨hβc, hβs, hβ0, hβpos⟩ := hβ
  obtain ⟨m, M, hm, hM⟩ := exists_bounds hg
  have hev : ∀ᶠ x in 𝓝[frontier W] x₁, dist (g x) (g x₁) < ε := Metric.tendsto_nhds.1 (hg x₁ hx₁) ε hε
  obtain ⟨O, hOo, hx₁O, hOsub⟩ := mem_nhdsWithin.1 hev
  have hκ : ∃ κ > 0, ∀ x ∈ frontier W \ O, κ ≤ β x := by
    rcases (frontier W \ O).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · have hC : IsCompact (frontier W \ O) := isClosed_frontier.isCompact.diff hOo
      obtain ⟨y, hy, hymin⟩ :=
        hC.exists_isMinOn h (hβc.mono (diff_subset.trans frontier_subset_closure))
      exact ⟨β y, hβpos y hy.1 (fun h => hy.2 (h ▸ hx₁O)), fun x hx => hymin hx⟩
  obtain ⟨κ, hκ, hκle⟩ := hκ
  have hmM : m ≤ M := (hm x₁ hx₁).trans (hM x₁ hx₁)
  set K := (M - m) / κ with hK
  have hK0 : 0 ≤ K := div_nonneg (by linarith) hκ.le
  have hβnn : ∀ x ∈ frontier W, 0 ≤ β x := fun x hx => by
    by_cases h : x = x₁
    · rw [h, hβ0]
    · exact (hβpos x hx h).le
  have hpinch : ∀ x ∈ frontier W, |g x - g x₁| ≤ ε + K * β x := by
    intro x hx
    by_cases hxO : x ∈ O
    · have h1 : dist (g x) (g x₁) < ε := hOsub ⟨hxO, hx⟩
      rw [Real.dist_eq] at h1
      have h2 : 0 ≤ K * β x := mul_nonneg hK0 (hβnn x hx)
      linarith
    · have h1 : κ ≤ β x := hκle x ⟨hx, hxO⟩
      have h2 : K * κ = M - m := by rw [hK]; field_simp
      have h3 : M - m ≤ K * β x := h2 ▸ mul_le_mul_of_nonneg_left h1 hK0
      have h4 : |g x - g x₁| ≤ M - m :=
        abs_sub_le_iff.2 ⟨by linarith [hM x hx, hm x₁ hx₁], by linarith [hM x₁ hx₁, hm x hx]⟩
      linarith
  refine ⟨K, hK0, fun x hx => abs_le.2 ⟨?_, ?_⟩⟩
  · have hL : (fun q => g x₁ - ε - K * β q) ∈ perronFamily W g := by
      refine ⟨continuousOn_const.sub (continuousOn_const.mul hβc), fun q hq => ?_, fun q hq => ?_⟩
      · have h := ((hβs q hq).const_smul hK0).add_const (g x₁ - ε)
        refine h.congr_nhds (Filter.Eventually.of_forall fun y => ?_)
        simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        ring
      · have h1 := (abs_le.1 (hpinch q hq)).1
        linarith
    have h := le_perron hW hWu hg hL hx
    linarith
  · have hup : perron W g x ≤ g x₁ + ε + K * β x := by
      refine perron_le hg fun s hs => ?_
      have hsK : ∀ y ∈ closure W, (s + K • -β) y ≤ (fun _ => g x₁ + ε) y := by
        refine le_of_submean_of_harmonic hW hWu
          (fun q hq => (hs.2.1 q hq).add ((hβs q hq).const_smul hK0))
          (fun p _ => harmonicAtPt_const (g x₁ + ε) p) (hs.1.add (hβc.neg.const_smul K))
          continuousOn_const ?_
        intro q hq
        have h1 := hs.2.2 q hq
        have h2 := (abs_le.1 (hpinch q hq)).2
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        linarith
      have h := hsK x hx
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at h
      linarith
    linarith

theorem perron_eq_of_isBarrier [PreconnectedSpace N.FlatPt] {W : Set N.FlatPt} {g : N.FlatPt → ℝ}
    (hW : IsOpen W) (hWu : W ≠ univ) (hg : ContinuousOn g (frontier W)) {x₁ : N.FlatPt}
    (hx₁ : x₁ ∈ frontier W) {β : N.FlatPt → ℝ} (hβ : IsBarrier W x₁ β) : perron W g x₁ = g x₁ := by
  by_contra hne
  have hd : 0 < |perron W g x₁ - g x₁| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨K, -, hK⟩ := abs_perron_sub_le hW hWu hg hx₁ hβ (half_pos hd)
  have h := hK x₁ (frontier_subset_closure hx₁)
  rw [hβ.2.2.1, mul_zero, add_zero] at h
  linarith

theorem continuousWithinAt_perron [PreconnectedSpace N.FlatPt] {W : Set N.FlatPt} {g : N.FlatPt → ℝ}
    (hW : IsOpen W) (hWu : W ≠ univ) (hg : ContinuousOn g (frontier W)) {x₁ : N.FlatPt}
    (hx₁ : x₁ ∈ frontier W) {β : N.FlatPt → ℝ} (hβ : IsBarrier W x₁ β) :
    ContinuousWithinAt (perron W g) (closure W) x₁ := by
  rw [ContinuousWithinAt, perron_eq_of_isBarrier hW hWu hg hx₁ hβ]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, -, hK⟩ := abs_perron_sub_le hW hWu hg hx₁ hβ (half_pos hε)
  have hβt : Tendsto (fun x => K * β x) (𝓝[closure W] x₁) (𝓝 0) := by
    have h : Tendsto (fun x => K * β x) (𝓝[closure W] x₁) (𝓝 (K * β x₁)) :=
      Filter.Tendsto.const_mul K (hβ.1 x₁ (frontier_subset_closure hx₁))
    rwa [hβ.2.2.1, mul_zero] at h
  filter_upwards [hβt.eventually_lt_const (half_pos hε), self_mem_nhdsWithin] with x hx1 hx2
  rw [Real.dist_eq]
  have h := hK x hx2
  linarith

/-- **Perron's method.** If every frontier point has a barrier, the envelope solves the Dirichlet problem. -/
theorem perron_solves [PreconnectedSpace N.FlatPt] {W : Set N.FlatPt} {g : N.FlatPt → ℝ} (hW : IsOpen W)
    (hWu : W ≠ univ) (hg : ContinuousOn g (frontier W))
    (hbar : ∀ x₁ ∈ frontier W, ∃ β, IsBarrier W x₁ β) :
    ContinuousOn (perron W g) (closure W) ∧ (∀ x ∈ W, HarmonicAtPt (perron W g) x) ∧
      EqOn (perron W g) g (frontier W) := by
  refine ⟨fun x hx => ?_, fun x hx => perron_harmonicAtPt hW hWu hg hx, fun x hx => ?_⟩
  · by_cases hxW : x ∈ W
    · exact (perron_harmonicAtPt hW hWu hg hxW).continuousAt.continuousWithinAt
    · have hxf : x ∈ frontier W := by rw [hW.frontier_eq]; exact ⟨hx, hxW⟩
      obtain ⟨β, hβ⟩ := hbar x hxf
      exact continuousWithinAt_perron hW hWu hg hxf hβ
  · obtain ⟨β, hβ⟩ := hbar x hx
    exact perron_eq_of_isBarrier hW hWu hg hx hβ

/-- **Uniqueness**: two harmonic functions on `W`, continuous on `closure W`, equal on the frontier, are equal on
`closure W`. -/
theorem dirichlet_unique [PreconnectedSpace N.FlatPt] {W : Set N.FlatPt} (hW : IsOpen W) (hWu : W ≠ univ)
    {u₁ u₂ : N.FlatPt → ℝ} (h₁ : ∀ x ∈ W, HarmonicAtPt u₁ x) (h₂ : ∀ x ∈ W, HarmonicAtPt u₂ x)
    (hc₁ : ContinuousOn u₁ (closure W)) (hc₂ : ContinuousOn u₂ (closure W)) (hfr : EqOn u₁ u₂ (frontier W)) :
    EqOn u₁ u₂ (closure W) := fun x hx =>
  le_antisymm
    (le_of_submean_of_harmonic hW hWu (fun p hp => (h₁ p hp).submeanAt) h₂ hc₁ hc₂
      (fun _ hq => (hfr hq).le) x hx)
    (le_of_submean_of_harmonic hW hWu (fun p hp => (h₂ p hp).submeanAt) h₁ hc₂ hc₁
      (fun _ hq => (hfr hq).ge) x hx)

/-! ## The exterior of a chart disc about a vertex -/

theorem neg_min_one_sub (a m : ℝ) : -min (1 - a) m = max a (1 - m) + -1 := by
  rcases le_total (1 - a) m with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

theorem re_lt_one_of_norm_eq_one {q : ℂ} (hq : ‖q‖ = 1) (hq1 : q ≠ 1) : q.re < 1 := by
  refine lt_of_le_of_ne (hq ▸ Complex.re_le_norm q) fun hre1 => hq1 ?_
  have hns : Complex.normSq q = 1 := by rw [Complex.normSq_eq_norm_sq, hq]; norm_num
  rw [Complex.normSq_apply, hre1] at hns
  have him : q.im = 0 := by nlinarith [sq_nonneg q.im]
  exact Complex.ext hre1 him

section Exterior

variable {v : Fin N.V}

open Classical in
/-- The barrier at the point with chart value `ζ₀` on a circle about the vertex `v`:
`min (1 - Re (ζ₀ / ζ)) m₁` in the chart at `v`, and `m₁` off its source. -/
noncomputable def chartBarrier (v : Fin N.V) (ζ₀ : ℂ) (m₁ : ℝ) (x : N.FlatPt) : ℝ :=
  if x ∈ (N.vertexChart hF.out v).source then min (1 - (ζ₀ / N.vertexChart hF.out v x).re) m₁ else m₁

theorem chartBarrier_of_mem {ζ₀ : ℂ} {m₁ : ℝ} {x : N.FlatPt} (hx : x ∈ (N.vertexChart hF.out v).source) :
    chartBarrier v ζ₀ m₁ x = min (1 - (ζ₀ / N.vertexChart hF.out v x).re) m₁ := by
  simp [chartBarrier, hx]

theorem chartBarrier_of_not_mem {ζ₀ : ℂ} {m₁ : ℝ} {x : N.FlatPt}
    (hx : x ∉ (N.vertexChart hF.out v).source) : chartBarrier v ζ₀ m₁ x = m₁ := by
  simp [chartBarrier, hx]

/-- Off the closed chart disc of radius `R₂`, the barrier is the constant `1 - r / R₂`. -/
theorem chartBarrier_eq_of_not_mem_chartClosedBall {ζ₀ : ℂ} {r R₂ : ℝ} (hr : 0 ≤ r) (hR₂ : 0 < R₂)
    (hsub : closedBall 0 R₂ ⊆ (N.vertexChart hF.out v).target) (hζ₀ : ‖ζ₀‖ = r) {x : N.FlatPt}
    (hx : x ∉ chartClosedBall (N.vertexChart hF.out v) 0 R₂) :
    chartBarrier v ζ₀ (1 - r / R₂) x = 1 - r / R₂ := by
  by_cases hs : x ∈ (N.vertexChart hF.out v).source
  · rw [chartBarrier_of_mem hs]
    have hfar : R₂ < ‖N.vertexChart hF.out v x‖ := not_le.1 fun h =>
      hx ((mem_chartClosedBall hsub).2 ⟨hs, by rw [mem_closedBall, dist_zero_right]; exact h⟩)
    have hre : (ζ₀ / N.vertexChart hF.out v x).re ≤ r / R₂ :=
      (Complex.re_le_norm _).trans (by
        rw [Complex.norm_div, hζ₀]; exact div_le_div_of_nonneg_left hr hR₂ hfar.le)
    exact min_eq_right (by linarith)
  · exact chartBarrier_of_not_mem hs

theorem continuousAt_chartBarrier {ζ₀ : ℂ} {r R₂ : ℝ} (hr : 0 ≤ r) (hR₂ : 0 < R₂)
    (hsub : closedBall 0 R₂ ⊆ (N.vertexChart hF.out v).target) (hζ₀ : ‖ζ₀‖ = r) {x : N.FlatPt}
    (hx : x ∈ (N.vertexChart hF.out v).source → N.vertexChart hF.out v x ≠ 0) :
    ContinuousAt (chartBarrier v ζ₀ (1 - r / R₂)) x := by
  set e := N.vertexChart hF.out v
  by_cases hs : x ∈ e.source
  · have h1 : ContinuousAt (fun y => ζ₀ / e y) x := continuousAt_const.div (e.continuousAt hs) (hx hs)
    have h2 : ContinuousAt (fun y => (ζ₀ / e y).re) x := Complex.continuous_re.continuousAt.comp h1
    have h3 : ContinuousAt (fun y => min (1 - (ζ₀ / e y).re) (1 - r / R₂)) x :=
      (continuousAt_const.sub h2).inf continuousAt_const
    refine h3.congr ?_
    filter_upwards [e.open_source.mem_nhds hs] with y hy
    exact (chartBarrier_of_mem hy).symm
  · have hK : x ∉ chartClosedBall e 0 R₂ := fun h => hs ((mem_chartClosedBall hsub).1 h).1
    refine (continuousAt_const (y := 1 - r / R₂)).congr ?_
    filter_upwards [(isClosed_chartClosedBall hsub).isOpen_compl.mem_nhds hK] with y hy
    exact (chartBarrier_eq_of_not_mem_chartClosedBall hr hR₂ hsub hζ₀ hy).symm

theorem submeanAt_neg_chartBarrier {ζ₀ : ℂ} {r R₂ : ℝ} (hr : 0 ≤ r) (hR₂ : 0 < R₂)
    (hsub : closedBall 0 R₂ ⊆ (N.vertexChart hF.out v).target) (hζ₀ : ‖ζ₀‖ = r) {x : N.FlatPt}
    (hx : x ∈ (N.vertexChart hF.out v).source → N.vertexChart hF.out v x ≠ 0) :
    SubmeanAt (-chartBarrier v ζ₀ (1 - r / R₂)) x := by
  set e := N.vertexChart hF.out v
  by_cases hs : x ∈ e.source
  · have hne := hx hs
    have hH : HarmonicAtPt (fun y => (ζ₀ / e y).re) x := by
      rw [harmonicAtPt_iff hs]
      have hA : AnalyticAt ℂ (fun ζ : ℂ => ζ₀ / ζ) (e x) := analyticAt_const.div analyticAt_id hne
      refine (harmonicAt_congr_nhds ?_).1 hA.harmonicAt_re
      filter_upwards [e.open_target.mem_nhds (e.map_source hs)] with ζ hζ
      exact congrArg (fun z => (ζ₀ / z).re) (e.right_inv hζ).symm
    have h := (hH.submeanAt.max (harmonicAtPt_const (1 - (1 - r / R₂)) x).submeanAt).add_const (-1)
    refine h.congr_nhds ?_
    filter_upwards [e.open_source.mem_nhds hs] with y hy
    simp only [Pi.neg_apply, chartBarrier_of_mem hy]
    exact (neg_min_one_sub _ _).symm
  · have hK : x ∉ chartClosedBall e 0 R₂ := fun h => hs ((mem_chartClosedBall hsub).1 h).1
    refine (harmonicAtPt_const (-(1 - r / R₂)) x).submeanAt.congr_nhds ?_
    filter_upwards [(isClosed_chartClosedBall hsub).isOpen_compl.mem_nhds hK] with y hy
    simp only [Pi.neg_apply, chartBarrier_eq_of_not_mem_chartClosedBall hr hR₂ hsub hζ₀ hy]

theorem closedBall_subset_vertexChart_target {ρ : ℝ} (hρ : ρ < (√3 / 2) ^ N.coneExp v) :
    closedBall 0 ρ ⊆ (N.vertexChart hF.out v).target := by
  rw [vertexChart_target]
  exact closedBall_subset_ball hρ

theorem chartExterior_ne_univ {r : ℝ} (hr : 0 < r) :
    chartExterior (N.vertexChart hF.out v) 0 r ≠ univ := by
  intro h
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr.le
  have hmem : (N.vertexChart hF.out v).symm 0 ∈ chartExterior (N.vertexChart hF.out v) 0 r := h ▸ mem_univ _
  exact hmem ⟨0, h0, rfl⟩

theorem chartExterior_nonempty {r : ℝ} (hr : 0 < r) (hrR : r < (√3 / 2) ^ N.coneExp v) :
    (chartExterior (N.vertexChart hF.out v) 0 r).Nonempty := by
  have hR₂ : (r + (√3 / 2) ^ N.coneExp v) / 2 < (√3 / 2) ^ N.coneExp v := by linarith
  have hR₂r : r < (r + (√3 / 2) ^ N.coneExp v) / 2 := by linarith
  have hpos : 0 < (r + (√3 / 2) ^ N.coneExp v) / 2 := by linarith
  set R₂ := (r + (√3 / 2) ^ N.coneExp v) / 2
  have hR₂t : (R₂ : ℂ) ∈ (N.vertexChart hF.out v).target := by
    rw [vertexChart_target, mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos]
    exact hR₂
  refine ⟨(N.vertexChart hF.out v).symm R₂, fun h => ?_⟩
  rw [mem_chartClosedBall (closedBall_subset_vertexChart_target hrR),
    (N.vertexChart hF.out v).right_inv hR₂t, mem_closedBall, dist_zero_right, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hpos] at h
  linarith [h.2]

/-- The chart barrier is a barrier for the exterior of the closed chart disc of radius `r` about `v`, at every
point of its circle. -/
theorem isBarrier_chartBarrier {r : ℝ} (hr : 0 < r) (hrR : r < (√3 / 2) ^ N.coneExp v) {x₁ : N.FlatPt}
    (hx₁ : x₁ ∈ chartSphere (N.vertexChart hF.out v) 0 r) :
    IsBarrier (chartExterior (N.vertexChart hF.out v) 0 r) x₁
      (chartBarrier v (N.vertexChart hF.out v x₁) (1 - r / ((r + (√3 / 2) ^ N.coneExp v) / 2))) := by
  set e := N.vertexChart hF.out v
  have hR₂ : (r + (√3 / 2) ^ N.coneExp v) / 2 < (√3 / 2) ^ N.coneExp v := by linarith
  have hR₂r : r < (r + (√3 / 2) ^ N.coneExp v) / 2 := by linarith
  have hpos : 0 < (r + (√3 / 2) ^ N.coneExp v) / 2 := by linarith
  set R₂ := (r + (√3 / 2) ^ N.coneExp v) / 2
  have hsub₂ : closedBall 0 R₂ ⊆ e.target := closedBall_subset_vertexChart_target hR₂
  have hsub : closedBall 0 r ⊆ e.target := closedBall_subset_vertexChart_target hrR
  obtain ⟨hx₁s, hx₁r⟩ := (mem_chartSphere hsub).1 hx₁
  have hζ₀ : ‖e x₁‖ = r := by rw [mem_sphere, dist_zero_right] at hx₁r; exact hx₁r
  have hζ₀0 : e x₁ ≠ 0 := fun h => by rw [h, norm_zero] at hζ₀; linarith
  have hm₁ : 0 < 1 - r / R₂ := by rw [sub_pos, div_lt_one hpos]; exact hR₂r
  have hcl : ∀ x ∈ closure (chartExterior e 0 r), x ∈ e.source → e x ≠ 0 := by
    intro x hx hs h0
    rw [closure_chartExterior hr hsub] at hx
    exact hx ⟨hs, by rw [mem_preimage, h0]; exact mem_ball_self hr⟩
  refine ⟨fun x hx => (continuousAt_chartBarrier hr.le hpos hsub₂ hζ₀ (hcl x hx)).continuousWithinAt,
    fun x hx => submeanAt_neg_chartBarrier hr.le hpos hsub₂ hζ₀ (hcl x (subset_closure hx)), ?_, ?_⟩
  · rw [chartBarrier_of_mem hx₁s, div_self hζ₀0, Complex.one_re, sub_self]
    exact min_eq_left hm₁.le
  · intro x hx hne
    rw [frontier_chartExterior hr hsub] at hx
    obtain ⟨hxs, hxr⟩ := (mem_chartSphere hsub).1 hx
    have hxn : ‖e x‖ = r := by rw [mem_sphere, dist_zero_right] at hxr; exact hxr
    have hx0 : e x ≠ 0 := fun h => by rw [h, norm_zero] at hxn; linarith
    have hq : ‖e x₁ / e x‖ = 1 := by rw [Complex.norm_div, hζ₀, hxn, div_self hr.ne']
    have hq1 : e x₁ / e x ≠ 1 := fun h =>
      hne (e.injOn hxs hx₁s ((div_eq_one_iff_eq hx0).1 h).symm)
    rw [chartBarrier_of_mem hxs]
    exact lt_min (by linarith [re_lt_one_of_norm_eq_one hq hq1]) hm₁

/-- The solution of the Dirichlet problem on the exterior of the closed chart disc of radius `r` about `v`:
the Perron envelope. -/
noncomputable def dirichletExt (v : Fin N.V) (r : ℝ) (g : N.FlatPt → ℝ) : N.FlatPt → ℝ :=
  perron (chartExterior (N.vertexChart hF.out v) 0 r) g

/-- **C0.3, the Dirichlet problem off a chart disc about a vertex.** -/
theorem dirichletExt_spec [PreconnectedSpace N.FlatPt] {r : ℝ} (hr : 0 < r)
    (hrR : r < (√3 / 2) ^ N.coneExp v) {g : N.FlatPt → ℝ}
    (hg : ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 r)) :
    ContinuousOn (dirichletExt v r g) (closure (chartExterior (N.vertexChart hF.out v) 0 r)) ∧
      (∀ x ∈ chartExterior (N.vertexChart hF.out v) 0 r, HarmonicAtPt (dirichletExt v r g) x) ∧
      EqOn (dirichletExt v r g) g (chartSphere (N.vertexChart hF.out v) 0 r) := by
  have hsub := closedBall_subset_vertexChart_target (v := v) hrR
  have hfr := frontier_chartExterior hr hsub
  have hg' : ContinuousOn g (frontier (chartExterior (N.vertexChart hF.out v) 0 r)) := hfr ▸ hg
  obtain ⟨h1, h2, h3⟩ := perron_solves (isOpen_chartExterior hsub) (chartExterior_ne_univ hr) hg'
    (fun x₁ hx₁ => ⟨_, isBarrier_chartBarrier hr hrR (hfr ▸ hx₁)⟩)
  exact ⟨h1, h2, hfr ▸ h3⟩

/-- Any solution of the same Dirichlet problem is `dirichletExt`. -/
theorem eqOn_dirichletExt [PreconnectedSpace N.FlatPt] {r : ℝ} (hr : 0 < r)
    (hrR : r < (√3 / 2) ^ N.coneExp v) {g u : N.FlatPt → ℝ}
    (hg : ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 r))
    (hu : ∀ x ∈ chartExterior (N.vertexChart hF.out v) 0 r, HarmonicAtPt u x)
    (huc : ContinuousOn u (closure (chartExterior (N.vertexChart hF.out v) 0 r)))
    (hfr : EqOn u g (chartSphere (N.vertexChart hF.out v) 0 r)) :
    EqOn u (dirichletExt v r g) (closure (chartExterior (N.vertexChart hF.out v) 0 r)) := by
  have hsub := closedBall_subset_vertexChart_target (v := v) hrR
  obtain ⟨h1, h2, h3⟩ := dirichletExt_spec hr hrR hg
  refine dirichlet_unique (isOpen_chartExterior hsub) (chartExterior_ne_univ hr) hu h2 huc h1 ?_
  rw [frontier_chartExterior hr hsub]
  exact fun x hx => (hfr hx).trans (h3 hx).symm

/-- The maximum principle for `dirichletExt`. -/
theorem dirichletExt_le [PreconnectedSpace N.FlatPt] {r : ℝ} (hr : 0 < r)
    (hrR : r < (√3 / 2) ^ N.coneExp v) {g : N.FlatPt → ℝ}
    (hg : ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 r)) {M : ℝ}
    (hM : ∀ x ∈ chartSphere (N.vertexChart hF.out v) 0 r, g x ≤ M) :
    ∀ x ∈ closure (chartExterior (N.vertexChart hF.out v) 0 r), dirichletExt v r g x ≤ M := by
  have hsub := closedBall_subset_vertexChart_target (v := v) hrR
  obtain ⟨h1, h2, h3⟩ := dirichletExt_spec hr hrR hg
  refine le_of_submean_of_harmonic (isOpen_chartExterior hsub) (chartExterior_ne_univ hr)
    (fun p hp => (h2 p hp).submeanAt) (fun p _ => harmonicAtPt_const M p) h1 continuousOn_const ?_
  rw [frontier_chartExterior hr hsub]
  exact fun x hx => (h3 hx).trans_le (hM x hx)

theorem le_dirichletExt [PreconnectedSpace N.FlatPt] {r : ℝ} (hr : 0 < r)
    (hrR : r < (√3 / 2) ^ N.coneExp v) {g : N.FlatPt → ℝ}
    (hg : ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 r)) {m : ℝ}
    (hm : ∀ x ∈ chartSphere (N.vertexChart hF.out v) 0 r, m ≤ g x) :
    ∀ x ∈ closure (chartExterior (N.vertexChart hF.out v) 0 r), m ≤ dirichletExt v r g x := by
  have hsub := closedBall_subset_vertexChart_target (v := v) hrR
  obtain ⟨h1, h2, h3⟩ := dirichletExt_spec hr hrR hg
  refine le_of_submean_of_harmonic (isOpen_chartExterior hsub) (chartExterior_ne_univ hr)
    (fun p _ => (harmonicAtPt_const m p).submeanAt) h2 continuousOn_const h1 ?_
  rw [frontier_chartExterior hr hsub]
  exact fun x hx => (hm x hx).trans_eq (h3 hx).symm

/-- `dirichletExt` is additive on differences. -/
theorem dirichletExt_sub [PreconnectedSpace N.FlatPt] {r : ℝ} (hr : 0 < r)
    (hrR : r < (√3 / 2) ^ N.coneExp v) {g₁ g₂ : N.FlatPt → ℝ}
    (hg₁ : ContinuousOn g₁ (chartSphere (N.vertexChart hF.out v) 0 r))
    (hg₂ : ContinuousOn g₂ (chartSphere (N.vertexChart hF.out v) 0 r)) :
    EqOn (dirichletExt v r g₁ - dirichletExt v r g₂) (dirichletExt v r (g₁ - g₂))
      (closure (chartExterior (N.vertexChart hF.out v) 0 r)) := by
  obtain ⟨a1, a2, a3⟩ := dirichletExt_spec hr hrR hg₁
  obtain ⟨b1, b2, b3⟩ := dirichletExt_spec hr hrR hg₂
  exact eqOn_dirichletExt hr hrR (hg₁.sub hg₂) (fun x hx => (a2 x hx).sub (b2 x hx)) (a1.sub b1)
    (fun x hx => by simp only [Pi.sub_apply, a3 hx, b3 hx])

/-- `dirichletExt` commutes with adding a constant. -/
theorem dirichletExt_add_const [PreconnectedSpace N.FlatPt] {r : ℝ} (hr : 0 < r)
    (hrR : r < (√3 / 2) ^ N.coneExp v) {g : N.FlatPt → ℝ}
    (hg : ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 r)) (a : ℝ) :
    EqOn (fun x => dirichletExt v r g x + a) (dirichletExt v r (fun x => g x + a))
      (closure (chartExterior (N.vertexChart hF.out v) 0 r)) := by
  obtain ⟨a1, a2, a3⟩ := dirichletExt_spec hr hrR hg
  exact eqOn_dirichletExt hr hrR (hg.add continuousOn_const)
    (fun x hx => ((a2 x hx).add (harmonicAtPt_const a x) :)) (a1.add continuousOn_const)
    (fun x hx => by simp only [a3 hx])

end Exterior

end FixedSep
