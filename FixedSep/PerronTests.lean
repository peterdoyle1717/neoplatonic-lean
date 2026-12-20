import FixedSep.Perron

/-!
# Validation tests for the Dirichlet problem off a chart disc

Lean controls 1–7 of the G1 spec `notes/g1-specs/2026-10-18-fixedsep-perron.md`, §3, for `FixedSep/Perron.lean`, and
controls 8–9 of its §7 (G1 fix 2): constant data give that constant; a constant above the data is not in the family;
the chart barrier is positive at the antipode, and the zero function is not a barrier; the envelope bound needs
`W ≠ univ` and connectedness; the exterior is nonempty with nonempty frontier, and the radius bound is strict; off
`closure W` the family is unbounded and the envelope is `0`. The numerical checks are
`notes/g1-specs/checks/perron_spec_check_v2.py`.
-/

set_option autoImplicit false

open Complex Metric Real Set Filter Topology InnerProductSpace

namespace FixedSep.PerronTests

open FixedSep Net
open scoped Manifold

variable {N : Net} [hF : Fact N.IsTriSurface]

/-- Control 1: for constant data the solution is that constant (the envelope computes a known solution). -/
theorem dirichletExt_const [PreconnectedSpace N.FlatPt] {v : Fin N.V} {r : ℝ} (hr : 0 < r)
    (hrR : r < (√3 / 2) ^ N.coneExp v) (a : ℝ) :
    EqOn (dirichletExt v r fun _ => a) (fun _ => a)
      (closure (chartExterior (N.vertexChart hF.out v) 0 r)) := fun _ hx =>
  (eqOn_dirichletExt hr hrR continuousOn_const (fun p _ => harmonicAtPt_const a p) continuousOn_const
    (fun _ _ => rfl) hx).symm

/-- Control 2: a constant above the data at a frontier point is not in the Perron family. -/
theorem const_not_mem_perronFamily {W : Set N.FlatPt} {g : N.FlatPt → ℝ} {x₁ : N.FlatPt}
    (hx₁ : x₁ ∈ frontier W) {a : ℝ} (ha : g x₁ < a) : (fun _ => a) ∉ perronFamily W g := fun h => by
  have h1 : a ≤ g x₁ := h.2.2 x₁ hx₁
  linarith

/-- Control 3: the barrier is not trivial: positive at the antipode of its point on the circle. -/
theorem chartBarrier_pos_antipode {v : Fin N.V} {r : ℝ} (hr : 0 < r) (hrR : r < (√3 / 2) ^ N.coneExp v)
    {x₁ : N.FlatPt} (hx₁ : x₁ ∈ chartSphere (N.vertexChart hF.out v) 0 r) :
    (N.vertexChart hF.out v).symm (-(N.vertexChart hF.out v x₁)) ∈ chartSphere (N.vertexChart hF.out v) 0 r ∧
      0 < chartBarrier v (N.vertexChart hF.out v x₁) (1 - r / ((r + (√3 / 2) ^ N.coneExp v) / 2))
        ((N.vertexChart hF.out v).symm (-(N.vertexChart hF.out v x₁))) := by
  set e := N.vertexChart hF.out v
  have hsub : closedBall 0 r ⊆ e.target := closedBall_subset_vertexChart_target hrR
  obtain ⟨hx₁s, hx₁r⟩ := (mem_chartSphere hsub).1 hx₁
  have hn : -(e x₁) ∈ sphere (0 : ℂ) r := by
    rw [mem_sphere, dist_zero_right, norm_neg]
    rwa [mem_sphere, dist_zero_right] at hx₁r
  have hmem : e.symm (-(e x₁)) ∈ chartSphere e 0 r := ⟨_, hn, rfl⟩
  have hne : e.symm (-(e x₁)) ≠ x₁ := by
    intro h
    have h1 : e (e.symm (-(e x₁))) = e x₁ := by rw [h]
    rw [e.right_inv (hsub (sphere_subset_closedBall hn))] at h1
    have h2 : e x₁ = 0 := by linear_combination -h1 / 2
    rw [mem_sphere, dist_zero_right, h2, norm_zero] at hx₁r
    linarith
  refine ⟨hmem, (isBarrier_chartBarrier hr hrR hx₁).2.2.2 _ ?_ hne⟩
  rw [frontier_chartExterior hr hsub]
  exact hmem

/-- Control 4: the positivity clause of `IsBarrier` bites: the zero function is not a barrier once the
frontier has a second point. -/
theorem zero_not_isBarrier {W : Set N.FlatPt} {x₁ x : N.FlatPt} (hx : x ∈ frontier W) (hne : x ≠ x₁) :
    ¬ IsBarrier W x₁ (fun _ => 0) := fun h => (lt_irrefl (0 : ℝ)) (h.2.2.2 x hx hne)

/-- Control 5: the bound behind the envelope needs `W ≠ univ`: for `W = univ` the Perron family is unbounded at
every point. -/
theorem not_bddAbove_perronFamily_univ (g : N.FlatPt → ℝ) (x : N.FlatPt) :
    ¬ BddAbove (range fun s : perronFamily (univ : Set N.FlatPt) g => (s : N.FlatPt → ℝ) x) := by
  rintro ⟨B, hB⟩
  have hmem : (fun _ => B + 1) ∈ perronFamily (univ : Set N.FlatPt) g :=
    ⟨continuousOn_const, fun p _ => (harmonicAtPt_const (B + 1) p).submeanAt, by simp [frontier_univ]⟩
  have h1 : B + 1 ≤ B := hB ⟨⟨_, hmem⟩, rfl⟩
  linarith

/-- Control 6: the theorem is not vacuous: the exterior is a nonempty open set other than `FlatPt`, and its
frontier, the circle, is nonempty. -/
theorem chartExterior_nontrivial {v : Fin N.V} {r : ℝ} (hr : 0 < r) (hrR : r < (√3 / 2) ^ N.coneExp v) :
    (chartExterior (N.vertexChart hF.out v) 0 r).Nonempty ∧ chartExterior (N.vertexChart hF.out v) 0 r ≠ univ ∧
      (frontier (chartExterior (N.vertexChart hF.out v) 0 r)).Nonempty := by
  refine ⟨chartExterior_nonempty hr hrR, chartExterior_ne_univ hr, ?_⟩
  rw [frontier_chartExterior hr (closedBall_subset_vertexChart_target hrR)]
  exact ⟨_, ⟨(r : ℂ), by rw [mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr],
    rfl⟩⟩

/-- Control 7: the strict bound `r < (√3 / 2) ^ coneExp v` is needed for the chart disc: the closed disc of radius
`(√3 / 2) ^ coneExp v` is not inside the chart target. -/
theorem not_closedBall_subset_vertexChart_target (v : Fin N.V) :
    ¬ closedBall (0 : ℂ) ((√3 / 2) ^ N.coneExp v) ⊆ (N.vertexChart hF.out v).target := by
  intro h
  have hpos : 0 ≤ (√3 / 2 : ℝ) ^ N.coneExp v := by positivity
  have hmem : (((√3 / 2) ^ N.coneExp v : ℝ) : ℂ) ∈ closedBall (0 : ℂ) ((√3 / 2) ^ N.coneExp v) := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  have h2 := h hmem
  rw [vertexChart_target, mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hpos] at h2
  exact lt_irrefl _ h2

/-- Control 8 (G1 fix 2, connectedness): for a clopen `W` the frontier is empty, so constants of every height
belong to the Perron family and it is unbounded at every point. A disconnected surface has such a `W` that is
nonempty and not `univ` (a component); `[PreconnectedSpace N.FlatPt]` excludes it. -/
theorem not_bddAbove_perronFamily_of_isClopen {W : Set N.FlatPt} (hW : IsClopen W) (g : N.FlatPt → ℝ)
    (x : N.FlatPt) :
    ¬ BddAbove (range fun s : perronFamily W g => (s : N.FlatPt → ℝ) x) := by
  rintro ⟨B, hB⟩
  have hmem : (fun _ => B + 1) ∈ perronFamily W g :=
    const_mem_perronFamily (by simp [hW.frontier_eq])
  have h1 : B + 1 ≤ B := hB ⟨⟨_, hmem⟩, rfl⟩
  linarith

/-- Control 9 (G1 fix 2, outside `closure W`): the family imposes nothing at a point off `closure W`: changing a
member there keeps it in the family, so a nonempty family is unbounded at such a point. -/
theorem not_bddAbove_perronFamily_of_not_mem_closure {W : Set N.FlatPt} {g s : N.FlatPt → ℝ}
    (hs : s ∈ perronFamily W g) {x : N.FlatPt} (hx : x ∉ closure W) :
    ¬ BddAbove (range fun t : perronFamily W g => (t : N.FlatPt → ℝ) x) := by
  classical
  rintro ⟨B, hB⟩
  have hne : ∀ y ∈ closure W, Function.update s x (B + 1) y = s y := fun y hy =>
    Function.update_of_ne (ne_of_mem_of_not_mem hy hx) _ _
  have hmem : Function.update s x (B + 1) ∈ perronFamily W g := by
    refine ⟨hs.1.congr hne, fun p hp => ?_, fun y hy => ?_⟩
    · have hpx : p ≠ x := ne_of_mem_of_not_mem (subset_closure hp) hx
      refine (hs.2.1 p hp).congr_nhds ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hpx] with y hy
      exact (Function.update_of_ne hy _ _).symm
    · rw [hne y (frontier_subset_closure hy)]
      exact hs.2.2 y hy
  have h1 := hB ⟨⟨_, hmem⟩, rfl⟩
  simp only [Function.update_self] at h1
  linarith

/-- Control 9, the value: off `closure W` the envelope `perron W g x` is Lean's supremum of an unbounded set, `0`,
whatever the data; it is not a value of the solution. -/
theorem perron_eq_zero_of_not_mem_closure {W : Set N.FlatPt} {g s : N.FlatPt → ℝ}
    (hs : s ∈ perronFamily W g) {x : N.FlatPt} (hx : x ∉ closure W) : perron W g x = 0 :=
  Real.iSup_of_not_bddAbove (not_bddAbove_perronFamily_of_not_mem_closure hs hx)

end FixedSep.PerronTests
