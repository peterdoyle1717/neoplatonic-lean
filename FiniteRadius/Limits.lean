import Euclidean.Statement

/-! Concrete sequential targets for the limiting argument. These strengthen the
existence targets; they do not assert compactness, closure, a continuous branch,
or a deduction of weak existence from bare positive existence. G1: 2026-12-08. -/

namespace FiniteRadius

/-- A specified hyperbolic realization is approximated by neoconvex realizations
of positive-defect SP metrics, with convergence of radii and placements. -/
def PositiveApproximation (N : Net) (r : Fin N.V → ℝ)
    (X : Fin N.V → Fin 4 → ℝ) : Prop :=
  ∃ (rs : ℕ → Fin N.V → ℝ) (Xs : ℕ → Fin N.V → Fin 4 → ℝ),
    (∀ k, (∀ v, 0 < rs k v) ∧ VGP N (rs k) ∧ Neoconvex N (rs k) (Xs k)) ∧
    Filter.Tendsto rs Filter.atTop (nhds r) ∧ Filter.Tendsto Xs Filter.atTop (nhds X)

/-- A stronger target for the eventual proof: weak-defect existence with a
positive-defect approximating sequence. The limit is explicitly required to
belong to the intended class (open). -/
def conjecture_existenceByLimits : Prop :=
  ∀ N : Net, N.IsSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) → ConvexMetric N r →
    ∃ X, Neoconvex N r X ∧ PositiveApproximation N r X

theorem existence_of_limits (h : conjecture_existenceByLimits) : conjecture_sixNetExistence := by
  intro N hN r hr hd
  obtain ⟨X, hX, _⟩ := h N hN r hr hd
  exact ⟨X, hX⟩

end FiniteRadius

namespace Euclidean

/-- The spatial hyperboloid coordinates divided by the radius scale tend to X.
The sequence itself supplies a gauge; no global selection is assumed. -/
def HyperbolicApproximation (N : Net) (r : Fin N.V → ℝ)
    (X : Fin N.V → Fin 3 → ℝ) : Prop :=
  ∃ (ts : ℕ → ℝ) (Hs : ℕ → Fin N.V → Fin 4 → ℝ),
    (∀ k, 0 < ts k ∧ FiniteRadius.VGP N (fun v => ts k * r v) ∧
      FiniteRadius.Neoconvex N (fun v => ts k * r v) (Hs k)) ∧
    Filter.Tendsto ts Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k v i => Hs k v (Fin.castSucc i) / ts k)
      Filter.atTop (nhds X)

/-- Euclidean existence with a positive-defect hyperbolic approximation (open).
This is a proof-strength target, separate from bare hyperbolic existence. -/
def conjecture_existenceByHyperbolicLimits : Prop :=
  ∀ N : Net, N.IsSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) → ConvexMetric N r →
    ∃ X, Neoconvex N r X ∧ HyperbolicApproximation N r X

theorem existence_of_hyperbolicLimits (h : conjecture_existenceByHyperbolicLimits) :
    conjecture_existence := by
  intro N hN r hr hd
  obtain ⟨X, hX, _⟩ := h N hN r hr hd
  exact ⟨X, hX⟩

end Euclidean
