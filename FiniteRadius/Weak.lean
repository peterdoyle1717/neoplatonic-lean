import FiniteRadius.Statement

/-! Positive and nonnegative-defect targets on all six-nets. The prime-net targets
in `FiniteRadius.Statement` are unchanged. G1: 2026-12-08-euclidean-weak-statements. -/

namespace Net

/-- An oriented triangulated sphere of maximum degree six; no primality condition. -/
def IsSixNet (N : Net) : Prop := N.ClosedOriented ∧ N.SphereLike ∧ N.maxDeg ≤ 6

theorem IsPrimeSixNet.isSixNet {N : Net} (h : N.IsPrimeSixNet) : N.IsSixNet :=
  ⟨h.1, h.2.1, h.2.2.2⟩

end Net

namespace FiniteRadius

theorem VGP.convexMetric {N : Net} {r : Fin N.V → ℝ} (h : VGP N r) :
    ConvexMetric N r := fun v => (h v).le

/-- Positive-defect hyperbolic SP existence on all six-nets (open). -/
def conjecture_sixNetPositiveExistence : Prop :=
  ∀ N : Net, N.IsSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) → VGP N r →
    ∃ X, Neoconvex N r X

/-- Positive-defect hyperbolic SP uniqueness on all six-nets (open). -/
def conjecture_sixNetPositiveUniqueness : Prop :=
  ∀ N : Net, N.IsSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) → VGP N r →
    ∀ X Y, Neoconvex N r X → Neoconvex N r Y → Congruent N X Y

/-- Nonnegative-defect hyperbolic SP existence on all six-nets (open). -/
def conjecture_sixNetExistence : Prop :=
  ∀ N : Net, N.IsSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) → ConvexMetric N r →
    ∃ X, Neoconvex N r X

/-- Nonnegative-defect hyperbolic SP uniqueness, including pancakes (open). -/
def conjecture_sixNetUniqueness : Prop :=
  ∀ N : Net, N.IsSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) → ConvexMetric N r →
    ∀ X Y, Neoconvex N r X → Neoconvex N r Y → Congruent N X Y

/-- Existence and uniqueness at every nonnegative-defect hyperbolic SP metric (open). -/
def conjecture_sixNet : Prop :=
  ∀ N : Net, N.IsSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) → ConvexMetric N r →
    ∃ X, Neoconvex N r X ∧ ∀ Y, Neoconvex N r Y → Congruent N X Y

theorem sixNet_conjecture_of_parts (hE : conjecture_sixNetExistence)
    (hU : conjecture_sixNetUniqueness) : conjecture_sixNet := by
  intro N hN r hr hd
  obtain ⟨X, hX⟩ := hE N hN r hr hd
  exact ⟨X, hX, fun Y hY => hU N hN r hr hd X Y hX hY⟩

theorem positiveExistence_of_existence (h : conjecture_sixNetExistence) :
    conjecture_sixNetPositiveExistence := fun N hN r hr hd => h N hN r hr hd.convexMetric

theorem positiveUniqueness_of_uniqueness (h : conjecture_sixNetUniqueness) :
    conjecture_sixNetPositiveUniqueness := fun N hN r hr hd => h N hN r hr hd.convexMetric

theorem primeExistence_of_sixNetPositive (h : conjecture_sixNetPositiveExistence) :
    conjecture_existence := fun N hN => h N hN.isSixNet

theorem primeUniqueness_of_sixNetPositive (h : conjecture_sixNetPositiveUniqueness) :
    conjecture_uniqueness := fun N hN => h N hN.isSixNet

end FiniteRadius
