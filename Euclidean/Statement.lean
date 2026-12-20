import Euclidean.Geometry

/-! Euclidean SP existence and uniqueness, with positive or nonnegative defects,
and neoplatonic P1. All statements concern all six-nets. Open statements are
propositions, not assumed theorems. G1: 2026-12-08-euclidean-weak-statements. -/

namespace Euclidean

noncomputable def spAngle (rv ra rb : ℝ) : ℝ :=
  2 * Real.arcsin (Real.sqrt (ra * rb / ((rv + ra) * (rv + rb))))

noncomputable def defect (N : Net) (r : Fin N.V → ℝ) (v : Fin N.V) : ℝ :=
  2 * Real.pi - ((N.linkArcs v).map fun e => spAngle (r v) (r e.1) (r e.2)).sum

def VGP (N : Net) (r : Fin N.V → ℝ) : Prop := ∀ v, 0 < defect N r v

def ConvexMetric (N : Net) (r : Fin N.V → ℝ) : Prop := ∀ v, 0 ≤ defect N r v

def IsRealization (N : Net) (r : Fin N.V → ℝ) (X : Fin N.V → Fin 3 → ℝ) : Prop :=
  (∀ v, 0 < r v) ∧ ∀ e ∈ N.edges, length (X e.1) (X e.2) = r e.1 + r e.2

/-- SP metrics may vary in the approximating embedded realizations. -/
def LimitOfEmbedded (N : Net) (X : Fin N.V → Fin 3 → ℝ) : Prop :=
  ∃ (Xs : ℕ → Fin N.V → Fin 3 → ℝ) (rs : ℕ → Fin N.V → ℝ),
    (∀ k, IsRealization N (rs k) (Xs k) ∧ Embedded N (Xs k)) ∧
    Filter.Tendsto Xs Filter.atTop (nhds X)

/-- The planar double-cover and approximation conditions, with nondegenerate faces. -/
def Pancake (N : Net) (X : Fin N.V → Fin 3 → ℝ) : Prop :=
  Planar N X ∧ DoublyCovered N X ∧ Nondegenerate N X ∧ LimitOfEmbedded N X

def Neoconvex (N : Net) (r : Fin N.V → ℝ) (X : Fin N.V → Fin 3 → ℝ) : Prop :=
  IsRealization N r X ∧ ConvexMetric N r ∧ ((Embedded N X ∧ Undented N X) ∨ Pancake N X)

/-- Positive-defect Euclidean SP existence (open). -/
def conjecture_positiveExistence : Prop :=
  ∀ N : Net, N.IsSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) → VGP N r →
    ∃ X, Neoconvex N r X

/-- Positive-defect Euclidean SP uniqueness (open). -/
def conjecture_positiveUniqueness : Prop :=
  ∀ N : Net, N.IsSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) → VGP N r →
    ∀ X Y, Neoconvex N r X → Neoconvex N r Y → Congruent N X Y

/-- Nonnegative-defect Euclidean SP existence, including flat vertices (open). -/
def conjecture_existence : Prop :=
  ∀ N : Net, N.IsSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) → ConvexMetric N r →
    ∃ X, Neoconvex N r X

/-- Nonnegative-defect Euclidean SP uniqueness, including pancakes (open). -/
def conjecture_uniqueness : Prop :=
  ∀ N : Net, N.IsSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) → ConvexMetric N r →
    ∀ X Y, Neoconvex N r X → Neoconvex N r Y → Congruent N X Y

def conjecture_sp : Prop :=
  ∀ N : Net, N.IsSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) → ConvexMetric N r →
    ∃ X, Neoconvex N r X ∧ ∀ Y, Neoconvex N r Y → Congruent N X Y

/-- Unit equilateral faces, undented embedding or permitted pancake. -/
def Neoplatonic (N : Net) (X : Fin N.V → Fin 3 → ℝ) : Prop :=
  (∀ e ∈ N.edges, length (X e.1) (X e.2) = 1) ∧
    ((Embedded N X ∧ Undented N X) ∨ Pancake N X)

/-- Euclidean neoplatonic existence on every six-net (P1, open). -/
def conjecture_p1Existence : Prop := ∀ N : Net, N.IsSixNet → ∃ X, Neoplatonic N X

/-- Euclidean neoplatonic uniqueness on every six-net (P1, open). -/
def conjecture_p1Uniqueness : Prop :=
  ∀ N : Net, N.IsSixNet → ∀ X Y, Neoplatonic N X → Neoplatonic N Y → Congruent N X Y

/-- P1: every six-net has a unique neoplatonic realization up to isometry (open). -/
def conjecture_p1 : Prop :=
  ∀ N : Net, N.IsSixNet → ∃ X, Neoplatonic N X ∧ ∀ Y, Neoplatonic N Y → Congruent N X Y

theorem VGP.convexMetric {N : Net} {r : Fin N.V → ℝ} (h : VGP N r) :
    ConvexMetric N r := fun v => (h v).le

theorem sp_of_parts (hE : conjecture_existence) (hU : conjecture_uniqueness) :
    conjecture_sp := by
  intro N hN r hr hd
  obtain ⟨X, hX⟩ := hE N hN r hr hd
  exact ⟨X, hX, fun Y hY => hU N hN r hr hd X Y hX hY⟩

theorem positiveExistence_of_existence (h : conjecture_existence) : conjecture_positiveExistence :=
  fun N hN r hr hd => h N hN r hr hd.convexMetric

theorem positiveUniqueness_of_uniqueness (h : conjecture_uniqueness) : conjecture_positiveUniqueness :=
  fun N hN r hr hd => h N hN r hr hd.convexMetric

theorem p1_of_parts (hE : conjecture_p1Existence) (hU : conjecture_p1Uniqueness) : conjecture_p1 := by
  intro N hN
  obtain ⟨X, hX⟩ := hE N hN
  exact ⟨X, hX, fun Y hY => hU N hN X Y hX hY⟩

end Euclidean
