import Checkpoint.Handoff

namespace Checkpoint.Turning

/-- Normalized supplied edges, each occurring once, rather than all vertex pairs. -/
abbrev Edge (N : Net) := {e : Fin N.V × Fin N.V // e ∈ N.edges}

noncomputable def edgeBends (N : Net)
    (X : (Fin N.V → ℝ) → Fin N.V → Fin 4 → ℝ) (r : Fin N.V → ℝ) : Edge N → ℝ :=
  fun e => FiniteRadius.bend N (X r) e.val.1 e.val.2

/-- The sharper December certificate at one point, with a full-radius local
sheet. This is distinct from the November wide-bracket sheet/noninjectivity
statements. No global embedding, filling or second realization is asserted. -/
def TurningKernelPoint (N : Net) (R : Fin N.V → ℝ) (a b : ℝ) : Prop :=
  N.IsPrimeSixNet ∧ 0 < a ∧ a < b ∧
  ∃ t ∈ Set.Ioo a b,
    ∃ U : Set (Fin N.V → ℝ), IsOpen U ∧ (fun v => t * R v) ∈ U ∧
    ∃ X : (Fin N.V → ℝ) → Fin N.V → Fin 4 → ℝ,
      ContDiffOn ℝ 1 X U ∧
      (∀ r ∈ U, FiniteRadius.IsRealization N r (X r)) ∧
      FiniteRadius.VGP N (fun v => t * R v) ∧
      (∀ v, Geometry.SimpleLink N (fun w => FiniteRadius.klein (X (fun i => t * R i) w)) v ∧
        0 < FiniteRadius.bendSum N (X (fun i => t * R i)) v) ∧
      (∀ e ∈ N.edges, -Real.pi < FiniteRadius.bend N (X (fun v => t * R v)) e.1 e.2 ∧
        FiniteRadius.bend N (X (fun v => t * R v)) e.1 e.2 < Real.pi) ∧
      FixedRadiusRigid N (X (fun v => t * R v)) ∧
      DifferentiableAt ℝ (turnings N X) (fun v => t * R v) ∧
      DifferentiableAt ℝ (edgeBends N X) (fun v => t * R v) ∧
      (∀ i j, turningMatrix N X (fun v => t * R v) i j =
        turningMatrix N X (fun v => t * R v) j i) ∧
      Module.finrank ℝ (LinearMap.ker
        (fderiv ℝ (turnings N X) (fun v => t * R v)).toLinearMap) = 1 ∧
      Function.Injective (fderiv ℝ (edgeBends N X) (fun v => t * R v))

def conjecture_turningKernel22 : Prop :=
  TurningKernelPoint Examples.turning22 Examples.turning22Radii
    (100068225692062054946/100000000000000000000)
    (100068225692062054947/100000000000000000000)

def conjecture_turningKernel26 : Prop :=
  TurningKernelPoint Examples.turning26 Examples.turning26Radii
    (100033148452428836378/100000000000000000000)
    (100033148452428836379/100000000000000000000)

/-- Full edge-bend rank makes every nonzero radius direction visible, including
any nonzero vector killed by the total-turning derivative. -/
theorem edgeBends_derivative_changes {N : Net}
    {X : (Fin N.V → ℝ) → Fin N.V → Fin 4 → ℝ} {r dr : Fin N.V → ℝ}
    (h : Function.Injective (fderiv ℝ (edgeBends N X) r)) (hdr : dr ≠ 0) :
    fderiv ℝ (edgeBends N X) r dr ≠ 0 := by
  intro hz
  apply hdr
  apply h
  simpa only [map_zero] using hz

/-- November rank loss and the sharper narrow-bracket ranks on one full-radius
sheet. The explicit nonzero kernel vector is at the same narrow-bracket point. -/
def RankLossWithKernelOnRay (N : Net) (R : Fin N.V → ℝ) (a b c d : ℝ) : Prop :=
  N.IsPrimeSixNet ∧ 0 < a ∧ a < c ∧ c < d ∧ d < b ∧
  ∃ U : Set (Fin N.V → ℝ), IsOpen U ∧ IsConnected U ∧
    (∀ t ∈ Set.Icc a b, (fun v => t * R v) ∈ U) ∧
    ∃ X : (Fin N.V → ℝ) → Fin N.V → Fin 4 → ℝ,
      ContDiffOn ℝ 1 X U ∧
      (∀ r ∈ U, FiniteRadius.IsRealization N r (X r) ∧ FiniteRadius.VGP N r ∧
        Geometry.NarrowHyperbolic N (X r) ∧ FixedRadiusRigid N (X r) ∧
        DifferentiableAt ℝ (turnings N X) r) ∧
      (turningMatrix N X (fun v => a * R v)).det < 0 ∧
      0 < (turningMatrix N X (fun v => b * R v)).det ∧
      ∃ t ∈ Set.Ioo c d,
        (∃ dr : Fin N.V → ℝ, dr ≠ 0 ∧
          fderiv ℝ (turnings N X) (fun v => t * R v) dr = 0) ∧
        (∀ e ∈ N.edges, -Real.pi < FiniteRadius.bend N (X (fun v => t * R v)) e.1 e.2 ∧
          FiniteRadius.bend N (X (fun v => t * R v)) e.1 e.2 < Real.pi) ∧
        DifferentiableAt ℝ (edgeBends N X) (fun v => t * R v) ∧
        (∀ i j, turningMatrix N X (fun v => t * R v) i j =
          turningMatrix N X (fun v => t * R v) j i) ∧
        Module.finrank ℝ (LinearMap.ker
          (fderiv ℝ (turnings N X) (fun v => t * R v)).toLinearMap) = 1 ∧
        Function.Injective (fderiv ℝ (edgeBends N X) (fun v => t * R v))

def conjecture_rankLossWithKernel22 : Prop :=
  RankLossWithKernelOnRay Examples.turning22 Examples.turning22Radii
    (10006815672551106/10000000000000000) (1000682730998723/1000000000000000)
    (100068225692062054946/100000000000000000000)
    (100068225692062054947/100000000000000000000)

def conjecture_rankLossWithKernel26 : Prop :=
  RankLossWithKernelOnRay Examples.turning26 Examples.turning26Radii
    (10003306196811739/10000000000000000) (1000331927943443/1000000000000000)
    (100033148452428836378/100000000000000000000)
    (100033148452428836379/100000000000000000000)

/-- The joint target retains the November target without changing its sheet. -/
theorem rankLossWithKernel_rankLoss {N : Net} {R : Fin N.V → ℝ} {a b c d : ℝ}
    (h : RankLossWithKernelOnRay N R a b c d) : RankLossOnRay N R a b := by
  obtain ⟨hN, ha, hac, hcd, hdb, U, ho, hc, hU, X, hC, hX, hl, hu,
    t, ht, hk, _, _, _, _, _⟩ := h
  exact ⟨hN, ha, hac.trans (hcd.trans hdb), U, ho, hc, hU, X, hC, hX, hl, hu,
    t, ⟨hac.trans ht.1, ht.2.trans hdb⟩, hk⟩

/-- The sharper point statement is a projection from that same wide sheet. -/
theorem rankLossWithKernel_turningKernel {N : Net} {R : Fin N.V → ℝ} {a b c d : ℝ}
    (h : RankLossWithKernelOnRay N R a b c d) : TurningKernelPoint N R c d := by
  obtain ⟨hN, ha, hac, hcd, hdb, U, ho, _, hU, X, hC, hX, _, _,
    t, ht, _, hb, hD, hS, hK, hI⟩ := h
  have hr : (fun v => t * R v) ∈ U :=
    hU t ⟨le_of_lt (hac.trans ht.1), le_of_lt (ht.2.trans hdb)⟩
  have hp := hX (fun v => t * R v) hr
  exact ⟨hN, ha.trans hac, hcd, t, ht, U, ho, hr, X, hC,
    (fun r hr => (hX r hr).1), hp.2.1,
    (fun v => ⟨(hp.2.2.1 v).1, (hp.2.2.1 v).2.2⟩), hb,
    hp.2.2.2.1, hp.2.2.2.2, hD, hS, hK, hI⟩

end Checkpoint.Turning
