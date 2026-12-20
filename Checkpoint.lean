import Checkpoint.Geometry
import Checkpoint.LargeSize
import Checkpoint.LargeSizeSupport
import Checkpoint.LargeSizeTrig
import Checkpoint.LargeSizeSphere
import Checkpoint.LargeSizeProjection
import Checkpoint.LargeSizePolygon
import Checkpoint.LargeSizeLimit
import Checkpoint.LargeSizeFirstTriangle
import Checkpoint.NearIdealEquations
import Checkpoint.NearIdealDerivative
import Checkpoint.NearIdealConvexity
import Checkpoint.NearIdealGauge
import Checkpoint.NearIdealConstraints
import Checkpoint.NearIdealImplicit
import Checkpoint.NearIdealCayley
import Checkpoint.NearIdealSmooth
import Checkpoint.NearIdealOrbit
import Checkpoint.NearIdealLocal
import Checkpoint.NearIdealBranch
import Checkpoint.Handoff
import Checkpoint.TurningKernel
import Euclidean.Equilateral
import NonSP.Snapping
import IdealPrime
import Targets.Bridge
import Lob.L1

/-! Checkpoint statements. Unproved claims are propositions, never proof constants. -/
namespace FiniteRadius

/-- Normalization whose limiting edge pairing is -1, matching IdealRealization. -/
noncomputable def decorated (N : Net) (r : Fin N.V → ℝ)
    (X : Fin N.V → Fin 4 → ℝ) : Fin N.V → Fin 4 → ℝ :=
  fun v i => Real.sqrt 2 * Real.exp (-r v) * X v i

/-- A continuous, locally unique large-radius branch with a decorated ideal limit.
Local uniqueness is among all realizations in an open neighborhood, modulo congruence. -/
def conjecture_nearIdealBranch : Prop :=
  ∀ N : Net, N.IsPrimeSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) →
    ∃ R : FixedSep.IdealRealization N, FixedSep.StrictlyConvex R ∧
    ∃ T : ℝ, 0 < T ∧ ∃ X : ℝ → Fin N.V → Fin 4 → ℝ,
      ContinuousOn X (Set.Ioi T) ∧
      (∃ U : Set (Fin N.V → Fin 4 → ℝ), IsOpen U ∧ R.vec ∈ U ∧
        ∀ t, T < t →
          IsRealization N (fun v => t * r v) (X t) ∧ StrictlyConvex N (X t) ∧
          decorated N (fun v => t * r v) (X t) ∈ U ∧
          ∀ Y, IsRealization N (fun v => t * r v) Y →
            decorated N (fun v => t * r v) Y ∈ U → Congruent N (X t) Y) ∧
      Filter.Tendsto (fun t => decorated N (fun v => t * r v) (X t))
        Filter.atTop (nhds R.vec)

/-- The continuous local near-ideal branch, constructed by the parameter and orbit IFTs. -/
theorem nearIdealBranch : conjecture_nearIdealBranch := by
  intro N hN r hr
  obtain ⟨R,hR,-⟩ := IdealPrime.idealPrime_informal_final_nondeg N hN
  refine ⟨R,hR,?_⟩
  simpa only [decorated,Pi.smul_apply,smul_eq_mul] using
    Checkpoint.NearIdeal.nearIdealBranch_of_ideal hN R hR r hr

/-- Forgetting the branch and its limit gives the old large-radius existence statement. -/
theorem nearIdeal_of_branch (h : conjecture_nearIdealBranch) : conjecture_nearIdeal := by
  intro N hN r hr
  obtain ⟨R, hR, T, hT, X, hC, ⟨U, hU, hRU, hX⟩, hlim⟩ := h N hN r hr
  exact ⟨T, fun t ht => ⟨X t, (hX t ht).1, (hX t ht).2.1⟩⟩

/-- The certified raw-radii counterexample, existentially forgetting the local sheets. -/
def conjecture_radiiToTurningsNoninjective : Prop :=
  ∃ N : Net, N.IsPrimeSixNet ∧ ∃ r s : Fin N.V → ℝ,
    r ≠ s ∧ ∃ X Y, IsRealization N r X ∧ IsRealization N s Y ∧
      VGP N r ∧ VGP N s ∧ (∀ v, 0 < bendSum N X v) ∧
      (∀ v, 0 < bendSum N Y v) ∧ ∀ v, bendSum N X v = bendSum N Y v

/-- The defect-vector consequence of the radius result and intrinsic injectivity.
These two existential targets deliberately forget the immersed-ball witness,
which the current repository does not model; they make no embedding claim. -/
def conjecture_defectsToTurningsNoninjective : Prop :=
  ∃ N : Net, N.IsPrimeSixNet ∧ ∃ r s : Fin N.V → ℝ, ∃ X Y,
    IsRealization N r X ∧ IsRealization N s Y ∧
      VGP N r ∧ VGP N s ∧ (∀ v, 0 < bendSum N X v) ∧
      (∀ v, 0 < bendSum N Y v) ∧ (∃ v, defect N r v ≠ defect N s v) ∧
      ∀ v, bendSum N X v = bendSum N Y v

/-- The missing intrinsic implication needed to pass from the recorded radius
counterexample to the requested defect-vector statement. -/
def conjecture_positiveDefectMapInjective : Prop :=
  ∀ N : Net, N.IsPrimeSixNet → ∀ r s : Fin N.V → ℝ,
    (∀ v, 0 < r v) → (∀ v, 0 < s v) →
    (∀ v, defect N r v = defect N s v) → r = s

/-- Continuation through every admitted starting placement on the full
positive-defect part of its scaling ray; this is still open. -/
def conjecture_scalingContinuation : Prop :=
  ∀ N : Net, N.IsPrimeSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) → VGP N r →
    ∀ X₁, Neoconvex N r X₁ → ∃ X : ℝ → Fin N.V → Fin 4 → ℝ,
      X 1 = X₁ ∧ ContinuousOn X {t | 0 < t ∧ VGP N (fun v => t*r v)} ∧
      ∀ t, 0 < t → VGP N (fun v => t*r v) → Neoconvex N (fun v => t*r v) (X t)

/-- Continuous scaling endpoint, up to a time-dependent isometry.
This is stronger than the existing sequential HyperbolicApproximation target. -/
def conjecture_scalingEuclideanEndpoint : Prop :=
  ∀ N : Net, N.IsPrimeSixNet → ∀ r : Fin N.V → ℝ, (∀ v, 0 < r v) →
    Euclidean.ConvexMetric N r → ∀ X : ℝ → Fin N.V → Fin 4 → ℝ,
      ContinuousOn X (Set.Ioi 0) →
      (∀ t, 0 < t → Neoconvex N (fun v => t*r v) (X t)) →
      ∃ (Z : ℝ → Fin N.V → Fin 4 → ℝ) (Y : Fin N.V → Fin 3 → ℝ),
        Euclidean.Neoconvex N r Y ∧ (∀ t, 0 < t → Congruent N (X t) (Z t)) ∧
        Filter.Tendsto (fun t v i => Z t v (Fin.castSucc i) / t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds Y)

end FiniteRadius

namespace NonSP.Jessen

def net : Net := mkNet 12 (by decide)
  [(8,4,0), (6,5,1), (6,1,0), (6,0,4), (7,1,5), (7,9,3), (7,5,9), (10,3,9), (10,8,3), (10,4,8), (2,0,1), (2,8,0), (2,3,8), (2,7,3), (2,1,7), (11,6,4), (11,9,5), (11,5,6), (11,10,9), (11,4,10)]

/-- Cyclic permutations of (0, ±1, ±u), in the archived label order. -/
def placement (u : ℝ) : Fin 12 → Fin 3 → ℝ :=
  ![![0,1,u], ![u,0,1], ![1,u,0], ![0,1,-u],
    ![-u,0,1], ![1,-u,0], ![0,-1,u], ![u,0,-1],
    ![-1,u,0], ![0,-1,-u], ![-u,0,-1], ![-1,-u,0]]

/-- Full geometric statement in the existing embedded positive-defect class.
The algebra below does not prove these geometric obligations. -/
def conjecture_family : Prop :=
  ∀ u : ℝ, 0 < u → u < 1 → u ≠ 1 / 2 →
    Euclidean.StrictlyNeoconvex net (placement u) ∧
    Euclidean.StrictlyNeoconvex net (placement (1-u)) ∧
    (∀ v, Euclidean.geometricDefect net (placement u) v = Real.pi / 3) ∧
    ¬ Euclidean.IsSPMetric net (fun a b => Euclidean.length (placement u a) (placement u b))

end NonSP.Jessen

namespace Checkpoint.Hubs

/-- Hub 0, poles m+1 and m+2, ring i at i+1. Chains run 0..nu and nu..m. -/
def net (nu nv : ℕ) : Net :=
  let m := nu + nv
  mkNet (m+3) (Nat.succ_pos _) (
    ((List.range m).map fun i => (0, i+1, (i+1)%m+1)) ++
    ((List.range nu).map fun i => (i+1, m+1, (i+1)%m+1)) ++
    ((List.range nv).map fun i => (nu+i+1, m+2, (nu+i+1)%m+1)) ++
    [(1,m+2,m+1), (nu+1,m+1,m+2)])

/-- Exact real products of the certificate's binary64 t=1.55 and r,
with wing tips at ring 0 and 11. These are not the decimal rationals. -/
noncomputable def radii25 (v : Fin (net 11 11).V) : ℝ :=
  (6980579422424269 / 4503599627370496 : ℝ) * (if v.val = 0 then 30 else
    if v.val = 23 ∨ v.val = 24 then 1 else
    if v.val = 1 ∨ v.val = 12 then 1170935903116329 / 2251799813685248 else 3)

def conjecture_hub25 : Prop :=
  (∀ v, 9 / 10 < FiniteRadius.defect (net 11 11) radii25 v) ∧
  ¬ ∃ X, FiniteRadius.Neoconvex (net 11 11) radii25 X

/-- Frozen r_sym, relabeled by the G1-checked combinatorial isomorphism. -/
noncomputable def radii29 : Fin (net 13 13).V → ℝ :=
  ![ (180451361106497 / 281474976710656 : ℝ),
    (7813201318910087 / 288230376151711744 : ℝ),
    (6373229341799747 / 576460752303423488 : ℝ),
    (6786800099227315 / 1152921504606846976 : ℝ),
    (8822502622751255 / 2305843009213693952 : ℝ),
    (1651798100760409 / 576460752303423488 : ℝ),
    (5522564748898645 / 2305843009213693952 : ℝ),
    (5067061573407815 / 2305843009213693952 : ℝ),
    (5067061573407549 / 2305843009213693952 : ℝ),
    (86290074201533 / 36028797018963968 : ℝ),
    (6607192403042281 / 2305843009213693952 : ℝ),
    (4411251311376861 / 1152921504606846976 : ℝ),
    (848350012403823 / 144115188075855872 : ℝ),
    (6373229341802711 / 576460752303423488 : ℝ),
    (7813201318910087 / 288230376151711744 : ℝ),
    (6373229341799747 / 576460752303423488 : ℝ),
    (6786800099227315 / 1152921504606846976 : ℝ),
    (8822502622751255 / 2305843009213693952 : ℝ),
    (1651798100760409 / 576460752303423488 : ℝ),
    (5522564748898645 / 2305843009213693952 : ℝ),
    (5067061573407815 / 2305843009213693952 : ℝ),
    (5067061573407549 / 2305843009213693952 : ℝ),
    (86290074201533 / 36028797018963968 : ℝ),
    (6607192403042281 / 2305843009213693952 : ℝ),
    (4411251311376861 / 1152921504606846976 : ℝ),
    (848350012403823 / 144115188075855872 : ℝ),
    (6373229341802711 / 576460752303423488 : ℝ),
    (1785150600609495 / 36028797018963968 : ℝ),
    (1785150600609495 / 36028797018963968 : ℝ) ]

/-- Branch-exit target in the repository's embedded class. The archived
certificate uses the immersed-ball class; embedding at the first endpoint
is a separate obligation in this stronger formulation. The radius vector is the frozen sigma-symmetrized binary64 vector,
not the original unsymmetrized Koebe vector. -/
def question_hub29EmbeddedBranchExit : Prop :=
    ∃ X : ℝ → Fin (net 13 13).V → Fin 4 → ℝ,
      ContinuousOn X (Set.Icc 470 491) ∧
      (∀ t ∈ Set.Icc (470 : ℝ) 491,
        FiniteRadius.IsRealization (net 13 13) (fun v => t*radii29 v) (X t)) ∧
      FiniteRadius.Embedded (net 13 13) (X 470) ∧
      FiniteRadius.Undented (net 13 13) (X 470) ∧
      FiniteRadius.VGP (net 13 13) (fun v => 470*radii29 v) ∧
      ¬ FiniteRadius.Neoconvex (net 13 13) (fun v => 491*radii29 v) (X 491)

/-- Concrete geometric projection of the frozen certificate. The signed
fan-count/degree bridge and the supported-body model remain proof obligations. -/
def conjecture_hub29CertificateProjection : Prop :=
  ∃ X : ℝ → Fin (net 13 13).V → Fin 4 → ℝ,
    ContinuousOn X (Set.Icc 470 491) ∧
    (∀ t ∈ Set.Icc (470 : ℝ) 491,
      FiniteRadius.IsRealization (net 13 13) (fun v => t*radii29 v) (X t)) ∧
    FiniteRadius.VGP (net 13 13) (fun v => 470*radii29 v) ∧
    Checkpoint.Geometry.PositiveHubCone (net 13 13) (X 470) ⟨0, by decide⟩ ∧
    Checkpoint.Geometry.NarrowHyperbolic (net 13 13) (X 470) ∧
    (∃ t : ℝ, (4225643087868723 / 8796093022208 : ℝ) < t ∧ t < (8451725980388557 / 17592186044416 : ℝ) ∧ X t ⟨1, by decide⟩ = X t ⟨14, by decide⟩) ∧
    (∃ p, Checkpoint.Geometry.GenericConePoint (net 13 13) (X 491) ⟨0, by decide⟩ p ∧
      Checkpoint.Geometry.coneCount (net 13 13) (X 491) ⟨0, by decide⟩ p = -1) ∧
    (∃ p, Checkpoint.Geometry.GenericConePoint (net 13 13) (X 491) ⟨0, by decide⟩ p ∧
      Checkpoint.Geometry.coneCount (net 13 13) (X 491) ⟨0, by decide⟩ p = 1)

end Checkpoint.Hubs

namespace Checkpoint.Suspensions

/-- R49–R52 narrow-class existence and uniqueness, Euclidean clause.
The current explicit link/support model still needs its paper-to-model bridge. -/
def conjecture_euclidean : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ r : Fin (FiniteRadius.bipyramid n).V → ℝ,
    (∀ v, 0 < r v) → Euclidean.VGP (FiniteRadius.bipyramid n) r →
    ∃ X, Euclidean.IsRealization (FiniteRadius.bipyramid n) r X ∧
      Checkpoint.Geometry.NarrowEuclidean (FiniteRadius.bipyramid n) X ∧
      ∀ Y, Euclidean.IsRealization (FiniteRadius.bipyramid n) r Y →
        Checkpoint.Geometry.NarrowEuclidean (FiniteRadius.bipyramid n) Y →
        Euclidean.Congruent (FiniteRadius.bipyramid n) X Y

/-- The corresponding hyperbolic clause; no degree restriction on n. -/
def conjecture_hyperbolic : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ r : Fin (FiniteRadius.bipyramid n).V → ℝ,
    (∀ v, 0 < r v) → FiniteRadius.VGP (FiniteRadius.bipyramid n) r →
    ∃ X, FiniteRadius.IsRealization (FiniteRadius.bipyramid n) r X ∧
      Checkpoint.Geometry.NarrowHyperbolic (FiniteRadius.bipyramid n) X ∧
      ∀ Y, FiniteRadius.IsRealization (FiniteRadius.bipyramid n) r Y →
        Checkpoint.Geometry.NarrowHyperbolic (FiniteRadius.bipyramid n) Y →
        FiniteRadius.Congruent (FiniteRadius.bipyramid n) X Y

def conjecture_rigidEuclidean : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ r : Fin (FiniteRadius.bipyramid n).V → ℝ,
    (∀ v, 0 < r v) → Euclidean.VGP (FiniteRadius.bipyramid n) r → ∀ X,
    Euclidean.IsRealization (FiniteRadius.bipyramid n) r X →
    Checkpoint.Geometry.NarrowEuclidean (FiniteRadius.bipyramid n) X →
    ∀ d, Euclidean.InfinitesimalFlex (FiniteRadius.bipyramid n) X d →
      ∃ a w : Fin 3 → ℝ, ∀ v, d v = a + Euclidean.cross w (X v)

def conjecture_rigidHyperbolic : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ r : Fin (FiniteRadius.bipyramid n).V → ℝ,
    (∀ v, 0 < r v) → FiniteRadius.VGP (FiniteRadius.bipyramid n) r → ∀ X,
    FiniteRadius.IsRealization (FiniteRadius.bipyramid n) r X →
    Checkpoint.Geometry.NarrowHyperbolic (FiniteRadius.bipyramid n) X → ∀ d : Fin (FiniteRadius.bipyramid n).V → Fin 4 → ℝ,
    (∀ v, mink (X v) (d v) = 0) →
    (∀ e ∈ (FiniteRadius.bipyramid n).edges,
      mink (d e.1) (X e.2) + mink (X e.1) (d e.2) = 0) →
      ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
        FixedSep.IsLorentzInfinitesimal A ∧ ∀ v, d v = Matrix.mulVec A (X v)

end Checkpoint.Suspensions

namespace FiniteRadius

theorem defectsToTurnings_of_radii
    (hK : conjecture_positiveDefectMapInjective)
    (hT : conjecture_radiiToTurningsNoninjective) :
    conjecture_defectsToTurningsNoninjective := by
  classical
  obtain ⟨N,hN,r,s,hrs,X,Y,hX,hY,hr,hs,hBX,hBY,hB⟩ := hT
  have hne : ∃ v, defect N r v ≠ defect N s v := by
    by_contra h
    push Not at h
    exact hrs (hK N hN r s hX.2.1 hY.2.1 h)
  exact ⟨N,hN,r,s,X,Y,hX,hY,hr,hs,hBX,hBY,hne,hB⟩

end FiniteRadius

namespace NonSP.Jessen

theorem isPrimeSixNet : net.IsPrimeSixNet := by
  unfold Net.IsPrimeSixNet Net.ClosedOriented Net.SphereLike Net.IsPrime
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem same_squared_edges (u : ℝ) : ∀ e ∈ net.edges,
    Euclidean.sqDist (placement u e.1) (placement u e.2) =
      Euclidean.sqDist (placement (1-u) e.1) (placement (1-u) e.2) := by
  intro e he
  have hE : ∀ e : Fin 12 × Fin 12, e ∈ net.edges ↔ e ∈
      [(0,1),(0,2),(0,4),(0,6),(0,8),(1,2),(1,5),(1,6),(1,7),(2,3),(2,7),(2,8),(3,7),(3,8),(3,9),(3,10),(4,6),(4,8),(4,10),(4,11),(5,6),(5,7),(5,9),(5,11),(6,11),(7,9),(8,10),(9,10),(9,11),(10,11)] := by
    intro ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> decide
  have he' := (hE e).mp he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
  rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [placement, Matrix.cons_val] <;>
    norm_num [Euclidean.sqDist, Euclidean.dot, Fin.sum_univ_succ,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

theorem same_edge_lengths (u : ℝ) : ∀ e ∈ net.edges,
    Euclidean.length (placement u e.1) (placement u e.2) =
      Euclidean.length (placement (1-u) e.1) (placement (1-u) e.2) := by
  intro e he
  exact congrArg Real.sqrt (same_squared_edges u e he)

theorem not_congruent_of_ne_half (u : ℝ) (hu : u ≠ 1/2) :
    ¬ Euclidean.Congruent net (placement u) (placement (1-u)) := by
  intro h
  have hd := h (0 : Fin 12) (3 : Fin 12)
  change Euclidean.sqDist ![0,1,u] ![0,1,-u] =
    Euclidean.sqDist ![0,1,1-u] ![0,1,-(1-u)] at hd
  norm_num [Euclidean.sqDist, Euclidean.dot, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hd
  apply hu
  nlinarith

theorem not_congruent : ¬ Euclidean.Congruent net (placement (1/3)) (placement (2/3)) := by
  convert not_congruent_of_ne_half (1/3) (by norm_num) using 1 <;> norm_num

/-- The family claim supplies precisely the missing geometric facts. -/
theorem nonuniqueness_of_family (h : conjecture_family) : NonSP.conjecture_nonSPNonuniqueness := by
  have hG := h (1/3) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨net, isPrimeSixNet.isSixNet,
    placement (1/3), placement (2/3), hG.1, ?_, ?_, not_congruent, hG.2.2.2⟩
  · convert hG.2.1 using 1 <;> norm_num
  · intro e he
    convert same_edge_lengths (1/3) e he using 1 <;> norm_num

end NonSP.Jessen

namespace Checkpoint.Hubs

theorem hub25_vertices : (net 11 11).V = 25 := rfl

theorem hub29_vertices : (net 13 13).V = 29 := rfl

set_option maxRecDepth 100000 in
theorem hub25_degree : (net 11 11).deg ⟨0, by decide⟩ = 22 := by decide

set_option maxRecDepth 100000 in
theorem hub29_degree : (net 13 13).deg ⟨0, by decide⟩ = 26 := by decide

set_option maxRecDepth 100000 in
theorem hub25_closed : (net 11 11).ClosedOriented := by
  unfold Net.ClosedOriented
  decide

set_option maxRecDepth 100000 in
theorem hub29_closed : (net 13 13).ClosedOriented := by
  unfold Net.ClosedOriented
  decide

end Checkpoint.Hubs
