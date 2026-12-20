import Packing.Octahedron.SchurDerivative
import Mathlib

/-!
# The local completion graph (lemma C8, algebraic germ)

The Schur coordinates `schurVecJ e (x, A) = schurVec e x A` are `C¹` in the joint
variable where `det P ≠ 0` (polynomial entries, `det` and `adjugate` as finite sums
and products, inverse entries by `Matrix.inv_def`), hence strictly differentiable,
and the `A`-block of the joint derivative is `2 galeM` (`fderiv_schurVecJ_snd`).  At a
point with `det P ≠ 0`, `schurVec = 0`, and `det galeM ≠ 0`, Mathlib's implicit
function theorem in product form (`ImplicitFunctionData`, left map `schurVecJ e`,
right map `Prod.fst`) gives the local completion map `completionMap`: base value `A`,
`schurVec e x' (completionMap x') = 0` near `x`, the graph characterization of all
nearby zeros (`schurVec_eq_zero_iff_completionMap`, `completionGraph_rect`), and `C¹`
regularity.  Hypotheses supplied, not derived: the block split `e`, `det P ≠ 0`, and
C7's `det galeM ≠ 0`.
-/

namespace Packing.Octahedron

open Matrix

noncomputable section

/-! ## Joint smoothness of the Schur entries in `(x, A)` -/

section jointSmooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem contDiffAt_finset_sum' {ι : Type*} (u : Finset ι) (f : ι → X → ℝ) (x₀ : X)
    (h : ∀ i ∈ u, ContDiffAt ℝ 1 (f i) x₀) :
    ContDiffAt ℝ 1 (fun y => ∑ i ∈ u, f i y) x₀ :=
  ContDiffAt.sum h

theorem contDiffAt_finset_prod' {ι : Type*} (u : Finset ι) (f : ι → X → ℝ) (x₀ : X)
    (h : ∀ i ∈ u, ContDiffAt ℝ 1 (f i) x₀) :
    ContDiffAt ℝ 1 (fun y => ∏ i ∈ u, f i y) x₀ := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem contDiffAt_det_of_entries {n : Type*} [Fintype n] [DecidableEq n]
    (M : X → Matrix n n ℝ) (x₀ : X) (h : ∀ a b, ContDiffAt ℝ 1 (fun y => M y a b) x₀) :
    ContDiffAt ℝ 1 (fun y => (M y).det) x₀ := by
  simp_rw [Matrix.det_apply']
  apply contDiffAt_finset_sum'
  intro σ _
  apply ContDiffAt.mul contDiffAt_const
  apply contDiffAt_finset_prod'
  intro i _
  exact h (σ i) i

theorem contDiffAt_adjugate_of_entries {n : Type*} [Fintype n] [DecidableEq n]
    (M : X → Matrix n n ℝ) (x₀ : X) (h : ∀ a b, ContDiffAt ℝ 1 (fun y => M y a b) x₀) (i j : n) :
    ContDiffAt ℝ 1 (fun y => (M y).adjugate i j) x₀ := by
  simp_rw [Matrix.adjugate_apply]
  apply contDiffAt_det_of_entries
  intro a b
  by_cases hab : a = j
  · simp only [Matrix.updateRow_apply, hab, if_true]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_apply, hab, if_false]
    exact h a b

theorem contDiffAt_inv_of_entries {n : Type*} [Fintype n] [DecidableEq n]
    (M : X → Matrix n n ℝ) (x₀ : X) (h : ∀ a b, ContDiffAt ℝ 1 (fun y => M y a b) x₀)
    (hdet : (M x₀).det ≠ 0) (i j : n) :
    ContDiffAt ℝ 1 (fun y => (M y)⁻¹ i j) x₀ := by
  have hrep : ∀ y, (M y)⁻¹ i j = ((M y).det)⁻¹ * (M y).adjugate i j := by
    intro y
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  simp_rw [hrep]
  exact ((contDiffAt_det_of_entries M x₀ h).inv hdet).mul
    (contDiffAt_adjugate_of_entries M x₀ h i j)

end jointSmooth

section jointSchur

/-- The joint variable `(x, A)`. -/
abbrev JointParams := (OctVertex → ℝ) × OppositeParams

variable (e : BlockSplit)

/-- The Schur coordinates as a function of `(x, A)`. -/
def schurVecJ : JointParams → Fin 3 → ℝ := fun xA => schurVec e xA.1 xA.2

theorem contDiffAt_normalizedGram_entryJ (u v : OctVertex) (p₀ : JointParams) :
    ContDiffAt ℝ 1 (fun p : JointParams => normalizedGram p.1 p.2 u v) p₀ := by
  have hxu : ContDiffAt ℝ 1 (fun p : JointParams => p.1 u) p₀ :=
    (contDiffAt_apply ℝ ℝ u p₀.1).comp p₀ contDiffAt_fst
  have hxv : ContDiffAt ℝ 1 (fun p : JointParams => p.1 v) p₀ :=
    (contDiffAt_apply ℝ ℝ v p₀.1).comp p₀ contDiffAt_fst
  have hAu : ContDiffAt ℝ 1 (fun p : JointParams => p.2 u.1) p₀ :=
    (contDiffAt_apply ℝ ℝ u.1 p₀.2).comp p₀ contDiffAt_snd
  unfold normalizedGram
  by_cases huv : u = v
  · have hfun : (fun p : JointParams =>
        if u = v then 1 - p.1 u ^ 2 else if u.1 = v.1 then p.2 u.1 - 3 - p.1 u * p.1 v
          else -1 - p.1 u * p.1 v) = fun p => 1 - p.1 u ^ 2 := by
      funext p; rw [if_pos huv]
    rw [hfun]
    exact contDiffAt_const.sub (hxu.pow 2)
  · by_cases hp : u.1 = v.1
    · have hfun : (fun p : JointParams =>
          if u = v then 1 - p.1 u ^ 2 else if u.1 = v.1 then p.2 u.1 - 3 - p.1 u * p.1 v
            else -1 - p.1 u * p.1 v) = fun p => p.2 u.1 - 3 - p.1 u * p.1 v := by
        funext p; rw [if_neg huv, if_pos hp]
      rw [hfun]
      exact (hAu.sub contDiffAt_const).sub (hxu.mul hxv)
    · have hfun : (fun p : JointParams =>
          if u = v then 1 - p.1 u ^ 2 else if u.1 = v.1 then p.2 u.1 - 3 - p.1 u * p.1 v
            else -1 - p.1 u * p.1 v) = fun p => -1 - p.1 u * p.1 v := by
        funext p; rw [if_neg huv, if_neg hp]
      rw [hfun]
      exact contDiffAt_const.sub (hxu.mul hxv)

theorem contDiffAt_blockP_entryJ (a b : Fin 4) (p₀ : JointParams) :
    ContDiffAt ℝ 1 (fun p : JointParams => blockP e p.1 p.2 a b) p₀ :=
  contDiffAt_normalizedGram_entryJ _ _ p₀

theorem contDiffAt_blockQ_entryJ (a : Fin 4) (b : Fin 2) (p₀ : JointParams) :
    ContDiffAt ℝ 1 (fun p : JointParams => blockQ e p.1 p.2 a b) p₀ :=
  contDiffAt_normalizedGram_entryJ _ _ p₀

theorem contDiffAt_blockR_entryJ (a b : Fin 2) (p₀ : JointParams) :
    ContDiffAt ℝ 1 (fun p : JointParams => blockR e p.1 p.2 a b) p₀ :=
  contDiffAt_normalizedGram_entryJ _ _ p₀

theorem contDiffAt_blockPinv_entryJ (p₀ : JointParams) (hP : (blockP e p₀.1 p₀.2).det ≠ 0)
    (a b : Fin 4) : ContDiffAt ℝ 1 (fun p : JointParams => (blockP e p.1 p.2)⁻¹ a b) p₀ :=
  contDiffAt_inv_of_entries (fun p : JointParams => blockP e p.1 p.2) p₀
    (fun a b => contDiffAt_blockP_entryJ e a b p₀) hP a b

theorem contDiffAt_schurMap_entryJ (p₀ : JointParams) (hP : (blockP e p₀.1 p₀.2).det ≠ 0)
    (k l : Fin 2) : ContDiffAt ℝ 1 (fun p : JointParams => schurMap e p.1 p.2 k l) p₀ := by
  simp_rw [schurMap_entry_eq]
  apply (contDiffAt_blockR_entryJ e k l p₀).sub
  apply contDiffAt_finset_sum'
  intro b _
  apply ContDiffAt.mul _ (contDiffAt_blockQ_entryJ e b l p₀)
  apply contDiffAt_finset_sum'
  intro a _
  exact (contDiffAt_blockQ_entryJ e a k p₀).mul (contDiffAt_blockPinv_entryJ e p₀ hP a b)

/-- The joint Schur map is `C¹` where `det P ≠ 0`. -/
theorem contDiffAt_schurVecJ (p₀ : JointParams) (hP : (blockP e p₀.1 p₀.2).det ≠ 0) :
    ContDiffAt ℝ 1 (schurVecJ e) p₀ := by
  rw [contDiffAt_pi]
  intro k
  fin_cases k <;> simp only [schurVecJ, schurVec] <;> exact contDiffAt_schurMap_entryJ e p₀ hP _ _

/-- `det P ≠ 0` persists on a neighborhood of `(x, A)`. -/
theorem eventually_det_blockP_ne (p₀ : JointParams) (hP : (blockP e p₀.1 p₀.2).det ≠ 0) :
    ∀ᶠ p : JointParams in nhds p₀, (blockP e p.1 p.2).det ≠ 0 :=
  (contDiffAt_det_of_entries (fun p : JointParams => blockP e p.1 p.2) p₀
    (fun a b => contDiffAt_blockP_entryJ e a b p₀)).continuousAt.eventually_ne hP

/-- The joint strict derivative. -/
theorem hasStrictFDerivAt_schurVecJ (p₀ : JointParams) (hP : (blockP e p₀.1 p₀.2).det ≠ 0) :
    HasStrictFDerivAt (schurVecJ e) (fderiv ℝ (schurVecJ e) p₀) p₀ :=
  (contDiffAt_schurVecJ e p₀ hP).hasStrictFDerivAt one_ne_zero

/-- The `A`-block of the joint derivative is `2 · galeM`: composing with `A ↦ (x, A)`. -/
theorem fderiv_schurVecJ_snd (x : OctVertex → ℝ) (A : OppositeParams)
    (hP : (blockP e x A).det ≠ 0) (dA : OppositeParams) :
    fderiv ℝ (schurVecJ e) (x, A) ((0 : OctVertex → ℝ), dA) =
      (Matrix.of fun k i => 2 * galeM e x A k i) *ᵥ dA := by
  have hJ := (hasStrictFDerivAt_schurVecJ e (x, A) hP).hasFDerivAt
  have hinc : HasFDerivAt (fun A' : OppositeParams => ((x, A') : JointParams))
      (ContinuousLinearMap.inr ℝ (OctVertex → ℝ) OppositeParams) A :=
    (hasFDerivAt_const x A).prodMk (hasFDerivAt_id A)
  have hcomp := hJ.comp A hinc
  have hA := hasFDerivAt_schurVec e x A hP
  have huniq := hcomp.unique hA
  have := congrArg (fun L => L dA) huniq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] at this
  exact this

end jointSchur

/-! ## The implicit-function data and the local completion map (lemma C8) -/

section ift

variable (e : BlockSplit)

/-- The joint derivative at `(x, A)`. -/
def jointDeriv (x : OctVertex → ℝ) (A : OppositeParams) : JointParams →L[ℝ] (Fin 3 → ℝ) :=
  fderiv ℝ (schurVecJ e) (x, A)

/-- The derivative matrix `2 galeM`. -/
def twoGaleM (x : OctVertex → ℝ) (A : OppositeParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k i => 2 * galeM e x A k i

theorem det_twoGaleM (x : OctVertex → ℝ) (A : OppositeParams) :
    (twoGaleM e x A).det = 8 * (galeM e x A).det := det_two_galeM e x A

theorem det_twoGaleM_ne_zero (x : OctVertex → ℝ) (A : OppositeParams) (hM : (galeM e x A).det ≠ 0) :
    (twoGaleM e x A).det ≠ 0 := by
  rw [det_twoGaleM]; exact mul_ne_zero (by norm_num) hM

theorem jointDeriv_snd (x : OctVertex → ℝ) (A : OppositeParams) (hP : (blockP e x A).det ≠ 0)
    (dA : OppositeParams) : jointDeriv e x A (0, dA) = twoGaleM e x A *ᵥ dA :=
  fderiv_schurVecJ_snd e x A hP dA

theorem jointDeriv_split (x : OctVertex → ℝ) (A : OppositeParams) (hP : (blockP e x A).det ≠ 0)
    (ξ : OctVertex → ℝ) (η : OppositeParams) :
    jointDeriv e x A (ξ, η) = jointDeriv e x A (ξ, 0) + twoGaleM e x A *ᵥ η := by
  have h : ((ξ, η) : JointParams) = (ξ, 0) + (0, η) := by simp
  rw [h, map_add, jointDeriv_snd e x A hP]

/-- Surjectivity of the joint derivative when `det galeM ≠ 0`. -/
theorem jointDeriv_surjective (x : OctVertex → ℝ) (A : OppositeParams) (hP : (blockP e x A).det ≠ 0)
    (hM : (galeM e x A).det ≠ 0) : Function.Surjective (jointDeriv e x A) := by
  intro y
  have hdet := det_twoGaleM_ne_zero e x A hM
  refine ⟨(0, (twoGaleM e x A)⁻¹ *ᵥ y), ?_⟩
  rw [jointDeriv_snd e x A hP, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

theorem twoGaleM_mulVec_eq_zero (x : OctVertex → ℝ) (A : OppositeParams) (hM : (galeM e x A).det ≠ 0)
    {η : OppositeParams} (h : twoGaleM e x A *ᵥ η = 0) : η = 0 := by
  have hdet := det_twoGaleM_ne_zero e x A hM
  have := congrArg (fun v => (twoGaleM e x A)⁻¹ *ᵥ v) h
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)] using this

/-- The kernels of the joint derivative and of the projection to `x` are complementary. -/
theorem isCompl_ker_jointDeriv (x : OctVertex → ℝ) (A : OppositeParams) (hP : (blockP e x A).det ≠ 0)
    (hM : (galeM e x A).det ≠ 0) :
    IsCompl (jointDeriv e x A).ker (ContinuousLinearMap.fst ℝ (OctVertex → ℝ) OppositeParams).ker := by
  have hdet := det_twoGaleM_ne_zero e x A hM
  rw [isCompl_iff]
  constructor
  · rw [Submodule.disjoint_def]
    rintro ⟨ξ, η⟩ hp hq
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hp hq
    have hξ : ξ = 0 := by simpa using hq
    subst hξ
    rw [jointDeriv_snd e x A hP] at hp
    rw [twoGaleM_mulVec_eq_zero e x A hM hp]
    rfl
  · rw [codisjoint_iff, eq_top_iff]
    rintro ⟨ξ, η⟩ -
    set η₁ : OppositeParams := -((twoGaleM e x A)⁻¹ *ᵥ jointDeriv e x A (ξ, 0)) with hη₁
    have h1 : ((ξ, η₁) : JointParams) ∈ (jointDeriv e x A).ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, jointDeriv_split e x A hP, hη₁,
        Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
      simp
    have h2 : ((0, η - η₁) : JointParams) ∈
        (ContinuousLinearMap.fst ℝ (OctVertex → ℝ) OppositeParams).ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; rfl
    have hsum : ((ξ, η) : JointParams) = (ξ, η₁) + (0, η - η₁) := by simp
    rw [hsum]
    exact Submodule.add_mem_sup h1 h2

/-- C8's implicit-function data at `(x, A)` with `det P ≠ 0` and `det galeM ≠ 0`. -/
def schurIFT (x : OctVertex → ℝ) (A : OppositeParams) (hP : (blockP e x A).det ≠ 0)
    (hM : (galeM e x A).det ≠ 0) :
    ImplicitFunctionData ℝ JointParams (Fin 3 → ℝ) (OctVertex → ℝ) where
  leftFun := schurVecJ e
  leftDeriv := jointDeriv e x A
  rightFun := Prod.fst
  rightDeriv := ContinuousLinearMap.fst ℝ (OctVertex → ℝ) OppositeParams
  pt := (x, A)
  hasStrictFDerivAt_leftFun := hasStrictFDerivAt_schurVecJ e (x, A) hP
  hasStrictFDerivAt_rightFun := hasStrictFDerivAt_fst
  range_leftDeriv := LinearMap.range_eq_top.mpr (jointDeriv_surjective e x A hP hM)
  range_rightDeriv := LinearMap.range_eq_top.mpr fun ξ => ⟨(ξ, 0), rfl⟩
  isCompl_ker := isCompl_ker_jointDeriv e x A hP hM

/-- The local completion map `x' ↦ a(x')`: the second component of the implicit function at
level `0`. -/
def completionMap (x : OctVertex → ℝ) (A : OppositeParams) (hP : (blockP e x A).det ≠ 0)
    (hM : (galeM e x A).det ≠ 0) : (OctVertex → ℝ) → OppositeParams :=
  fun x' => ((schurIFT e x A hP hM).implicitFunction 0 x').2

theorem schurIFT_leftFun_pt (x : OctVertex → ℝ) (A : OppositeParams) (hP : (blockP e x A).det ≠ 0)
    (hM : (galeM e x A).det ≠ 0) (h0 : schurVec e x A = 0) :
    (schurIFT e x A hP hM).leftFun (schurIFT e x A hP hM).pt = 0 := h0

/-- At the base point the completion map returns `A`. -/
theorem completionMap_base (x : OctVertex → ℝ) (A : OppositeParams) (hP : (blockP e x A).det ≠ 0)
    (hM : (galeM e x A).det ≠ 0) (h0 : schurVec e x A = 0) : completionMap e x A hP hM x = A := by
  have key := (schurIFT e x A hP hM).implicitFunction_apply_image.self_of_nhds
  rw [schurIFT_leftFun_pt e x A hP hM h0] at key
  have : (schurIFT e x A hP hM).implicitFunction 0 x = (x, A) := key
  unfold completionMap
  rw [this]

/-- Near `x`, the completion map solves `schurVec = 0` and the implicit function has first
component `x'`. -/
theorem schurVec_completionMap (x : OctVertex → ℝ) (A : OppositeParams) (hP : (blockP e x A).det ≠ 0)
    (hM : (galeM e x A).det ≠ 0) (h0 : schurVec e x A = 0) :
    ∀ᶠ x' in nhds x, schurVec e x' (completionMap e x A hP hM x') = 0 ∧
      ((schurIFT e x A hP hM).implicitFunction 0 x').1 = x' := by
  set φ := schurIFT e x A hP hM with hφ
  have hpt : φ.prodFun φ.pt = ((0 : Fin 3 → ℝ), x) := by
    rw [ImplicitFunctionData.prodFun_apply, schurIFT_leftFun_pt e x A hP hM h0]
    rfl
  have hL := φ.leftFun_implicitFunction
  have hR := φ.rightFun_implicitFunction
  rw [hpt] at hL hR
  have ht : Filter.Tendsto (fun x' : OctVertex → ℝ => (((0 : Fin 3 → ℝ), x') : (Fin 3 → ℝ) × (OctVertex → ℝ)))
      (nhds x) (nhds ((0 : Fin 3 → ℝ), x)) :=
    (continuous_const.prodMk continuous_id).tendsto x
  filter_upwards [ht.eventually hL, ht.eventually hR] with x' h1 h2
  refine ⟨?_, h2⟩
  have hsplit : φ.implicitFunction 0 x' = (x', completionMap e x A hP hM x') := by
    ext1
    · exact h2
    · rfl
  have h1' : schurVecJ e (φ.implicitFunction 0 x') = 0 := h1
  rw [hsplit] at h1'
  exact h1'

/-- The graph characterization: near `(x, A)`, `schurVec = 0` exactly on the graph of the
completion map. -/
theorem schurVec_eq_zero_iff_completionMap (x : OctVertex → ℝ) (A : OppositeParams)
    (hP : (blockP e x A).det ≠ 0) (hM : (galeM e x A).det ≠ 0) (h0 : schurVec e x A = 0) :
    ∀ᶠ p : JointParams in nhds (x, A),
      schurVec e p.1 p.2 = 0 ↔ p.2 = completionMap e x A hP hM p.1 := by
  set φ := schurIFT e x A hP hM with hφ
  have hiff := φ.leftFun_eq_iff_implicitFunction
  have hev := schurVec_completionMap e x A hP hM h0
  have hfst : Filter.Tendsto (Prod.fst : JointParams → OctVertex → ℝ) (nhds (x, A)) (nhds x) :=
    continuous_fst.tendsto (x, A)
  filter_upwards [hiff, hfst.eventually hev] with p h1 h2
  rw [schurIFT_leftFun_pt e x A hP hM h0] at h1
  constructor
  · intro hz
    have hp : φ.implicitFunction 0 p.1 = p := h1.mp hz
    have := congrArg Prod.snd hp
    exact this.symm
  · intro hc
    apply h1.mpr
    ext1
    · exact h2.2
    · exact hc.symm

/-- The completion map is differentiable (hence continuous) at `x`. -/
theorem differentiableAt_completionMap (x : OctVertex → ℝ) (A : OppositeParams)
    (hP : (blockP e x A).det ≠ 0) (hM : (galeM e x A).det ≠ 0) (h0 : schurVec e x A = 0) :
    DifferentiableAt ℝ (completionMap e x A hP hM) x := by
  have hd := (schurIFT e x A hP hM).differentiableAt_implicitFunction
  rw [schurIFT_leftFun_pt e x A hP hM h0] at hd
  exact hd.snd

theorem continuousAt_completionMap (x : OctVertex → ℝ) (A : OppositeParams)
    (hP : (blockP e x A).det ≠ 0) (hM : (galeM e x A).det ≠ 0) (h0 : schurVec e x A = 0) :
    ContinuousAt (completionMap e x A hP hM) x :=
  (differentiableAt_completionMap e x A hP hM h0).continuousAt

/-- The completion map is `C¹` at `x` (Mathlib's `contDiffAt_implicitFunction`). -/
theorem contDiffAt_completionMap (x : OctVertex → ℝ) (A : OppositeParams)
    (hP : (blockP e x A).det ≠ 0) (hM : (galeM e x A).det ≠ 0) (h0 : schurVec e x A = 0) :
    ContDiffAt ℝ 1 (completionMap e x A hP hM) x := by
  set φ := schurIFT e x A hP hM with hφ
  have hl : ContDiffAt ℝ 1 φ.leftFun φ.pt := contDiffAt_schurVecJ e (x, A) hP
  have hr : ContDiffAt ℝ 1 φ.rightFun φ.pt := contDiffAt_fst
  have hu := φ.contDiffAt_implicitFunction hl hr one_ne_zero
  have hpt : φ.prodFun φ.pt = ((0 : Fin 3 → ℝ), x) := by
    rw [ImplicitFunctionData.prodFun_apply, schurIFT_leftFun_pt e x A hP hM h0]
    rfl
  rw [hpt] at hu
  have hinc : ContDiffAt ℝ 1 (fun x' : OctVertex → ℝ => (((0 : Fin 3 → ℝ), x') : (Fin 3 → ℝ) × (OctVertex → ℝ))) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have hcomp := hu.comp x hinc
  exact hcomp.snd

/-- C8's rectangular form: neighborhoods `U` of `x` and `W` of `A` on which the zeros of the
Schur map are exactly the graph of the completion map. -/
theorem completionGraph_rect (x : OctVertex → ℝ) (A : OppositeParams)
    (hP : (blockP e x A).det ≠ 0) (hM : (galeM e x A).det ≠ 0) (h0 : schurVec e x A = 0) :
    ∃ U ∈ nhds x, ∃ W ∈ nhds A, ∀ x' ∈ U, ∀ A' ∈ W,
      (schurVec e x' A' = 0 ↔ A' = completionMap e x A hP hM x') := by
  have h := schurVec_eq_zero_iff_completionMap e x A hP hM h0
  rw [Filter.eventually_iff, mem_nhds_prod_iff] at h
  obtain ⟨U, hU, W, hW, hsub⟩ := h
  exact ⟨U, hU, W, hW, fun x' hx' A' hA' => hsub (Set.mk_mem_prod hx' hA')⟩

end ift

end

end Packing.Octahedron
