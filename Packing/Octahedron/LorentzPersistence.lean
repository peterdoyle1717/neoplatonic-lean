import Packing.Octahedron.RegularOpen
import Packing.Octahedron.InertiaCount
import Mathlib

/-!
# Lorentz-signature persistence on the Schur zero locus

Generic part: the map `Φ (M, K) = Mᵀ J M + (K - Kᵀ)` on pairs of `4 × 4` real matrices is a
submersion onto all matrices at `(M₀, 0)` with `M₀` invertible (the first summand's derivative
covers the symmetric matrices, the second the antisymmetric ones), so a symmetric matrix depending
continuously on a parameter and equal to `M₀ᵀ J M₀` at the base parameter is `Mᵀ J M + (K - Kᵀ)`
nearby, and symmetry forces `K - Kᵀ = 0` (`eventually_exists_congrJ`).
-/

namespace Packing.Octahedron

open Topology Filter Matrix

noncomputable section

section generic

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- `4 × 4` real matrices. -/
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-- The congruence `M ↦ Mᵀ J M`. -/
def congrJ (M : Mat4) : Mat4 := Mᵀ * lorentzJ * M

theorem lorentzJ_transpose : lorentzJᵀ = lorentzJ := by
  simp [lorentzJ, diagonal_transpose]

theorem lorentzJ_mul_self : lorentzJ * lorentzJ = 1 := by
  rw [lorentzJ, diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal]

theorem congrJ_transpose (M : Mat4) : (congrJ M)ᵀ = congrJ M := by
  simp [congrJ, lorentzJ_transpose, Matrix.mul_assoc]

theorem det_lorentzJ : lorentzJ.det = -1 := by
  rw [lorentzJ, det_diagonal, Fin.prod_univ_four]
  simp

theorem det_congrJ (M : Mat4) : (congrJ M).det = -(M.det) ^ 2 := by
  rw [congrJ, det_mul, det_mul, det_transpose, det_lorentzJ]; ring

/-- `(M, N) ↦ Mᵀ J N`, bilinear. -/
def congrBilLin : Mat4 →ₗ[ℝ] Mat4 →ₗ[ℝ] Mat4 :=
  LinearMap.mk₂ ℝ (fun M N => Mᵀ * lorentzJ * N)
    (fun M M' N => by simp [transpose_add, Matrix.add_mul])
    (fun c M N => by simp [transpose_smul])
    (fun M N N' => by simp [Matrix.mul_add])
    (fun c M N => by simp)

/-- The bilinear map made continuous in both arguments (finite dimension). -/
def congrBil : Mat4 →L[ℝ] Mat4 →L[ℝ] Mat4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => LinearMap.toContinuousLinearMap (congrBilLin M)
      map_add' := fun M M' => by ext N; simp [congrBilLin]
      map_smul' := fun c M => by ext N; simp [congrBilLin] }

theorem congrBil_apply (M N : Mat4) : congrBil M N = Mᵀ * lorentzJ * N := by
  simp [congrBil, congrBilLin]

theorem isBoundedBilinearMap_congrBil :
    IsBoundedBilinearMap ℝ (fun p : Mat4 × Mat4 => congrBil p.1 p.2) :=
  congrBil.isBoundedBilinearMap

/-- The derivative of the congruence map at `M₀`. -/
def congrDeriv (M₀ : Mat4) : Mat4 →L[ℝ] Mat4 :=
  isBoundedBilinearMap_congrBil.deriv (M₀, M₀) ∘L
    (ContinuousLinearMap.id ℝ Mat4).prod (ContinuousLinearMap.id ℝ Mat4)

theorem congrDeriv_apply (M₀ N : Mat4) :
    congrDeriv M₀ N = M₀ᵀ * lorentzJ * N + Nᵀ * lorentzJ * M₀ := by
  simp [congrDeriv, IsBoundedBilinearMap.deriv_apply, congrBil_apply]

theorem hasStrictFDerivAt_congrJ (M₀ : Mat4) : HasStrictFDerivAt congrJ (congrDeriv M₀) M₀ := by
  have h : HasStrictFDerivAt (fun p : Mat4 × Mat4 => congrBil p.1 p.2)
      (isBoundedBilinearMap_congrBil.deriv (M₀, M₀)) ((fun M : Mat4 => (M, M)) M₀) :=
    isBoundedBilinearMap_congrBil.hasStrictFDerivAt (M₀, M₀)
  have hd : HasStrictFDerivAt (fun M : Mat4 => (M, M))
      ((ContinuousLinearMap.id ℝ Mat4).prod (ContinuousLinearMap.id ℝ Mat4)) M₀ :=
    (hasStrictFDerivAt_id M₀).prodMk (hasStrictFDerivAt_id M₀)
  refine (HasStrictFDerivAt.comp (g := fun p : Mat4 × Mat4 => congrBil p.1 p.2)
    (f := fun M : Mat4 => (M, M)) M₀ h hd).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun M => ?_)
  simp [congrJ, congrBil_apply]

/-- `K ↦ K - Kᵀ` as a continuous linear map. -/
def antisym : Mat4 →L[ℝ] Mat4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun K => K - Kᵀ
      map_add' := fun K K' => by rw [transpose_add]; abel
      map_smul' := fun c K => by rw [transpose_smul, smul_sub]; rfl }

theorem antisym_apply (K : Mat4) : antisym K = K - Kᵀ := by simp [antisym]

/-- The submersion `Φ (M, K) = Mᵀ J M + (K - Kᵀ)`. -/
def phiJ (p : Mat4 × Mat4) : Mat4 := congrJ p.1 + antisym p.2

/-- The derivative of `Φ` at `(M₀, 0)`. -/
def phiDeriv (M₀ : Mat4) : Mat4 × Mat4 →L[ℝ] Mat4 :=
  congrDeriv M₀ ∘L ContinuousLinearMap.fst ℝ Mat4 Mat4 + antisym ∘L ContinuousLinearMap.snd ℝ Mat4 Mat4

theorem hasStrictFDerivAt_phiJ (M₀ : Mat4) : HasStrictFDerivAt phiJ (phiDeriv M₀) (M₀, 0) := by
  have h1 : HasStrictFDerivAt (fun p : Mat4 × Mat4 => congrJ p.1)
      (congrDeriv M₀ ∘L ContinuousLinearMap.fst ℝ Mat4 Mat4) (M₀, 0) :=
    (hasStrictFDerivAt_congrJ M₀).comp (M₀, (0 : Mat4)) hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun p : Mat4 × Mat4 => antisym p.2)
      (antisym ∘L ContinuousLinearMap.snd ℝ Mat4 Mat4) (M₀, 0) :=
    antisym.hasStrictFDerivAt.comp (M₀, (0 : Mat4)) hasStrictFDerivAt_snd
  exact h1.add h2

/-- Surjectivity of the derivative of `Φ` at `(M₀, 0)` with `M₀` invertible. -/
theorem range_phiDeriv {M₀ : Mat4} (hM : M₀.det ≠ 0) :
    LinearMap.range ((phiDeriv M₀ : Mat4 × Mat4 →L[ℝ] Mat4) : Mat4 × Mat4 →ₗ[ℝ] Mat4) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro Y
  have hunit : IsUnit M₀ᵀ.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.2 hM
  set S : Mat4 := (1 / 2 : ℝ) • (Y + Yᵀ) with hSdef
  set A : Mat4 := (1 / 2 : ℝ) • (Y - Yᵀ) with hAdef
  have hS : Sᵀ = S := by rw [hSdef, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hA : Aᵀ = -A := by
    rw [hAdef, transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]
  refine ⟨((1 / 2 : ℝ) • (lorentzJ * (M₀ᵀ)⁻¹ * S), (1 / 2 : ℝ) • A), ?_⟩
  show phiDeriv M₀ _ = Y
  simp only [phiDeriv, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', antisym_apply, congrDeriv_apply]
  have h1 : M₀ᵀ * lorentzJ * ((1 / 2 : ℝ) • (lorentzJ * (M₀ᵀ)⁻¹ * S)) = (1 / 2 : ℝ) • S := by
    rw [Matrix.mul_smul]; congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc lorentzJ lorentzJ, lorentzJ_mul_self, Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
  have h2 : ((1 / 2 : ℝ) • (lorentzJ * (M₀ᵀ)⁻¹ * S))ᵀ * lorentzJ * M₀ = (1 / 2 : ℝ) • S := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul]; congr 1
    rw [transpose_mul, transpose_mul, hS, transpose_nonsing_inv, transpose_transpose,
      lorentzJ_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc lorentzJ lorentzJ, lorentzJ_mul_self, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM), Matrix.mul_one]
  have h3 : (1 / 2 : ℝ) • A - ((1 / 2 : ℝ) • A)ᵀ = A := by
    rw [transpose_smul, hA, smul_neg, sub_neg_eq_add, ← two_smul ℝ ((1 / 2 : ℝ) • A), smul_smul]
    norm_num
  rw [h1, h2, h3, ← two_smul ℝ ((1 / 2 : ℝ) • S), smul_smul]
  norm_num
  rw [hSdef, hAdef, ← smul_add]
  have : Y + Yᵀ + (Y - Yᵀ) = (2 : ℝ) • Y := by rw [two_smul]; abel
  rw [this, smul_smul]; norm_num

/-- A symmetric matrix depending continuously on a parameter, equal to `M₀ᵀ J M₀` with `M₀`
invertible at the base parameter, is `Mᵀ J M` with `M` invertible near the base parameter. -/
theorem eventually_exists_congrJ {M₀ : Mat4} (hM : M₀.det ≠ 0) {α : Type*} [TopologicalSpace α]
    {X : α → Mat4} {a₀ : α} (hX : ContinuousAt X a₀) (hsymm : ∀ a, (X a)ᵀ = X a)
    (h₀ : X a₀ = congrJ M₀) :
    ∀ᶠ a in 𝓝 a₀, ∃ M : Mat4, M.det ≠ 0 ∧ X a = congrJ M := by
  haveI : CompleteSpace Mat4 := FiniteDimensional.complete ℝ Mat4
  have hmap := (hasStrictFDerivAt_phiJ M₀).map_nhds_eq_of_surj (range_phiDeriv hM)
  have hdet : {p : Mat4 × Mat4 | p.1.det ≠ 0} ∈ 𝓝 (M₀, (0 : Mat4)) :=
    (continuous_fst.matrix_det).continuousAt.eventually_ne hM
  have himg : phiJ '' {p : Mat4 × Mat4 | p.1.det ≠ 0} ∈ 𝓝 (phiJ (M₀, 0)) := by
    rw [← hmap]; exact Filter.image_mem_map hdet
  have hphi0 : phiJ (M₀, 0) = X a₀ := by
    simp [phiJ, antisym_apply, h₀]
  rw [hphi0] at himg
  have hev : ∀ᶠ a in 𝓝 a₀, X a ∈ phiJ '' {p : Mat4 × Mat4 | p.1.det ≠ 0} := hX himg
  filter_upwards [hev] with a ha
  obtain ⟨⟨M, K⟩, hMdet, hMeq⟩ := ha
  refine ⟨M, hMdet, ?_⟩
  have hsymK : K - Kᵀ = 0 := by
    have h1 : X a = congrJ M + (K - Kᵀ) := by rw [← hMeq]; simp [phiJ, antisym_apply]
    have h2 := congrArg transpose h1
    rw [hsymm a, transpose_add, congrJ_transpose, transpose_sub, transpose_transpose] at h2
    have h3 : K - Kᵀ = Kᵀ - K := by
      have := h1.symm.trans h2
      exact add_left_cancel this
    have h4 : (2 : ℝ) • (K - Kᵀ) = 0 := by rw [two_smul]; nth_rewrite 2 [h3]; abel
    exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
  have h1 : X a = congrJ M + (K - Kᵀ) := by rw [← hMeq]; simp [phiJ, antisym_apply]
  rw [h1, hsymK, add_zero]

end generic


section application

variable (e : BlockSplit) (x : OctVertex → ℝ) (A : OppositeParams)

theorem blockR_symm : (blockR e x A)ᵀ = blockR e x A := by
  ext i j
  simp only [transpose_apply, blockR, submatrix_apply, Function.comp]
  exact (normalizedGram_symm x A).apply _ _

theorem schurMap_symm : (schurMap e x A)ᵀ = schurMap e x A := by
  simp [schurMap, transpose_sub, transpose_mul, blockR_symm, transpose_nonsing_inv, blockP_symm,
    Matrix.mul_assoc]

/-- The locus condition `schurVec = 0` gives `schurMap = 0` (the missing entry by symmetry). -/
theorem schurMap_eq_zero_of_schurVec (h : schurVec e x A = 0) : schurMap e x A = 0 := by
  have h00 : schurMap e x A 0 0 = 0 := by simpa [schurVec] using congrFun h 0
  have h01 : schurMap e x A 0 1 = 0 := by simpa [schurVec] using congrFun h 1
  have h11 : schurMap e x A 1 1 = 0 := by simpa [schurVec] using congrFun h 2
  have h10 : schurMap e x A 1 0 = 0 := by
    have := congrFun (congrFun (schurMap_symm e x A) 1) 0
    rw [transpose_apply] at this; rw [← this, h01]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- The block-coordinate congruence `W = [I | P⁻¹ Q]`. -/
def congrW : Matrix (Fin 4) (Fin 4 ⊕ Fin 2) ℝ :=
  fromCols 1 ((blockP e x A)⁻¹ * blockQ e x A)

/-- On the locus with `det P ≠ 0`, the normalized Gram is `Wᵀ P W` in vertex coordinates. -/
theorem normalizedGram_eq_congr (hP : (blockP e x A).det ≠ 0) (hS : schurMap e x A = 0) :
    normalizedGram x A =
      ((congrW e x A)ᵀ * blockP e x A * congrW e x A).submatrix e.symm e.symm := by
  have hunit : IsUnit (blockP e x A).det := isUnit_iff_ne_zero.2 hP
  have hR : blockR e x A = (blockQ e x A)ᵀ * (blockP e x A)⁻¹ * blockQ e x A := by
    rw [← sub_eq_zero]; exact hS
  have hW : (congrW e x A)ᵀ * blockP e x A * congrW e x A =
      fromBlocks (blockP e x A) (blockQ e x A) (blockQ e x A)ᵀ (blockR e x A) := by
    rw [congrW, transpose_fromCols, transpose_one, transpose_mul, transpose_nonsing_inv, blockP_symm,
      fromRows_mul, fromRows_mul_fromCols, Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp
    · simp [Matrix.mul_nonsing_inv_cancel_left _ _ hunit]
    · simp [Matrix.nonsing_inv_mul_cancel_right _ _ hunit]
    · rw [hR]; simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hunit]
  rw [hW, ← submatrix_eq_fromBlocks, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]

/-- Column reindexing commutes with the congruence `Λᵀ J' Λ`. -/
theorem submatrix_congr {ι κ : Type*} [Fintype ι] (Λ : Matrix (Fin 4) ι ℝ) (J' : Mat4)
    (f : κ → ι) :
    (Λ.submatrix id f)ᵀ * J' * Λ.submatrix id f = (Λᵀ * J' * Λ).submatrix f f := by
  ext u v
  simp [Matrix.mul_apply]

/-- A Lorentz Gram restricts to a Lorentz factorization of the principal block, with an invertible
factor when `det P ≠ 0`. -/
theorem blockP_lorentz_of_lorentzGram (hP : (blockP e x A).det ≠ 0) (h : LorentzGram x A) :
    ∃ M : Mat4, M.det ≠ 0 ∧ blockP e x A = congrJ M := by
  have hPM : blockP e x A = congrJ (h.Λ.submatrix id (e ∘ Sum.inl)) := by
    rw [blockP, h.gram, congrJ, submatrix_congr]
  refine ⟨h.Λ.submatrix id (e ∘ Sum.inl), ?_, hPM⟩
  intro hdet
  apply hP
  rw [hPM, det_congrJ, hdet]; ring

/-- On the locus with `det P ≠ 0`, a Lorentz factorization of the principal block gives a Lorentz
Gram. -/
def lorentzGram_of_blockP_lorentz (hP : (blockP e x A).det ≠ 0) (hS : schurMap e x A = 0)
    {M : Mat4} (hM : blockP e x A = congrJ M) : LorentzGram x A where
  Λ := (M * congrW e x A).submatrix id e.symm
  gram := by
    rw [normalizedGram_eq_congr e x A hP hS, hM, congrJ, submatrix_congr, transpose_mul]
    congr 1
    simp only [Matrix.mul_assoc]

/-- The `(3,1)` instance of "the inertia of the Gram is the inertia of `P` plus two zeros": on the
locus with `det P ≠ 0`, a Lorentz Gram exists iff `P = Mᵀ J M` with `M` invertible. -/
theorem lorentzGram_iff_blockP (hP : (blockP e x A).det ≠ 0) (hS : schurMap e x A = 0) :
    Nonempty (LorentzGram x A) ↔ ∃ M : Mat4, M.det ≠ 0 ∧ blockP e x A = congrJ M :=
  ⟨fun ⟨h⟩ => blockP_lorentz_of_lorentzGram e x A hP h,
   fun ⟨_, _, hM⟩ => ⟨lorentzGram_of_blockP_lorentz e x A hP hS hM⟩⟩

end application

section persistence

variable (e : BlockSplit)

theorem continuousAt_blockPJ (p₀ : JointParams) :
    ContinuousAt (fun p : JointParams => blockP e p.1 p.2) p₀ := by
  refine continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => ?_
  exact (contDiffAt_blockP_entryJ e a b p₀).continuousAt

/-- Lorentz signature persists along the locus: near a locus point with `det P ≠ 0` carrying a
Lorentz Gram, every locus point carries one. -/
theorem eventually_lorentzGram (p₀ : JointParams) (hP : (blockP e p₀.1 p₀.2).det ≠ 0)
    (h : LorentzGram p₀.1 p₀.2) :
    ∀ᶠ p : JointParams in 𝓝 p₀, schurVec e p.1 p.2 = 0 → Nonempty (LorentzGram p.1 p.2) := by
  obtain ⟨M₀, hM₀, hP₀⟩ := blockP_lorentz_of_lorentzGram e p₀.1 p₀.2 hP h
  have hev := eventually_exists_congrJ hM₀ (X := fun p : JointParams => blockP e p.1 p.2)
    (continuousAt_blockPJ e p₀) (fun p => blockP_symm e p.1 p.2) hP₀
  filter_upwards [hev, eventually_det_blockP_ne e p₀ hP] with p hp hdet hz
  obtain ⟨M, -, hM⟩ := hp
  exact ⟨lorentzGram_of_blockP_lorentz e p.1 p.2 hdet (schurMap_eq_zero_of_schurVec e p.1 p.2 hz) hM⟩

/-- Locus-independent part of the Lorentz predicate: `det P ≠ 0` and a Lorentz Gram. -/
def lorentzSet : Set JointParams :=
  {p | (blockP e p.1 p.2).det ≠ 0 ∧ Nonempty (LorentzGram p.1 p.2)}

/-- The Lorentz part of the Schur zero locus is open in the locus. -/
theorem isOpen_lorentzLocus : IsOpen {q : schurZeroLocus e | q.1 ∈ lorentzSet e} := by
  rw [isOpen_iff_eventually]
  rintro q ⟨hP, ⟨h⟩⟩
  have hev := (eventually_lorentzGram e q.1 hP h).and (eventually_det_blockP_ne e q.1 hP)
  have hq : ∀ᶠ q' : schurZeroLocus e in 𝓝 q, (schurVec e q'.1.1 q'.1.2 = 0 →
      Nonempty (LorentzGram q'.1.1 q'.1.2)) ∧ (blockP e q'.1.1 q'.1.2).det ≠ 0 :=
    continuous_subtype_val.continuousAt.eventually hev
  filter_upwards [hq] with q' hq'
  exact ⟨hq'.2, hq'.1 q'.2⟩

/-- The Lorentz part of the locus as an open subset. -/
def lorentzOpens : TopologicalSpace.Opens (schurZeroLocus e) :=
  ⟨{q | q.1 ∈ lorentzSet e}, isOpen_lorentzLocus e⟩

/-- The regular Lorentz part of the locus: regular points carrying a Lorentz Gram. -/
def regularLorentzOpens : TopologicalSpace.Opens (schurZeroLocus e) :=
  regularOpens e ⊓ lorentzOpens e

theorem regularLorentzOpens_le : regularLorentzOpens e ≤ regularOpens e := inf_le_left

theorem lorentzGram_of_mem_regularLorentzOpens (q : regularLorentzOpens e) :
    Nonempty (LorentzGram q.1.1.1 q.1.1.2) :=
  q.2.2.2

end persistence

end

end Packing.Octahedron
