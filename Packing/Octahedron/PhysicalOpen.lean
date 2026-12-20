import Packing.Octahedron.LorentzPersistence
import Packing.Octahedron.LinkBridge
import Mathlib

/-!
# The physical-region bridge, first part

The persistence lemma of `LorentzPersistence` strengthened to carry any open predicate on the pair
(Lorentz factor, parameter); the radius transport (a `Realization` from a Lorentz Gram when every
`x_v > 1`, inverting `Realization.lorentzGram`); the reconstruction identity `Λ = [M₀ | M₀ P⁻¹ Q]`
with the common-time-sheet predicate on the factor and its persistence along the locus; face
nondegeneracy as a negative face minor of the normalized Gram, an open condition; and the resulting
open subset `physicalOpens₁ e` of the fixed-`e` locus.
-/

namespace Packing.Octahedron

open Topology Filter Matrix

noncomputable section

section generic

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The eventual factorization lemma carrying an open predicate on `(factor, parameter)`. -/
theorem eventually_exists_congrJ_of_open {M₀ : Mat4} (hM : M₀.det ≠ 0) {α : Type*}
    [TopologicalSpace α] {X : α → Mat4} {a₀ : α} (hX : ContinuousAt X a₀)
    (hsymm : ∀ a, (X a)ᵀ = X a) (h₀ : X a₀ = congrJ M₀) {O : Set (Mat4 × α)} (hO : IsOpen O)
    (hO₀ : (M₀, a₀) ∈ O) :
    ∀ᶠ a in 𝓝 a₀, ∃ M : Mat4, M.det ≠ 0 ∧ X a = congrJ M ∧ (M, a) ∈ O := by
  haveI : CompleteSpace Mat4 := FiniteDimensional.complete ℝ Mat4
  obtain ⟨U₁, hU₁, V₁, hV₁, hUV⟩ := mem_nhds_prod_iff.mp (hO.mem_nhds hO₀)
  have hmap := (hasStrictFDerivAt_phiJ M₀).map_nhds_eq_of_surj (range_phiDeriv hM)
  have hU : {q : Mat4 × Mat4 | q.1 ∈ U₁ ∧ q.1.det ≠ 0} ∈ 𝓝 (M₀, (0 : Mat4)) := by
    have h1 : (fun q : Mat4 × Mat4 => q.1) ⁻¹' U₁ ∈ 𝓝 (M₀, (0 : Mat4)) :=
      continuous_fst.continuousAt.preimage_mem_nhds hU₁
    have h2 : {q : Mat4 × Mat4 | q.1.det ≠ 0} ∈ 𝓝 (M₀, (0 : Mat4)) :=
      (continuous_fst.matrix_det).continuousAt.eventually_ne hM
    exact Filter.inter_mem h1 h2
  have himg : phiJ '' {q : Mat4 × Mat4 | q.1 ∈ U₁ ∧ q.1.det ≠ 0} ∈ 𝓝 (phiJ (M₀, 0)) := by
    rw [← hmap]; exact Filter.image_mem_map hU
  have hphi0 : phiJ (M₀, 0) = X a₀ := by simp [phiJ, antisym_apply, h₀]
  rw [hphi0] at himg
  have hev : ∀ᶠ a in 𝓝 a₀, X a ∈ phiJ '' {q : Mat4 × Mat4 | q.1 ∈ U₁ ∧ q.1.det ≠ 0} := hX himg
  filter_upwards [hev, hV₁] with a ha haV
  obtain ⟨⟨M, K⟩, ⟨hMU, hMdet⟩, hMeq⟩ := ha
  refine ⟨M, hMdet, ?_, hUV ⟨hMU, haV⟩⟩
  have h1 : X a = congrJ M + (K - Kᵀ) := by rw [← hMeq]; simp [phiJ, antisym_apply]
  have hsymK : K - Kᵀ = 0 := by
    have h2 := congrArg transpose h1
    rw [hsymm a, transpose_add, congrJ_transpose, transpose_sub, transpose_transpose] at h2
    have h3 : K - Kᵀ = Kᵀ - K := add_left_cancel (h1.symm.trans h2)
    have h4 : (2 : ℝ) • (K - Kᵀ) = 0 := by rw [two_smul]; nth_rewrite 2 [h3]; abel
    exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
  rw [h1, hsymK, add_zero]

end generic

/-! ## The radius transport -/

section transport

variable {x : OctVertex → ℝ} {A : OppositeParams}

/-- A Lorentz Gram at `x > 1` gives a realization at the radii `radiusOfX ∘ x`, with
`X_v = sinh r_v Λ_v`. -/
def Realization.ofLorentzGram (h : LorentzGram x A) (hx : ∀ v, 1 < x v) :
    Realization (fun v => radiusOfX (x v)) A where
  X := fun v a => Real.sinh (radiusOfX (x v)) * h.Λ a v
  gram := by
    intro u v
    have hr : ∀ v, 0 < radiusOfX (x v) := fun v => radiusOfX_pos (hx v)
    have hG := congrFun (congrFun (rawGram_factorization (fun v => radiusOfX (x v)) hr A) u) v
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hG
    have hx' : xOfRadius (fun v => radiusOfX (x v)) = x :=
      funext fun v => xOfRadius_radiusOfX x hx v
    rw [hG, hx', h.gram]
    simp only [lorentzForm, Matrix.mul_apply, Matrix.transpose_apply, lorentzJ,
      Matrix.diagonal_apply, Fin.sum_univ_four]
    simp
    ring

theorem Realization.lam_ofLorentzGram (h : LorentzGram x A) (hx : ∀ v, 1 < x v) :
    (Realization.ofLorentzGram h hx).lam = h.Λ := by
  ext a v
  have hs : Real.sinh (radiusOfX (x v)) ≠ 0 := (sinh_pos_of_pos (radiusOfX_pos (hx v))).ne'
  simp [Realization.lam, Realization.ofLorentzGram, hs]

end transport

/-! ## Reconstruction of the factor and the common time sheet -/

section reconstruct

variable (e : BlockSplit) (x : OctVertex → ℝ) (A : OppositeParams)

theorem submatrix_congr' {ι κ₁ κ₂ : Type*} [Fintype ι] (Λ : Matrix (Fin 4) ι ℝ) (J' : Mat4)
    (f : κ₁ → ι) (g : κ₂ → ι) :
    (Λ.submatrix id f)ᵀ * J' * Λ.submatrix id g = (Λᵀ * J' * Λ).submatrix f g := by
  ext u v
  simp [Matrix.mul_apply]

theorem lorentzJ_inv : lorentzJ⁻¹ = lorentzJ :=
  Matrix.inv_eq_left_inv lorentzJ_mul_self

/-- The principal block is the congruence of the factor's `P`-columns. -/
theorem blockP_eq_congrJ_lam (h : LorentzGram x A) :
    blockP e x A = congrJ (h.Λ.submatrix id (e ∘ Sum.inl)) := by
  rw [blockP, h.gram, congrJ, submatrix_congr]

theorem det_lam_ne (hP : (blockP e x A).det ≠ 0) (h : LorentzGram x A) :
    (h.Λ.submatrix id (e ∘ Sum.inl)).det ≠ 0 := by
  intro hd; apply hP
  rw [blockP_eq_congrJ_lam e x A h, det_congrJ, hd]; ring

/-- The Lorentz factor is recovered from its principal-block columns: `Λ = [M₀ | M₀ P⁻¹ Q]`. -/
theorem lam_eq_reconstruct (hP : (blockP e x A).det ≠ 0) (h : LorentzGram x A) :
    (h.Λ.submatrix id (e ∘ Sum.inl) * congrW e x A).submatrix id e.symm = h.Λ := by
  set M₀ := h.Λ.submatrix id (e ∘ Sum.inl) with hM₀
  set N₀ := h.Λ.submatrix id (e ∘ Sum.inr) with hN₀
  have hPM : blockP e x A = M₀ᵀ * lorentzJ * M₀ := by
    rw [blockP, h.gram, hM₀, submatrix_congr']
  have hQN : blockQ e x A = M₀ᵀ * lorentzJ * N₀ := by
    rw [blockQ, h.gram, hM₀, hN₀, submatrix_congr']
  have hdetM : M₀.det ≠ 0 := by
    intro hd; apply hP
    have : (blockP e x A).det = -(M₀.det) ^ 2 := by rw [hPM]; exact det_congrJ M₀
    rw [this, hd]; ring
  have hunitM : IsUnit M₀.det := isUnit_iff_ne_zero.2 hdetM
  have hunitMT : IsUnit M₀ᵀ.det := by rw [det_transpose]; exact hunitM
  have key : M₀ * ((blockP e x A)⁻¹ * blockQ e x A) = N₀ := by
    rw [hPM, hQN, Matrix.mul_inv_rev, Matrix.mul_inv_rev, lorentzJ_inv]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hunitM, Matrix.nonsing_inv_mul_cancel_left _ _ hunitMT,
      ← Matrix.mul_assoc lorentzJ lorentzJ, lorentzJ_mul_self, Matrix.one_mul]
  have hW : M₀ * congrW e x A = fromCols M₀ N₀ := by
    rw [congrW, mul_fromCols, Matrix.mul_one, key]
  rw [hW]
  ext a v
  obtain ⟨s, rfl⟩ := e.surjective v
  rcases s with s | s
  · simp [fromCols_apply_inl, hM₀]
  · simp [fromCols_apply_inr, hN₀]

/-- The factor produced by `lorentzGram_of_blockP_lorentz` from `M` at the parameter `p`. -/
def factorOf (M : Mat4) (p : JointParams) : Matrix (Fin 4) OctVertex ℝ :=
  (M * congrW e p.1 p.2).submatrix id e.symm

theorem factorOf_apply (M : Mat4) (p : JointParams) (a : Fin 4) (v : OctVertex) :
    factorOf e M p a v = ∑ k, M a k * congrW e p.1 p.2 k (e.symm v) := by
  simp [factorOf, Matrix.mul_apply]

theorem continuousAt_finset_sum'' {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (x : X) (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem continuousAt_congrW_entry (p₀ : JointParams) (hP : (blockP e p₀.1 p₀.2).det ≠ 0)
    (k : Fin 4) (s : Fin 4 ⊕ Fin 2) :
    ContinuousAt (fun p : JointParams => congrW e p.1 p.2 k s) p₀ := by
  rcases s with a | b
  · simp only [congrW, fromCols_apply_inl]; exact continuousAt_const
  · simp only [congrW, fromCols_apply_inr, Matrix.mul_apply]
    refine continuousAt_finset_sum'' _ _ _ fun c _ => ?_
    exact ((contDiffAt_blockPinv_entryJ e p₀ hP k c).continuousAt).mul
      ((contDiffAt_blockQ_entryJ e c b p₀).continuousAt)

theorem continuousAt_factorOf_entry (q₀ : Mat4 × JointParams) (hP : (blockP e q₀.2.1 q₀.2.2).det ≠ 0)
    (a : Fin 4) (v : OctVertex) :
    ContinuousAt (fun q : Mat4 × JointParams => factorOf e q.1 q.2 a v) q₀ := by
  simp only [factorOf_apply]
  refine continuousAt_finset_sum'' _ _ _ fun k _ => ?_
  have h1 : ContinuousAt (fun q : Mat4 × JointParams => q.1 a k) q₀ :=
    ((continuous_apply k).comp ((continuous_apply a).comp continuous_fst)).continuousAt
  have h2 : ContinuousAt (fun q : Mat4 × JointParams => congrW e q.2.1 q.2.2 k (e.symm v)) q₀ :=
    (continuousAt_congrW_entry e q₀.2 hP k (e.symm v)).comp continuous_snd.continuousAt
  exact h1.mul h2

/-- The common time sheet: every column has positive time coordinate (the last one). -/
def UpperSheet (Λ : Matrix (Fin 4) OctVertex ℝ) : Prop := ∀ v, 0 < Λ 3 v

/-- The open set of pairs `(M, p)` with `det P(p) ≠ 0` and the factor `factorOf M p` on the upper
sheet. -/
def upperSet : Set (Mat4 × JointParams) :=
  {q | (blockP e q.2.1 q.2.2).det ≠ 0 ∧ UpperSheet (factorOf e q.1 q.2)}

theorem isOpen_upperSet : IsOpen (upperSet e) := by
  rw [isOpen_iff_eventually]
  rintro q₀ ⟨hP, hup⟩
  have hdet : ∀ᶠ q : Mat4 × JointParams in 𝓝 q₀, (blockP e q.2.1 q.2.2).det ≠ 0 :=
    continuous_snd.continuousAt.eventually (eventually_det_blockP_ne e q₀.2 hP)
  have hpos : ∀ᶠ q : Mat4 × JointParams in 𝓝 q₀, ∀ v, 0 < factorOf e q.1 q.2 3 v := by
    rw [Filter.eventually_all]
    intro v
    exact continuousAt_const.eventually_lt (continuousAt_factorOf_entry e q₀ hP 3 v) (hup v)
  filter_upwards [hdet, hpos] with q h1 h2
  exact ⟨h1, h2⟩

/-- Upper-sheet Lorentz Grams persist along the locus. -/
theorem eventually_lorentzGram_upperSheet (p₀ : JointParams) (hP : (blockP e p₀.1 p₀.2).det ≠ 0)
    (h : LorentzGram p₀.1 p₀.2) (hup : UpperSheet h.Λ) :
    ∀ᶠ p : JointParams in 𝓝 p₀, schurVec e p.1 p.2 = 0 →
      ∃ h' : LorentzGram p.1 p.2, UpperSheet h'.Λ := by
  obtain ⟨M₀, hM₀, hP₀⟩ := blockP_lorentz_of_lorentzGram e p₀.1 p₀.2 hP h
  have hO₀ : (h.Λ.submatrix id (e ∘ Sum.inl), p₀) ∈ upperSet e := by
    refine ⟨hP, ?_⟩
    show UpperSheet (factorOf e (h.Λ.submatrix id (e ∘ Sum.inl)) p₀)
    rw [factorOf, lam_eq_reconstruct e p₀.1 p₀.2 hP h]
    exact hup
  have hM₀' : (h.Λ.submatrix id (e ∘ Sum.inl)).det ≠ 0 := det_lam_ne e p₀.1 p₀.2 hP h
  have hev := eventually_exists_congrJ_of_open hM₀' (X := fun p : JointParams => blockP e p.1 p.2)
    (continuousAt_blockPJ e p₀) (fun p => blockP_symm e p.1 p.2)
    (blockP_eq_congrJ_lam e p₀.1 p₀.2 h) (isOpen_upperSet e) hO₀
  filter_upwards [hev] with p hp hz
  obtain ⟨M, -, hM, hdet, hupM⟩ := hp
  exact ⟨lorentzGram_of_blockP_lorentz e p.1 p.2 hdet (schurMap_eq_zero_of_schurVec e p.1 p.2 hz) hM,
    hupM⟩

end reconstruct

/-! ## Face nondegeneracy -/

section faces

/-- The three vertices of a face of `octFaces`, transported to `OctVertex`. -/
def faceVerts (f : Fin 6 × Fin 6 × Fin 6) : Fin 3 → OctVertex :=
  ![octFinEquiv.symm f.1, octFinEquiv.symm f.2.1, octFinEquiv.symm f.2.2]

/-- The `3 × 3` Gram minor of a face. -/
def faceMinor (G : Matrix OctVertex OctVertex ℝ) (f : Fin 6 × Fin 6 × Fin 6) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  G.submatrix (faceVerts f) (faceVerts f)

/-- Every face minor of the normalized Gram has negative determinant (signature `(2,1)`). -/
def FacesNondegenerate (x : OctVertex → ℝ) (A : OppositeParams) : Prop :=
  ∀ f ∈ octFaces, (faceMinor (normalizedGram x A) f).det < 0

theorem continuousAt_faceMinor_det (f : Fin 6 × Fin 6 × Fin 6) (p₀ : JointParams) :
    ContinuousAt (fun p : JointParams => (faceMinor (normalizedGram p.1 p.2) f).det) p₀ :=
  (contDiffAt_det_of_entries (fun p : JointParams => faceMinor (normalizedGram p.1 p.2) f) p₀
    (fun i j => by
      simp only [faceMinor, Matrix.submatrix_apply]
      exact contDiffAt_normalizedGram_entryJ _ _ p₀)).continuousAt

theorem isOpen_facesNondegenerate : IsOpen {p : JointParams | FacesNondegenerate p.1 p.2} := by
  rw [isOpen_iff_eventually]
  intro p₀ hp₀
  have : ∀ f ∈ octFaces, ∀ᶠ p : JointParams in 𝓝 p₀, (faceMinor (normalizedGram p.1 p.2) f).det < 0 :=
    fun f hf => (continuousAt_faceMinor_det f p₀).eventually_lt continuousAt_const (hp₀ f hf)
  have hall : ∀ᶠ p : JointParams in 𝓝 p₀, ∀ f ∈ octFaces.toFinset,
      (faceMinor (normalizedGram p.1 p.2) f).det < 0 :=
    (Filter.eventually_all_finset _).mpr fun f hf => this f (List.mem_toFinset.mp hf)
  filter_upwards [hall] with p hp
  exact fun f hf => hp f (List.mem_toFinset.mpr hf)

end faces


/-! ## Strict VGP is open on `x > 1` -/

section vgp

theorem continuousAt_faceAngle {xv xa xb : ℝ} (hv : 1 < xv) (ha : 1 < xa) (hb : 1 < xb) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => faceAngle p.1 p.2.1 p.2.2) (xv, xa, xb) := by
  unfold faceAngle halfAngleSinSq
  apply ContinuousAt.const_mul
  apply ContinuousAt.comp (g := Real.arcsin) Real.continuous_arcsin.continuousAt
  apply ContinuousAt.comp (g := Real.sqrt) Real.continuous_sqrt.continuousAt
  have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.1) (xv, xa, xb) := continuousAt_fst
  have h2 : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.1) (xv, xa, xb) :=
    ContinuousAt.comp (g := Prod.fst) continuousAt_fst continuousAt_snd
  have h3 : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.2) (xv, xa, xb) :=
    ContinuousAt.comp (g := Prod.snd) continuousAt_snd continuousAt_snd
  have hden : (xv + xa) * (xv + xb) ≠ 0 := by positivity
  exact ((h1.pow 2).sub continuousAt_const).div ((h1.add h2).mul (h1.add h3)) hden

theorem continuousAt_faceAngle_apply (x₀ : OctVertex → ℝ) (v a b : OctVertex) (hv : 1 < x₀ v)
    (ha : 1 < x₀ a) (hb : 1 < x₀ b) :
    ContinuousAt (fun x : OctVertex → ℝ => faceAngle (x v) (x a) (x b)) x₀ := by
  have h := continuousAt_faceAngle hv ha hb
  have hin : ContinuousAt (fun x : OctVertex → ℝ => ((x v, x a, x b) : ℝ × ℝ × ℝ)) x₀ :=
    (continuous_apply v).continuousAt.prodMk
      ((continuous_apply a).continuousAt.prodMk (continuous_apply b).continuousAt)
  exact ContinuousAt.comp (g := fun p : ℝ × ℝ × ℝ => faceAngle p.1 p.2.1 p.2.2)
    (f := fun x : OctVertex → ℝ => ((x v, x a, x b) : ℝ × ℝ × ℝ)) h hin

theorem continuousAt_cornerAngle (x₀ : OctVertex → ℝ) (hx : ∀ v, 1 < x₀ v) (v : OctVertex)
    (j : Fin 4) : ContinuousAt (fun x : OctVertex → ℝ => cornerAngle x v j) x₀ :=
  continuousAt_faceAngle_apply x₀ v (octLink v j) (octLink v (j + 1)) (hx v) (hx _) (hx _)

theorem continuousAt_defect (x₀ : OctVertex → ℝ) (hx : ∀ v, 1 < x₀ v) (v : OctVertex) :
    ContinuousAt (fun x : OctVertex → ℝ => defect x v) x₀ := by
  unfold defect
  refine continuousAt_const.sub ?_
  refine continuousAt_finset_sum'' _ _ _ fun j _ => ?_
  exact continuousAt_cornerAngle x₀ hx v j

/-- Strict VGP is an open condition among `x > 1`. -/
theorem isOpen_strictVGP_of_one_lt : IsOpen {x : OctVertex → ℝ | (∀ v, 1 < x v) ∧ StrictVGP x} := by
  rw [isOpen_iff_eventually]
  rintro x₀ ⟨hx, hvgp⟩
  have h1 : ∀ᶠ x : OctVertex → ℝ in 𝓝 x₀, ∀ v, 1 < x v := by
    rw [Filter.eventually_all]; intro v
    exact continuousAt_const.eventually_lt (continuous_apply v).continuousAt (hx v)
  have h2 : ∀ᶠ x : OctVertex → ℝ in 𝓝 x₀, StrictVGP x := by
    unfold StrictVGP
    rw [Filter.eventually_all]; intro v
    exact continuousAt_const.eventually_lt (continuousAt_defect x₀ hx v) (hvgp v)
  filter_upwards [h1, h2] with x a b
  exact ⟨a, b⟩

end vgp

/-! ## The partial physical region -/

section physical

variable (e : BlockSplit)

/-- The partial physical set: regular, `x > 1` with strict VGP, nondegenerate faces, and an
upper-sheet Lorentz Gram (the link predicates are the next refinement). -/
def physicalSet₁ : Set JointParams :=
  {p | p ∈ regularSet e ∧ ((∀ v, 1 < p.1 v) ∧ StrictVGP p.1) ∧ FacesNondegenerate p.1 p.2 ∧
    ∃ h : LorentzGram p.1 p.2, UpperSheet h.Λ}

/-- The partial physical part of the locus is open in the locus. -/
theorem isOpen_physicalLocus₁ : IsOpen {q : schurZeroLocus e | q.1 ∈ physicalSet₁ e} := by
  rw [isOpen_iff_eventually]
  rintro q ⟨hreg, hx, hfaces, ⟨h, hup⟩⟩
  have h1 : ∀ᶠ p : JointParams in 𝓝 q.1, p ∈ regularSet e := (isOpen_regularSet e).mem_nhds hreg
  have h2 : ∀ᶠ p : JointParams in 𝓝 q.1, (∀ v, 1 < p.1 v) ∧ StrictVGP p.1 :=
    continuous_fst.continuousAt.eventually (isOpen_strictVGP_of_one_lt.mem_nhds hx)
  have h3 : ∀ᶠ p : JointParams in 𝓝 q.1, FacesNondegenerate p.1 p.2 :=
    isOpen_facesNondegenerate.mem_nhds hfaces
  have h4 := eventually_lorentzGram_upperSheet e q.1 hreg.1 h hup
  have hall := continuous_subtype_val.continuousAt.eventually (((h1.and h2).and h3).and h4)
  filter_upwards [hall] with q' hq'
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hq'
  exact ⟨a, b, c, d q'.2⟩

/-- The partial physical region as an open subset of the locus. -/
def physicalOpens₁ : TopologicalSpace.Opens (schurZeroLocus e) :=
  ⟨{q | q.1 ∈ physicalSet₁ e}, isOpen_physicalLocus₁ e⟩

theorem physicalOpens₁_le_regularOpens : physicalOpens₁ e ≤ regularOpens e := fun _ hq => hq.1

theorem strictVGP_of_mem_physicalOpens₁ (q : physicalOpens₁ e) : StrictVGP q.1.1.1 := q.2.2.1.2

theorem one_lt_of_mem_physicalOpens₁ (q : physicalOpens₁ e) (v : OctVertex) : 1 < q.1.1.1 v :=
  q.2.2.1.1 v

/-- Strict VGP in the form `LinkBridge` consumes (`StrictVGP (xOfRadius r)` at the transported
radii). -/
theorem strictVGP_xOfRadius_of_mem_physicalOpens₁ (q : physicalOpens₁ e) :
    StrictVGP (xOfRadius (fun v => radiusOfX (q.1.1.1 v))) := by
  have : xOfRadius (fun v => radiusOfX (q.1.1.1 v)) = q.1.1.1 :=
    funext fun v => xOfRadius_radiusOfX _ (one_lt_of_mem_physicalOpens₁ e q) v
  rw [this]; exact strictVGP_of_mem_physicalOpens₁ e q

/-- Every point of the partial physical region has a realization at the radii `radiusOfX ∘ x`,
on the upper sheet. -/
def realization_of_mem_physicalOpens₁ (q : physicalOpens₁ e) :
    Realization (fun v => radiusOfX (q.1.1.1 v)) q.1.1.2 :=
  Realization.ofLorentzGram q.2.2.2.2.choose q.2.2.1.1

theorem upperSheet_realization (q : physicalOpens₁ e) :
    UpperSheet (realization_of_mem_physicalOpens₁ e q).lam := by
  rw [realization_of_mem_physicalOpens₁, Realization.lam_ofLorentzGram]
  exact q.2.2.2.2.choose_spec

end physical

end

end Packing.Octahedron
