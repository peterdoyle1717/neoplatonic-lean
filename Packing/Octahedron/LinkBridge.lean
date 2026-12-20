import Packing.Octahedron.GaleRowVanishing
import Packing.Octahedron.HyperbolicRadius
import Mathlib

/-!
# The link-geometry bridge and `n_2 ≠ 0` (paper Section 8)

Realization data `X : OctVertex → Fin 4 → ℝ` with Lorentz Gram `rawGram r A`
(`Realization`) give the Lorentz factorization of the normalized Gram
(`Realization.lorentzGram`).  Tangent directions `tangentDir` at `X_v` toward
`X_w` are unit and orthogonal to `X_v`, and their pairings are the CP face
angles by the hyperbolic law of cosines (`tangentDir_pairing_eq_cos`).  When
the five Lorentz columns other than `v₀` have rank at most three (the rank
drop of `GaleRowVanishing.lean`), the four link directions at `v̄ = opposite v₀`
lie in a Euclidean plane (`linkPlane`, `finrank_linkPlane_le_two`,
`linkPlane_pos`); the canonical frame `e₁ = d₀`, `e₂ = (sin θ₀)⁻¹ (d₁ - cos θ₀ d₀)`
gives unit complex coordinates whose turns have real part `cos (cornerAngle)`
and imaginary part the oriented area `turnArea`.  With `PositiveLinkTurns`
(all four areas positive, the canonical positive-turn proxy for the paper's
fold-free hypothesis), `closed_link_not_short` shows the link is not shorter
than `2π`, contradicting strict VGP; hence `n2_ne_zero`.
-/

namespace Packing.Octahedron

open Matrix

noncomputable section

/-! ## The Lorentz form and realization data -/

/-- The Lorentz form of signature `(3,1)`, time coordinate last (the form of `lorentzJ`). -/
def lorentzForm (a b : Fin 4 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 - a 3 * b 3

theorem lorentzForm_comm (a b : Fin 4 → ℝ) : lorentzForm a b = lorentzForm b a := by
  unfold lorentzForm; ring

theorem lorentzForm_add_left (a a' b : Fin 4 → ℝ) :
    lorentzForm (a + a') b = lorentzForm a b + lorentzForm a' b := by
  simp only [lorentzForm, Pi.add_apply]; ring

theorem lorentzForm_sub_left (a a' b : Fin 4 → ℝ) :
    lorentzForm (a - a') b = lorentzForm a b - lorentzForm a' b := by
  simp only [lorentzForm, Pi.sub_apply]; ring

theorem lorentzForm_smul_left (c : ℝ) (a b : Fin 4 → ℝ) :
    lorentzForm (c • a) b = c * lorentzForm a b := by
  simp only [lorentzForm, Pi.smul_apply, smul_eq_mul]; ring

theorem lorentzForm_add_right (a b b' : Fin 4 → ℝ) :
    lorentzForm a (b + b') = lorentzForm a b + lorentzForm a b' := by
  rw [lorentzForm_comm, lorentzForm_add_left, lorentzForm_comm a, lorentzForm_comm a]

theorem lorentzForm_sub_right (a b b' : Fin 4 → ℝ) :
    lorentzForm a (b - b') = lorentzForm a b - lorentzForm a b' := by
  rw [lorentzForm_comm, lorentzForm_sub_left, lorentzForm_comm a, lorentzForm_comm a]

theorem lorentzForm_smul_right (c : ℝ) (a b : Fin 4 → ℝ) :
    lorentzForm a (c • b) = c * lorentzForm a b := by
  rw [lorentzForm_comm, lorentzForm_smul_left, lorentzForm_comm]

theorem lorentzForm_eq_dot (a b : Fin 4 → ℝ) : lorentzForm a b = a ⬝ᵥ (lorentzJ *ᵥ b) := by
  simp only [lorentzForm, lorentzJ, dotProduct, mulVec_diagonal, Fin.sum_univ_four]
  simp
  ring

/-- Realization data: six vectors of `ℝ^{3,1}` whose Lorentz Gram matrix is the raw CP Gram
`rawGram r A` (diagonal `-1`, edges `-cosh (r_u + r_v)`). -/
structure Realization (r : OctVertex → ℝ) (A : OppositeParams) where
  X : OctVertex → Fin 4 → ℝ
  gram : ∀ u v, lorentzForm (X u) (X v) = rawGram r A u v

variable {r : OctVertex → ℝ} {A : OppositeParams}

theorem Realization.self (R : Realization r A) (v : OctVertex) : lorentzForm (R.X v) (R.X v) = -1 := by
  rw [R.gram, rawGram_diag]

theorem Realization.edge (R : Realization r A) {u v : OctVertex} (h : OctVertex.Adjacent u v) :
    lorentzForm (R.X u) (R.X v) = -Real.cosh (r u + r v) := by
  rw [R.gram, rawGram_adjacent r A h, cpLength]

/-- The normalized Lorentz vectors `X_v / sinh r_v` as a `4 × 6` matrix. -/
def Realization.lam (R : Realization r A) : Matrix (Fin 4) OctVertex ℝ :=
  fun a v => R.X v a / Real.sinh (r v)

/-- A realization supplies the Lorentz Gram factorization of the normalized Gram. -/
def Realization.lorentzGram (R : Realization r A) (hr : ∀ v, 0 < r v) :
    LorentzGram (xOfRadius r) A where
  Λ := R.lam
  gram := by
    ext u v
    have hG := congrFun (congrFun (rawGram_factorization r hr A) u) v
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hG
    have hsu : Real.sinh (r u) ≠ 0 := (sinh_pos_of_pos (hr u)).ne'
    have hsv : Real.sinh (r v) ≠ 0 := (sinh_pos_of_pos (hr v)).ne'
    have hentry : (R.lamᵀ * lorentzJ * R.lam) u v =
        lorentzForm (R.X u) (R.X v) / (Real.sinh (r u) * Real.sinh (r v)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, lorentzJ, Matrix.diagonal_apply,
        Realization.lam, lorentzForm, Fin.sum_univ_four]
      simp
      field_simp
      ring
    rw [hentry, R.gram u v, hG]
    field_simp

/-! ## Tangent directions and the law of cosines -/

/-- The unit tangent direction at `X_v` toward `X_w`, `ℓ = r_v + r_w`. -/
def tangentDir (R : Realization r A) (v w : OctVertex) : Fin 4 → ℝ :=
  (Real.sinh (r v + r w))⁻¹ • (R.X w - Real.cosh (r v + r w) • R.X v)

theorem Realization.edge' (R : Realization r A) {v w : OctVertex} (h : OctVertex.Adjacent v w) :
    lorentzForm (R.X w) (R.X v) = -Real.cosh (r v + r w) := by
  rw [lorentzForm_comm, R.edge h]

theorem tangentDir_orth (R : Realization r A) {v w : OctVertex} (h : OctVertex.Adjacent v w) :
    lorentzForm (tangentDir R v w) (R.X v) = 0 := by
  unfold tangentDir
  rw [lorentzForm_smul_left, lorentzForm_sub_left, lorentzForm_smul_left, R.edge' h, R.self]
  ring

theorem tangentDir_unit (R : Realization r A) (hr : ∀ v, 0 < r v) {v w : OctVertex}
    (h : OctVertex.Adjacent v w) : lorentzForm (tangentDir R v w) (tangentDir R v w) = 1 := by
  unfold tangentDir
  simp only [lorentzForm_smul_left, lorentzForm_smul_right, lorentzForm_sub_left,
    lorentzForm_sub_right]
  rw [R.self, R.self, R.edge h, R.edge' h]
  have hs : Real.sinh (r v + r w) ≠ 0 := (sinh_pos_of_pos (by linarith [hr v, hr w])).ne'
  have hc := Real.cosh_sq (r v + r w)
  field_simp
  linear_combination hc

/-- The Lorentz pairing of two tangent directions at `v`: the hyperbolic law of cosines. -/
theorem tangentDir_pairing (R : Realization r A) (hr : ∀ v, 0 < r v) {v w w' : OctVertex}
    (hvw : OctVertex.Adjacent v w) (hvw' : OctVertex.Adjacent v w') (hww' : OctVertex.Adjacent w w') :
    lorentzForm (tangentDir R v w) (tangentDir R v w') =
      (Real.cosh (r v + r w) * Real.cosh (r v + r w') - Real.cosh (r w + r w')) /
        (Real.sinh (r v + r w) * Real.sinh (r v + r w')) := by
  unfold tangentDir
  simp only [lorentzForm_smul_left, lorentzForm_smul_right, lorentzForm_sub_left,
    lorentzForm_sub_right]
  simp only [R.self, R.edge hww', R.edge' hvw, R.edge hvw']
  have hs : Real.sinh (r v + r w) ≠ 0 := (sinh_pos_of_pos (by linarith [hr v, hr w])).ne'
  have hs' : Real.sinh (r v + r w') ≠ 0 := (sinh_pos_of_pos (by linarith [hr v, hr w'])).ne'
  field_simp
  ring

/-- `cos (faceAngle) = 1 - 2 sin² (faceAngle / 2)`. -/
theorem cos_faceAngle {xv xa xb : ℝ} (hv : 1 < xv) (ha : 1 < xa) (hb : 1 < xb) :
    Real.cos (faceAngle xv xa xb) = 1 - 2 * halfAngleSinSq xv xa xb := by
  unfold faceAngle
  have h0 := halfAngleSinSq_pos hv ha hb
  have h1 := halfAngleSinSq_lt_one hv ha hb
  rw [Real.cos_two_mul, Real.cos_arcsin, Real.sq_sqrt h0.le]
  rw [Real.sq_sqrt (by linarith)]
  ring

/-- The pairing of consecutive tangent directions is the cosine of the CP face angle. -/
theorem tangentDir_pairing_eq_cos (R : Realization r A) (hr : ∀ v, 0 < r v) {v w w' : OctVertex}
    (hvw : OctVertex.Adjacent v w) (hvw' : OctVertex.Adjacent v w') (hww' : OctVertex.Adjacent w w') :
    lorentzForm (tangentDir R v w) (tangentDir R v w') =
      Real.cos (faceAngle (xOfRadius r v) (xOfRadius r w) (xOfRadius r w')) := by
  have hxv := one_lt_xOfRadius r (hr v)
  have hxw := one_lt_xOfRadius r (hr w)
  have hxw' := one_lt_xOfRadius r (hr w')
  rw [cos_faceAngle hxv hxw hxw', tangentDir_pairing R hr hvw hvw' hww']
  unfold xOfRadius
  rw [← halfAngleSinSq_eq_sinh (hr v) (hr w) (hr w')]
  have hs : Real.sinh (r v + r w) ≠ 0 := (sinh_pos_of_pos (by linarith [hr v, hr w])).ne'
  have hs' : Real.sinh (r v + r w') ≠ 0 := (sinh_pos_of_pos (by linarith [hr v, hr w'])).ne'
  rw [div_eq_iff (mul_ne_zero hs hs')]
  have key : Real.cosh (r v + r w) * Real.cosh (r v + r w') - Real.sinh (r v + r w) * Real.sinh (r v + r w') =
      Real.cosh (r w - r w') := by
    rw [← Real.cosh_sub]; congr 1; ring
  have hsub := Real.cosh_sub (r w) (r w')
  have hadd := Real.cosh_add (r w) (r w')
  field_simp
  linear_combination key + hsub - hadd

/-! ## Spatial positivity on the orthogonal complement of a unit timelike vector -/

theorem spatial_nonneg_of_orth {X y : Fin 4 → ℝ} (hX : lorentzForm X X = -1)
    (hy : lorentzForm y X = 0) : 0 ≤ lorentzForm y y := by
  unfold lorentzForm at *
  have hX3 : 0 < X 3 ^ 2 := by nlinarith [sq_nonneg (X 0), sq_nonneg (X 1), sq_nonneg (X 2)]
  have key : (y 0 * y 0 + y 1 * y 1 + y 2 * y 2 - y 3 * y 3) * X 3 ^ 2 =
      (y 0 * y 0 + y 1 * y 1 + y 2 * y 2) * (1 + (X 0 * X 0 + X 1 * X 1 + X 2 * X 2)) -
        (y 0 * X 0 + y 1 * X 1 + y 2 * X 2) ^ 2 := by
    have h3 : y 3 * X 3 = y 0 * X 0 + y 1 * X 1 + y 2 * X 2 := by linarith
    have hX3' : X 3 ^ 2 = 1 + (X 0 * X 0 + X 1 * X 1 + X 2 * X 2) := by linarith
    calc (y 0 * y 0 + y 1 * y 1 + y 2 * y 2 - y 3 * y 3) * X 3 ^ 2
        = (y 0 * y 0 + y 1 * y 1 + y 2 * y 2) * X 3 ^ 2 - (y 3 * X 3) ^ 2 := by ring
      _ = _ := by rw [h3, hX3']
  have hnonneg : 0 ≤ (y 0 * y 0 + y 1 * y 1 + y 2 * y 2 - y 3 * y 3) * X 3 ^ 2 := by
    rw [key]
    nlinarith [sq_nonneg (y 0 * X 1 - y 1 * X 0), sq_nonneg (y 0 * X 2 - y 2 * X 0),
      sq_nonneg (y 1 * X 2 - y 2 * X 1), sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  exact nonneg_of_mul_nonneg_left hnonneg hX3

theorem spatial_eq_zero_of_orth {X y : Fin 4 → ℝ} (hX : lorentzForm X X = -1)
    (hy : lorentzForm y X = 0) (h0 : lorentzForm y y = 0) : y = 0 := by
  unfold lorentzForm at *
  have hX3 : 0 < X 3 ^ 2 := by nlinarith [sq_nonneg (X 0), sq_nonneg (X 1), sq_nonneg (X 2)]
  have h3 : y 3 * X 3 = y 0 * X 0 + y 1 * X 1 + y 2 * X 2 := by linarith
  have hX3' : X 3 ^ 2 = 1 + (X 0 * X 0 + X 1 * X 1 + X 2 * X 2) := by linarith
  have key : (y 0 * y 0 + y 1 * y 1 + y 2 * y 2) * X 3 ^ 2 = (y 3 * X 3) ^ 2 := by
    have : y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = y 3 * y 3 := by linarith
    rw [this]; ring
  rw [h3, hX3'] at key
  have hsp : y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = 0 := by
    nlinarith [sq_nonneg (y 0 * X 1 - y 1 * X 0), sq_nonneg (y 0 * X 2 - y 2 * X 0),
      sq_nonneg (y 1 * X 2 - y 2 * X 1), sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  have hy0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  have hy1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  have hy2 : y 2 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  have hX3ne : X 3 ≠ 0 := by intro h; rw [h] at hX3; simp at hX3
  have hy3 : y 3 = 0 := by
    rw [hy0, hy1, hy2] at h3
    have : y 3 * X 3 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hX3ne
  funext k
  fin_cases k <;> simp [hy0, hy1, hy2, hy3]

/-! ## The link plane at `v̄ = opposite v₀` -/

section linkPlane

variable (R : Realization r A)

/-- The functional `y ↦ ⟨y, X⟩_L`. -/
def lorentzFunctional (X : Fin 4 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun y := lorentzForm y X
  map_add' a b := lorentzForm_add_left a b X
  map_smul' c a := by simp only [RingHom.id_apply, smul_eq_mul]; exact lorentzForm_smul_left c a X

theorem lorentzFunctional_apply (X y : Fin 4 → ℝ) : lorentzFunctional X y = lorentzForm y X := rfl

/-- The span of the normalized Lorentz columns other than `v₀`. -/
def colSpan (v₀ : OctVertex) : Submodule ℝ (Fin 4 → ℝ) :=
  LinearMap.range (restrictColumns R.lam v₀).mulVecLin

theorem finrank_colSpan_le (v₀ : OctVertex) (hrank : (restrictColumns R.lam v₀).rank ≤ 3) :
    Module.finrank ℝ (colSpan R v₀) ≤ 3 := hrank

theorem X_mem_colSpan (hr : ∀ v, 0 < r v) (v₀ : OctVertex) {w : OctVertex} (hw : w ≠ v₀) :
    R.X w ∈ colSpan R v₀ := by
  refine ⟨Real.sinh (r w) • (Pi.single (⟨w, hw⟩ : {w : OctVertex // w ≠ v₀}) (1 : ℝ) :
    {w : OctVertex // w ≠ v₀} → ℝ), ?_⟩
  funext a
  have hs : Real.sinh (r w) ≠ 0 := (sinh_pos_of_pos (hr w)).ne'
  simp [Matrix.mulVec_single, restrictColumns, Realization.lam, Matrix.col_apply]
  field_simp

theorem opposite_ne (v₀ : OctVertex) : OctVertex.opposite v₀ ≠ v₀ := by
  obtain ⟨i, b⟩ := v₀; cases b <;> simp [OctVertex.opposite]

theorem octLink_opposite_ne (v₀ : OctVertex) (j : Fin 4) :
    octLink (OctVertex.opposite v₀) j ≠ v₀ := by
  revert v₀ j; decide

/-- Consecutive link corners are adjacent (they share a face with the link vertex). -/
theorem octLink_succ_adjacent (v : OctVertex) (j : Fin 4) :
    OctVertex.Adjacent (octLink v j) (octLink v (j + 1)) := by
  unfold OctVertex.Adjacent; revert v j; decide

/-- The four tangent directions at `v̄ = opposite v₀`. -/
def linkDir (v₀ : OctVertex) (j : Fin 4) : Fin 4 → ℝ :=
  tangentDir R (OctVertex.opposite v₀) (octLink (OctVertex.opposite v₀) j)

theorem linkDir_mem_colSpan (hr : ∀ v, 0 < r v) (v₀ : OctVertex) (j : Fin 4) :
    linkDir R v₀ j ∈ colSpan R v₀ := by
  unfold linkDir tangentDir
  apply Submodule.smul_mem
  apply Submodule.sub_mem
  · exact X_mem_colSpan R hr v₀ (octLink_opposite_ne v₀ j)
  · exact Submodule.smul_mem _ _ (X_mem_colSpan R hr v₀ (opposite_ne v₀))

theorem linkDir_orth (v₀ : OctVertex) (j : Fin 4) :
    lorentzForm (linkDir R v₀ j) (R.X (OctVertex.opposite v₀)) = 0 :=
  tangentDir_orth R (octLink_adjacent _ j)

theorem linkDir_unit (hr : ∀ v, 0 < r v) (v₀ : OctVertex) (j : Fin 4) :
    lorentzForm (linkDir R v₀ j) (linkDir R v₀ j) = 1 :=
  tangentDir_unit R hr (octLink_adjacent _ j)

theorem linkDir_pairing (hr : ∀ v, 0 < r v) (v₀ : OctVertex) (j : Fin 4) :
    lorentzForm (linkDir R v₀ j) (linkDir R v₀ (j + 1)) =
      Real.cos (cornerAngle (xOfRadius r) (OctVertex.opposite v₀) j) := by
  unfold linkDir cornerAngle
  exact tangentDir_pairing_eq_cos R hr (octLink_adjacent _ _) (octLink_adjacent _ _)
    (octLink_succ_adjacent _ _)

theorem cornerAngle_pos' (hr : ∀ v, 0 < r v) (v : OctVertex) (j : Fin 4) :
    0 < cornerAngle (xOfRadius r) v j :=
  faceAngle_pos (one_lt_xOfRadius r (hr _)) (one_lt_xOfRadius r (hr _)) (one_lt_xOfRadius r (hr _))

theorem cornerAngle_lt_pi' (hr : ∀ v, 0 < r v) (v : OctVertex) (j : Fin 4) :
    cornerAngle (xOfRadius r) v j < Real.pi :=
  faceAngle_lt_pi (one_lt_xOfRadius r (hr _)) (one_lt_xOfRadius r (hr _)) (one_lt_xOfRadius r (hr _))

/-- The link plane: the column span meets the Lorentz-orthogonal complement of `X_{v̄}`. -/
def linkPlane (v₀ : OctVertex) : Submodule ℝ (Fin 4 → ℝ) :=
  colSpan R v₀ ⊓ LinearMap.ker (lorentzFunctional (R.X (OctVertex.opposite v₀)))

theorem mem_linkPlane_iff (v₀ : OctVertex) (y : Fin 4 → ℝ) :
    y ∈ linkPlane R v₀ ↔ y ∈ colSpan R v₀ ∧ lorentzForm y (R.X (OctVertex.opposite v₀)) = 0 := by
  simp [linkPlane, Submodule.mem_inf, LinearMap.mem_ker, lorentzFunctional_apply]

theorem linkDir_mem_linkPlane (hr : ∀ v, 0 < r v) (v₀ : OctVertex) (j : Fin 4) :
    linkDir R v₀ j ∈ linkPlane R v₀ :=
  (mem_linkPlane_iff R v₀ _).mpr ⟨linkDir_mem_colSpan R hr v₀ j, linkDir_orth R v₀ j⟩

theorem finrank_linkPlane_le_two (hr : ∀ v, 0 < r v) (v₀ : OctVertex)
    (hrank : (restrictColumns R.lam v₀).rank ≤ 3) : Module.finrank ℝ (linkPlane R v₀) ≤ 2 := by
  have hlt : linkPlane R v₀ < colSpan R v₀ := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    have hX : R.X (OctVertex.opposite v₀) ∈ linkPlane R v₀ := by
      rw [heq]; exact X_mem_colSpan R hr v₀ (opposite_ne v₀)
    have := ((mem_linkPlane_iff R v₀ _).mp hX).2
    rw [R.self] at this
    norm_num at this
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h3 := finrank_colSpan_le R v₀ hrank
  omega

/-- The Lorentz form is positive definite on the link plane. -/
theorem linkPlane_pos (v₀ : OctVertex) {y : Fin 4 → ℝ} (hy : y ∈ linkPlane R v₀) (hy0 : y ≠ 0) :
    0 < lorentzForm y y := by
  have horth := ((mem_linkPlane_iff R v₀ y).mp hy).2
  have hX := R.self (OctVertex.opposite v₀)
  rcases (spatial_nonneg_of_orth hX horth).lt_or_eq with h | h
  · exact h
  · exact absurd (spatial_eq_zero_of_orth hX horth h.symm) hy0

/-! ### The canonical frame -/

/-- `θ₀`, the first corner angle at `v̄ = opposite v₀`. -/
def theta0 (r : OctVertex → ℝ) (v₀ : OctVertex) : ℝ :=
  cornerAngle (xOfRadius r) (OctVertex.opposite v₀) 0

theorem sin_theta0_pos (hr : ∀ v, 0 < r v) (v₀ : OctVertex) : 0 < Real.sin (theta0 r v₀) :=
  Real.sin_pos_of_pos_of_lt_pi (cornerAngle_pos' hr _ _) (cornerAngle_lt_pi' hr _ _)

/-- `e₁ = d_0`. -/
def frame1 (v₀ : OctVertex) : Fin 4 → ℝ := linkDir R v₀ 0

/-- `e₂ = (d_1 - cos θ₀ · d_0) / sin θ₀`. -/
def frame2 (v₀ : OctVertex) : Fin 4 → ℝ :=
  (Real.sin (theta0 r v₀))⁻¹ • (linkDir R v₀ 1 - Real.cos (theta0 r v₀) • linkDir R v₀ 0)

theorem linkDir_01 (hr : ∀ v, 0 < r v) (v₀ : OctVertex) :
    lorentzForm (linkDir R v₀ 0) (linkDir R v₀ 1) = Real.cos (theta0 r v₀) :=
  linkDir_pairing R hr v₀ 0

theorem frame1_unit (hr : ∀ v, 0 < r v) (v₀ : OctVertex) :
    lorentzForm (frame1 R v₀) (frame1 R v₀) = 1 :=
  linkDir_unit R hr v₀ 0

theorem frame_orth (hr : ∀ v, 0 < r v) (v₀ : OctVertex) :
    lorentzForm (frame1 R v₀) (frame2 R v₀) = 0 := by
  unfold frame1 frame2
  rw [lorentzForm_smul_right, lorentzForm_sub_right, lorentzForm_smul_right, linkDir_01 R hr,
    linkDir_unit R hr]
  ring

theorem frame_orth' (hr : ∀ v, 0 < r v) (v₀ : OctVertex) :
    lorentzForm (frame2 R v₀) (frame1 R v₀) = 0 := by
  rw [lorentzForm_comm]; exact frame_orth R hr v₀

theorem frame2_unit (hr : ∀ v, 0 < r v) (v₀ : OctVertex) :
    lorentzForm (frame2 R v₀) (frame2 R v₀) = 1 := by
  unfold frame2
  simp only [lorentzForm_smul_left, lorentzForm_smul_right, lorentzForm_sub_left,
    lorentzForm_sub_right]
  rw [linkDir_unit R hr, linkDir_unit R hr, linkDir_01 R hr, lorentzForm_comm (linkDir R v₀ 1),
    linkDir_01 R hr]
  have hs : Real.sin (theta0 r v₀) ≠ 0 := (sin_theta0_pos hr v₀).ne'
  have hsc := Real.sin_sq_add_cos_sq (theta0 r v₀)
  field_simp
  linarith [hsc]

theorem frame1_mem (hr : ∀ v, 0 < r v) (v₀ : OctVertex) : frame1 R v₀ ∈ linkPlane R v₀ :=
  linkDir_mem_linkPlane R hr v₀ 0

theorem frame2_mem (hr : ∀ v, 0 < r v) (v₀ : OctVertex) : frame2 R v₀ ∈ linkPlane R v₀ := by
  unfold frame2
  apply Submodule.smul_mem
  exact Submodule.sub_mem _ (linkDir_mem_linkPlane R hr v₀ 1)
    (Submodule.smul_mem _ _ (linkDir_mem_linkPlane R hr v₀ 0))

theorem frame_linearIndependent (hr : ∀ v, 0 < r v) (v₀ : OctVertex) :
    LinearIndependent ℝ ![frame1 R v₀, frame2 R v₀] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg (fun y => lorentzForm y (frame1 R v₀)) hst
  have h2 := congrArg (fun y => lorentzForm y (frame2 R v₀)) hst
  simp only [lorentzForm_add_left, lorentzForm_smul_left, frame1_unit R hr, frame_orth R hr,
    frame_orth' R hr, frame2_unit R hr] at h1 h2
  have hz1 : lorentzForm (0 : Fin 4 → ℝ) (frame1 R v₀) = 0 := by simp [lorentzForm]
  have hz2 : lorentzForm (0 : Fin 4 → ℝ) (frame2 R v₀) = 0 := by simp [lorentzForm]
  rw [hz1] at h1; rw [hz2] at h2
  constructor <;> linarith

theorem linkPlane_eq_span (hr : ∀ v, 0 < r v) (v₀ : OctVertex)
    (hrank : (restrictColumns R.lam v₀).rank ≤ 3) :
    linkPlane R v₀ = Submodule.span ℝ (Set.range ![frame1 R v₀, frame2 R v₀]) := by
  symm
  have hle : Submodule.span ℝ (Set.range ![frame1 R v₀, frame2 R v₀]) ≤ linkPlane R v₀ := by
    rw [Submodule.span_le]
    rintro w ⟨j, rfl⟩
    fin_cases j
    · exact frame1_mem R hr v₀
    · exact frame2_mem R hr v₀
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![frame1 R v₀, frame2 R v₀])) = 2 := by
    rw [finrank_span_eq_card (frame_linearIndependent R hr v₀)]; simp
  have hmono := Submodule.finrank_mono hle
  have hup := finrank_linkPlane_le_two R hr v₀ hrank
  omega

/-- Expansion in the canonical frame. -/
theorem expand_in_frame (hr : ∀ v, 0 < r v) (v₀ : OctVertex)
    (hrank : (restrictColumns R.lam v₀).rank ≤ 3) {y : Fin 4 → ℝ} (hy : y ∈ linkPlane R v₀) :
    y = lorentzForm y (frame1 R v₀) • frame1 R v₀ + lorentzForm y (frame2 R v₀) • frame2 R v₀ := by
  rw [linkPlane_eq_span R hr v₀ hrank, Submodule.mem_span_range_iff_exists_fun] at hy
  obtain ⟨c, hc⟩ := hy
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  rw [← hc]
  simp only [lorentzForm_add_left, lorentzForm_smul_left, frame1_unit R hr, frame_orth R hr,
    frame_orth' R hr, frame2_unit R hr, mul_one, mul_zero, add_zero, zero_add]

/-- The pairing of two plane vectors in frame coordinates. -/
theorem pairing_in_frame (hr : ∀ v, 0 < r v) (v₀ : OctVertex)
    (hrank : (restrictColumns R.lam v₀).rank ≤ 3) {y : Fin 4 → ℝ} (hy : y ∈ linkPlane R v₀)
    (z : Fin 4 → ℝ) :
    lorentzForm y z =
      lorentzForm y (frame1 R v₀) * lorentzForm z (frame1 R v₀) +
        lorentzForm y (frame2 R v₀) * lorentzForm z (frame2 R v₀) := by
  conv_lhs => rw [expand_in_frame R hr v₀ hrank hy]
  rw [lorentzForm_add_left, lorentzForm_smul_left, lorentzForm_smul_left, lorentzForm_comm _ z,
    lorentzForm_comm _ z]

/-! ### Complex coordinates and the fold-free hypothesis -/

/-- The complex coordinate of `d_j` in the canonical frame. -/
def linkCoord (v₀ : OctVertex) (j : Fin 4) : ℂ :=
  ⟨lorentzForm (linkDir R v₀ j) (frame1 R v₀), lorentzForm (linkDir R v₀ j) (frame2 R v₀)⟩

theorem norm_linkCoord (hr : ∀ v, 0 < r v) (v₀ : OctVertex)
    (hrank : (restrictColumns R.lam v₀).rank ≤ 3) (j : Fin 4) : ‖linkCoord R v₀ j‖ = 1 := by
  have h := pairing_in_frame R hr v₀ hrank (linkDir_mem_linkPlane R hr v₀ j) (linkDir R v₀ j)
  rw [linkDir_unit R hr] at h
  have hsq : ‖linkCoord R v₀ j‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [linkCoord]
    linarith
  have hn := norm_nonneg (linkCoord R v₀ j)
  nlinarith

theorem turn_re (hr : ∀ v, 0 < r v) (v₀ : OctVertex) (hrank : (restrictColumns R.lam v₀).rank ≤ 3)
    (j : Fin 4) :
    (turn (linkCoord R v₀) j).re = Real.cos (cornerAngle (xOfRadius r) (OctVertex.opposite v₀) j) := by
  rw [← linkDir_pairing R hr v₀ j, pairing_in_frame R hr v₀ hrank (linkDir_mem_linkPlane R hr v₀ j)
    (linkDir R v₀ (j + 1))]
  simp [turn, linkCoord, Complex.mul_re]

/-- The oriented area of consecutive link directions in the canonical frame. -/
def turnArea (v₀ : OctVertex) (j : Fin 4) : ℝ :=
  lorentzForm (linkDir R v₀ j) (frame1 R v₀) * lorentzForm (linkDir R v₀ (j + 1)) (frame2 R v₀) -
    lorentzForm (linkDir R v₀ j) (frame2 R v₀) * lorentzForm (linkDir R v₀ (j + 1)) (frame1 R v₀)

theorem turn_im (v₀ : OctVertex) (j : Fin 4) : (turn (linkCoord R v₀) j).im = turnArea R v₀ j := by
  simp only [turn, linkCoord, turnArea, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The canonical positive-turn proxy for the paper's fold-free hypothesis: every consecutive
oriented area in the canonical frame is positive.  In the rank-drop regime every increment is
nonzero (its angle lies in `(0, π)`), absence of complete reversals makes consecutive increment
signs equal, and `turnArea 0 = sin θ₀ > 0` selects the positive orientation; the implication from
the bend hypotheses to this predicate is not formalized here. -/
def PositiveLinkTurns (v₀ : OctVertex) : Prop := ∀ j, 0 < turnArea R v₀ j

theorem turnArea_zero (hr : ∀ v, 0 < r v) (v₀ : OctVertex) :
    turnArea R v₀ 0 = Real.sin (theta0 r v₀) := by
  unfold turnArea frame1 frame2
  have h1 : linkDir R v₀ (0 + 1) = linkDir R v₀ 1 := rfl
  rw [h1]
  simp only [lorentzForm_smul_right, lorentzForm_sub_right, linkDir_unit R hr,
    lorentzForm_comm (linkDir R v₀ 1) (linkDir R v₀ 0), linkDir_01 R hr]
  have hs : Real.sin (theta0 r v₀) ≠ 0 := (sin_theta0_pos hr v₀).ne'
  have hsc := Real.sin_sq_add_cos_sq (theta0 r v₀)
  field_simp
  linarith [hsc]

/-- A positively turning link on the plane is not short. -/
theorem link_not_short (hr : ∀ v, 0 < r v) (v₀ : OctVertex)
    (hrank : (restrictColumns R.lam v₀).rank ≤ 3) (hfold : PositiveLinkTurns R v₀) :
    ¬ (∑ j : Fin 4, cornerAngle (xOfRadius r) (OctVertex.opposite v₀) j < 2 * Real.pi) := by
  have h := closed_link_not_short (linkCoord R v₀)
    (fun j => cornerAngle (xOfRadius r) (OctVertex.opposite v₀) j)
    (norm_linkCoord R hr v₀ hrank) (fun j => cornerAngle_pos' hr _ j)
    (fun j => cornerAngle_lt_pi' hr _ j) (turn_re R hr v₀ hrank)
    (fun j => by rw [turn_im]; exact hfold j)
  rw [Fin.sum_univ_four]
  exact h

end linkPlane

/-! ## The assembled `n_2 ≠ 0` -/

/-- `n_2 ≠ 0` (paper Section 8): for a realization with full Lorentz span, a two-dimensional
two-tie kernel spanned by the displayed basis, strict VGP, and positively turning links at the
opposite vertices of pair 2, the Gale factor `n_2 = (p_2 + q_2)(p_2 - q_2)` is nonzero. -/
theorem n2_ne_zero (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsurj : Function.Surjective (R.lorentzGram hr).Λ.mulVec) (p q : Fin 3 → ℝ)
    (hspan : kerSpace (xOfRadius r) A = Submodule.span ℝ (Set.range ![tiedDiff, pairVector p q]))
    (hfin : Module.finrank ℝ (kerSpace (xOfRadius r) A) = 2)
    (hVGP : StrictVGP (xOfRadius r))
    (hfold : ∀ v₀ : OctVertex, v₀.1 = 2 → PositiveLinkTurns R v₀) :
    (p 2 + q 2) * (p 2 - q 2) ≠ 0 := by
  intro hn2
  obtain ⟨v₀, hv2, hvan⟩ := kernel_vanishes_of_n2_zero (xOfRadius r) A p q hspan hn2
  have hrank : (restrictColumns R.lam v₀).rank ≤ 3 :=
    five_columns_rank_le_three (R.lorentzGram hr) hsurj hfin v₀ hvan
  have hns := link_not_short R hr v₀ hrank (hfold v₀ hv2)
  apply hns
  have hdef := hVGP (OctVertex.opposite v₀)
  unfold defect at hdef
  linarith

end

end Packing.Octahedron
