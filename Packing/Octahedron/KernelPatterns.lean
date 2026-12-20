import Packing.Octahedron.TwoTieKernel
import Mathlib

/-!
# Kernel patterns of the normalized Gram (table (8.6f), lemma C7 case 2)

`kerSpace x A = ker Ĝ` as a submodule.  Every vector is `pairVector p q` with
`p_i = (v_{A_i} + v_{B_i})/2`, `q_i = (v_{A_i} - v_{B_i})/2`
(`A_i = (i,false)`, `B_i = (i,true)`), so the audited kernel equations
`kernel_iff` (8.6b) describe every kernel vector through
`α(v) = Σ v = 2 Σ p_i` and `β(v) = xᵀ v = Σ (s_i p_i + δ_i q_i)`.

Recovery lemmas: `q_i = β δ_i/(2 B_i)` (`B_i ≠ 0`); `p_i = (α + β s_i/2)/A_i`
(`A_i ≠ 0`); `α + β s_i/2 = 0` (`A_i = 0`); and the saturated
self-consistency `β · w/2 = Σ s_i p_i` with `w = 2 - Σ δ_i²/B_i` (8.6c/8.6d).

Dimension statements (all with `B_i ≠ 0` as hypothesis): all `A_i ≠ 0` gives
`finrank ≤ 2`, and `finrank = 2` forces (8.6e), hence `2w + ST = 0` on a
two-tie; exactly one zero gives `≤ 1`; crossed zeros with distinct sums give
`⊥`; three zeros on `(S,S,T)` give `span {(1,1,-1,-1,0,0)}`; adjacent zeros
`A_0 = A_1 = 0` on `(S,S,T)` give `finrank = 2 ↔ A_2 (2w + S²) = 2 (S-T)²`.
The physical inputs `B_i > 0` and `n_2 ≠ 0` are not used.
-/

namespace Packing.Octahedron

open Matrix

noncomputable section

/-- The kernel of `Ĝ`. -/
def kerSpace (x : OctVertex → ℝ) (A : OppositeParams) : Submodule ℝ (OctVertex → ℝ) :=
  LinearMap.ker (Matrix.toLin' (normalizedGram x A))

theorem mem_kerSpace_iff (x : OctVertex → ℝ) (A : OppositeParams) (v : OctVertex → ℝ) :
    v ∈ kerSpace x A ↔ normalizedGram x A *ᵥ v = 0 := by
  simp [kerSpace, LinearMap.mem_ker, Matrix.toLin'_apply]

/-- Pair means and half-differences of a vector. -/
def pOf (v : OctVertex → ℝ) (i : Fin 3) : ℝ := (v (i, false) + v (i, true)) / 2
def qOf (v : OctVertex → ℝ) (i : Fin 3) : ℝ := (v (i, false) - v (i, true)) / 2

theorem pairVector_pOf_qOf (v : OctVertex → ℝ) : pairVector (pOf v) (qOf v) = v := by
  funext u
  rcases u with ⟨i, b⟩
  cases b <;> simp [pairVector, pOf, qOf] <;> ring

theorem pOf_pairVector (p q : Fin 3 → ℝ) : pOf (pairVector p q) = p := by
  funext i; simp [pOf, pairVector]

theorem qOf_pairVector (p q : Fin 3 → ℝ) : qOf (pairVector p q) = q := by
  funext i; simp [qOf, pairVector]

/-- Pair sums and differences of `x`. -/
def sOf (x : OctVertex → ℝ) (i : Fin 3) : ℝ := x (i, false) + x (i, true)
def dOf (x : OctVertex → ℝ) (i : Fin 3) : ℝ := x (i, false) - x (i, true)

/-- `α(v) = Σ v` and `β(v) = xᵀ v`. -/
def alphaOf (v : OctVertex → ℝ) : ℝ := ∑ u, v u
def betaOf (x v : OctVertex → ℝ) : ℝ := x ⬝ᵥ v

theorem alphaOf_pairVector (p q : Fin 3 → ℝ) :
    alphaOf (pairVector p q) = 2 * (p 0 + p 1 + p 2) := sum_pairVector p q

theorem betaOf_pairVector (x : OctVertex → ℝ) (p q : Fin 3 → ℝ) :
    betaOf x (pairVector p q) =
      sOf x 0 * p 0 + dOf x 0 * q 0 + (sOf x 1 * p 1 + dOf x 1 * q 1) +
        (sOf x 2 * p 2 + dOf x 2 * q 2) := by
  simp [betaOf, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, pairVector, sOf, dOf]
  ring

/-- `(8.6c)`: the scalar `w = 2 - Σ δ_i²/B_i`. -/
def wOf (x : OctVertex → ℝ) (A : OppositeParams) : ℝ :=
  2 - (dOf x 0 ^ 2 / (4 - A 0) + dOf x 1 ^ 2 / (4 - A 1) + dOf x 2 ^ 2 / (4 - A 2))

/-! ## Recovery lemmas from the kernel equations -/

section recovery

variable {x : OctVertex → ℝ} {A : OppositeParams} {p q : Fin 3 → ℝ}

theorem kernel_eq_A (h : normalizedGram x A *ᵥ pairVector p q = 0) (i : Fin 3) :
    A i * p i = 2 * (p 0 + p 1 + p 2) + betaOf x (pairVector p q) * sOf x i / 2 :=
  ((kernel_iff x A p q).1 h i).1

theorem kernel_eq_B (h : normalizedGram x A *ᵥ pairVector p q = 0) (i : Fin 3) :
    (4 - A i) * q i = betaOf x (pairVector p q) * dOf x i / 2 :=
  ((kernel_iff x A p q).1 h i).2

/-- `q_i = β δ_i/(2 B_i)`. -/
theorem kernel_q_eq (h : normalizedGram x A *ᵥ pairVector p q = 0) (i : Fin 3)
    (hB : 4 - A i ≠ 0) :
    q i = betaOf x (pairVector p q) * dOf x i / (2 * (4 - A i)) := by
  have := kernel_eq_B h i
  field_simp
  linear_combination 2 * this

/-- `p_i = (α + β s_i/2)/A_i` when `A_i ≠ 0`. -/
theorem kernel_p_eq (h : normalizedGram x A *ᵥ pairVector p q = 0) (i : Fin 3)
    (hA : A i ≠ 0) :
    p i = (2 * (p 0 + p 1 + p 2) + betaOf x (pairVector p q) * sOf x i / 2) / A i := by
  rw [eq_div_iff hA]
  have := kernel_eq_A h i
  linear_combination this

/-- `α + β s_i/2 = 0` when `A_i = 0`. -/
theorem kernel_zero_row (h : normalizedGram x A *ᵥ pairVector p q = 0) (i : Fin 3)
    (hA : A i = 0) :
    2 * (p 0 + p 1 + p 2) + betaOf x (pairVector p q) * sOf x i / 2 = 0 := by
  have := kernel_eq_A h i
  rw [hA] at this
  linarith

/-- The saturated self-consistency (8.6d): `β w/2 = Σ s_i p_i`. -/
theorem kernel_beta_w (h : normalizedGram x A *ᵥ pairVector p q = 0)
    (hB : ∀ i, 4 - A i ≠ 0) :
    betaOf x (pairVector p q) * wOf x A / 2 =
      sOf x 0 * p 0 + sOf x 1 * p 1 + sOf x 2 * p 2 := by
  have hb := betaOf_pairVector x p q
  have q0 := kernel_q_eq h 0 (hB 0)
  have q1 := kernel_q_eq h 1 (hB 1)
  have q2 := kernel_q_eq h 2 (hB 2)
  set β := betaOf x (pairVector p q) with hβ
  rw [q0, q1, q2] at hb
  unfold wOf
  have h0 := hB 0; have h1 := hB 1; have h2 := hB 2
  field_simp
  field_simp at hb
  linear_combination hb

/-- With `α = β = 0` and all `A_i, B_i ≠ 0`, a kernel vector vanishes. -/
theorem kernel_zero_of_ab (h : normalizedGram x A *ᵥ pairVector p q = 0)
    (hA : ∀ i, A i ≠ 0) (hB : ∀ i, 4 - A i ≠ 0)
    (hα : 2 * (p 0 + p 1 + p 2) = 0) (hβ : betaOf x (pairVector p q) = 0) :
    pairVector p q = 0 := by
  have hp : ∀ i, p i = 0 := by
    intro i
    have := kernel_eq_A h i
    rw [hα, hβ] at this
    simpa [hA i] using this
  have hq : ∀ i, q i = 0 := by
    intro i
    have := kernel_eq_B h i
    rw [hβ] at this
    simpa [hB i] using this
  funext u
  rcases u with ⟨i, b⟩
  cases b <;> simp [pairVector, hp, hq]

end recovery

/-! ## The `(α, β)` map and the all-nonzero bound -/

/-- `v ↦ (Σ v, xᵀ v)` as a linear map. -/
def abMap (x : OctVertex → ℝ) : (OctVertex → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  Matrix.mulVecLin (Matrix.of ![fun _ => (1 : ℝ), x])

theorem abMap_apply_zero (x v : OctVertex → ℝ) : abMap x v 0 = alphaOf v := by
  simp [abMap, Matrix.mulVec, dotProduct, alphaOf]

theorem abMap_apply_one (x v : OctVertex → ℝ) : abMap x v 1 = betaOf x v := by
  simp [abMap, Matrix.mulVec, dotProduct, betaOf]

/-- All `A_i ≠ 0`: the `(α, β)` map is injective on the kernel. -/
theorem abMap_injective_allNonzero (x : OctVertex → ℝ) (A : OppositeParams)
    (hA : ∀ i, A i ≠ 0) (hB : ∀ i, 4 - A i ≠ 0) :
    Function.Injective ((abMap x).comp (kerSpace x A).subtype) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨v, hv⟩ h0
  have hv' : normalizedGram x A *ᵥ v = 0 := (mem_kerSpace_iff x A v).1 hv
  have h0' : abMap x v = 0 := by simpa using h0
  have hα : alphaOf v = 0 := by rw [← abMap_apply_zero, h0']; rfl
  have hβ : betaOf x v = 0 := by rw [← abMap_apply_one, h0']; rfl
  rw [← pairVector_pOf_qOf v] at hv' hα hβ
  rw [alphaOf_pairVector] at hα
  have := kernel_zero_of_ab hv' hA hB hα hβ
  rw [pairVector_pOf_qOf] at this
  exact Subtype.ext this

/-- All `A_i, B_i ≠ 0`: `finrank (ker Ĝ) ≤ 2`. -/
theorem finrank_kerSpace_le_two (x : OctVertex → ℝ) (A : OppositeParams)
    (hA : ∀ i, A i ≠ 0) (hB : ∀ i, 4 - A i ≠ 0) :
    Module.finrank ℝ (kerSpace x A) ≤ 2 := by
  have := LinearMap.finrank_le_finrank_of_injective (abMap_injective_allNonzero x A hA hB)
  simpa [Module.finrank_fin_fun] using this

/-- A vector vanishes when its pair means and half-differences vanish. -/
theorem eq_zero_of_pOf_qOf (v : OctVertex → ℝ) (hp : ∀ i, pOf v i = 0) (hq : ∀ i, qOf v i = 0) :
    v = 0 := by
  rw [← pairVector_pOf_qOf v]
  funext u
  rcases u with ⟨i, b⟩
  cases b <;> simp [pairVector, hp, hq]

/-- If two of three coordinates vanish and the sum vanishes, so does the third. -/
theorem fin3_sum_zero (p : Fin 3 → ℝ) (i0 : Fin 3) (hsum : p 0 + p 1 + p 2 = 0)
    (h : ∀ j, j ≠ i0 → p j = 0) : p i0 = 0 := by
  fin_cases i0
  · have h1 := h 1 (by decide); have h2 := h 2 (by decide)
    show p 0 = 0; linarith
  · have h0 := h 0 (by decide); have h2 := h 2 (by decide)
    show p 1 = 0; linarith
  · have h0 := h 0 (by decide); have h1 := h 1 (by decide)
    show p 2 = 0; linarith

/-! ## `finrank = 2` forces (8.6e), hence the collision equation on a two-tie -/

theorem kernel_8_6e_of_finrank_two (x : OctVertex → ℝ) (A : OppositeParams)
    (hA : ∀ i, A i ≠ 0) (hB : ∀ i, 4 - A i ≠ 0)
    (hdim : Module.finrank ℝ (kerSpace x A) = 2) :
    2 * (1 / A 0 + 1 / A 1 + 1 / A 2) = 1 ∧
      sOf x 0 / A 0 + sOf x 1 / A 1 + sOf x 2 / A 2 = 0 ∧
      sOf x 0 ^ 2 / A 0 + sOf x 1 ^ 2 / A 1 + sOf x 2 ^ 2 / A 2 = wOf x A := by
  set f := (abMap x).comp (kerSpace x A).subtype with hf
  have hinj : Function.Injective f := abMap_injective_allNonzero x A hA hB
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hdim, Module.finrank_fin_fun])).1 hinj
  obtain ⟨⟨v1, hv1⟩, h1⟩ := hsurj ![1, 0]
  obtain ⟨⟨v2, hv2⟩, h2⟩ := hsurj ![0, 1]
  have hv1' : normalizedGram x A *ᵥ v1 = 0 := (mem_kerSpace_iff x A v1).1 hv1
  have hv2' : normalizedGram x A *ᵥ v2 = 0 := (mem_kerSpace_iff x A v2).1 hv2
  have a1 : alphaOf v1 = 1 := by
    rw [← abMap_apply_zero]; have := congrFun h1 0; simpa [hf] using this
  have b1 : betaOf x v1 = 0 := by
    rw [← abMap_apply_one]; have := congrFun h1 1; simpa [hf] using this
  have a2 : alphaOf v2 = 0 := by
    rw [← abMap_apply_zero]; have := congrFun h2 0; simpa [hf] using this
  have b2 : betaOf x v2 = 1 := by
    rw [← abMap_apply_one]; have := congrFun h2 1; simpa [hf] using this
  rw [← pairVector_pOf_qOf v1] at hv1' a1 b1
  rw [← pairVector_pOf_qOf v2] at hv2' a2 b2
  rw [alphaOf_pairVector] at a1 a2
  have hp1 : ∀ i, pOf v1 i = 1 / A i := by
    intro i; rw [kernel_p_eq hv1' i (hA i), a1, b1]; ring
  have hq1 : ∀ i, qOf v1 i = 0 := by
    intro i; rw [kernel_q_eq hv1' i (hB i), b1]; ring
  have hp2 : ∀ i, pOf v2 i = sOf x i / (2 * A i) := by
    intro i; rw [kernel_p_eq hv2' i (hA i), a2, b2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hp1 0, hp1 1, hp1 2] at a1; exact a1
  · have hb := betaOf_pairVector x (pOf v1) (qOf v1)
    rw [b1, hp1 0, hp1 1, hp1 2, hq1 0, hq1 1, hq1 2] at hb
    linear_combination -hb
  · have hw := kernel_beta_w hv2' hB
    rw [b2, hp2 0, hp2 1, hp2 2] at hw
    have e : sOf x 0 ^ 2 / A 0 + sOf x 1 ^ 2 / A 1 + sOf x 2 ^ 2 / A 2 =
        2 * (sOf x 0 * (sOf x 0 / (2 * A 0)) + sOf x 1 * (sOf x 1 / (2 * A 1)) +
          sOf x 2 * (sOf x 2 / (2 * A 2))) := by ring
    rw [e, ← hw]; ring

/-- On a two-tie `(S, S, T)`, `S ≠ T`, a two-dimensional kernel with all
`A_i ≠ 0` forces the collision equation `2w + ST = 0`. -/
theorem kernel_two_tie_collision (x : OctVertex → ℝ) (A : OppositeParams)
    (hA : ∀ i, A i ≠ 0) (hB : ∀ i, 4 - A i ≠ 0)
    (hdim : Module.finrank ℝ (kerSpace x A) = 2) (S T : ℝ)
    (hs0 : sOf x 0 = S) (hs1 : sOf x 1 = S) (hs2 : sOf x 2 = T) :
    2 * wOf x A + S * T = 0 := by
  obtain ⟨e1, e2, e3⟩ := kernel_8_6e_of_finrank_two x A hA hB hdim
  rw [hs0, hs1, hs2] at e2 e3
  linear_combination (-2) * e3 + (-(S * T)) * e1 + (2 * (S + T)) * e2

/-! ## Exactly one zero: `finrank ≤ 1` -/

/-- `v ↦ β(v)` as a linear map. -/
def bMap (x : OctVertex → ℝ) : (OctVertex → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj 1).comp (abMap x)

theorem bMap_apply (x v : OctVertex → ℝ) : bMap x v = betaOf x v := by
  simp [bMap, abMap_apply_one]

/-- With exactly one zero `A_{i0} = 0` and all `B_i ≠ 0`, `β` is injective on the kernel. -/
theorem bMap_injective_oneZero (x : OctVertex → ℝ) (A : OppositeParams) (i0 : Fin 3)
    (hA0 : A i0 = 0) (hA : ∀ i, i ≠ i0 → A i ≠ 0) (hB : ∀ i, 4 - A i ≠ 0) :
    Function.Injective ((bMap x).comp (kerSpace x A).subtype) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨v, hv⟩ h0
  have hv' : normalizedGram x A *ᵥ v = 0 := (mem_kerSpace_iff x A v).1 hv
  have hβ : betaOf x v = 0 := by rw [← bMap_apply]; simpa using h0
  rw [← pairVector_pOf_qOf v] at hv' hβ
  have hα : 2 * (pOf v 0 + pOf v 1 + pOf v 2) = 0 := by
    have := kernel_zero_row hv' i0 hA0
    rw [hβ] at this; linarith
  have hq : ∀ i, qOf v i = 0 := by
    intro i; rw [kernel_q_eq hv' i (hB i), hβ]; ring
  have hpo : ∀ i, i ≠ i0 → pOf v i = 0 := by
    intro i hi; rw [kernel_p_eq hv' i (hA i hi), hα, hβ]; ring
  have hp : ∀ i, pOf v i = 0 := by
    intro i
    by_cases hi : i = i0
    · rw [hi]; exact fin3_sum_zero (pOf v) i0 (by linarith) hpo
    · exact hpo i hi
  exact Subtype.ext (eq_zero_of_pOf_qOf v hp hq)

theorem finrank_kerSpace_le_one (x : OctVertex → ℝ) (A : OppositeParams) (i0 : Fin 3)
    (hA0 : A i0 = 0) (hA : ∀ i, i ≠ i0 → A i ≠ 0) (hB : ∀ i, 4 - A i ≠ 0) :
    Module.finrank ℝ (kerSpace x A) ≤ 1 := by
  have := LinearMap.finrank_le_finrank_of_injective (bMap_injective_oneZero x A i0 hA0 hA hB)
  simpa [Module.finrank_self] using this

/-! ## Crossed zeros with distinct sums: trivial kernel -/

/-- `A_0 = A_2 = 0`, `A_1 ≠ 0`, `s_0 ≠ s_2`: `ker Ĝ = ⊥`. -/
theorem kerSpace_eq_bot_crossed02 (x : OctVertex → ℝ) (A : OppositeParams)
    (h0 : A 0 = 0) (h2 : A 2 = 0) (h1 : A 1 ≠ 0) (hs : sOf x 0 ≠ sOf x 2)
    (hB : ∀ i, 4 - A i ≠ 0) : kerSpace x A = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hv' : normalizedGram x A *ᵥ v = 0 := (mem_kerSpace_iff x A v).1 hv
  rw [← pairVector_pOf_qOf v] at hv'
  have r0 := kernel_zero_row hv' 0 h0
  have r2 := kernel_zero_row hv' 2 h2
  have hβ : betaOf x (pairVector (pOf v) (qOf v)) = 0 := by
    have : betaOf x (pairVector (pOf v) (qOf v)) * (sOf x 0 - sOf x 2) = 0 := by
      linear_combination 2 * r0 - 2 * r2
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hs)
  have hα : 2 * (pOf v 0 + pOf v 1 + pOf v 2) = 0 := by rw [hβ] at r0; linarith
  have hq : ∀ i, qOf v i = 0 := by
    intro i; rw [kernel_q_eq hv' i (hB i), hβ]; ring
  have hp1 : pOf v 1 = 0 := by rw [kernel_p_eq hv' 1 h1, hα, hβ]; ring
  have hb := betaOf_pairVector x (pOf v) (qOf v)
  rw [hβ, hq 0, hq 1, hq 2, hp1] at hb
  have hp0 : pOf v 0 = 0 := by
    have hp2 : pOf v 2 = -pOf v 0 := by linarith
    have : (sOf x 0 - sOf x 2) * pOf v 0 = 0 := by
      rw [hp2] at hb; linear_combination -hb
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hs)
  have hp2 : pOf v 2 = 0 := by linarith
  have hp : ∀ i, pOf v i = 0 := by
    intro i; fin_cases i
    · exact hp0
    · exact hp1
    · exact hp2
  exact eq_zero_of_pOf_qOf v hp hq

/-- `A_1 = A_2 = 0`, `A_0 ≠ 0`, `s_1 ≠ s_2`: `ker Ĝ = ⊥` (the symmetric case). -/
theorem kerSpace_eq_bot_crossed12 (x : OctVertex → ℝ) (A : OppositeParams)
    (h1 : A 1 = 0) (h2 : A 2 = 0) (h0 : A 0 ≠ 0) (hs : sOf x 1 ≠ sOf x 2)
    (hB : ∀ i, 4 - A i ≠ 0) : kerSpace x A = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hv' : normalizedGram x A *ᵥ v = 0 := (mem_kerSpace_iff x A v).1 hv
  rw [← pairVector_pOf_qOf v] at hv'
  have r1 := kernel_zero_row hv' 1 h1
  have r2 := kernel_zero_row hv' 2 h2
  have hβ : betaOf x (pairVector (pOf v) (qOf v)) = 0 := by
    have : betaOf x (pairVector (pOf v) (qOf v)) * (sOf x 1 - sOf x 2) = 0 := by
      linear_combination 2 * r1 - 2 * r2
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hs)
  have hα : 2 * (pOf v 0 + pOf v 1 + pOf v 2) = 0 := by rw [hβ] at r1; linarith
  have hq : ∀ i, qOf v i = 0 := by
    intro i; rw [kernel_q_eq hv' i (hB i), hβ]; ring
  have hp0 : pOf v 0 = 0 := by rw [kernel_p_eq hv' 0 h0, hα, hβ]; ring
  have hb := betaOf_pairVector x (pOf v) (qOf v)
  rw [hβ, hq 0, hq 1, hq 2, hp0] at hb
  have hp1 : pOf v 1 = 0 := by
    have hp2 : pOf v 2 = -pOf v 1 := by linarith
    have : (sOf x 1 - sOf x 2) * pOf v 1 = 0 := by
      rw [hp2] at hb; linear_combination -hb
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hs)
  have hp2 : pOf v 2 = 0 := by linarith
  have hp : ∀ i, pOf v i = 0 := by
    intro i; fin_cases i
    · exact hp0
    · exact hp1
    · exact hp2
  exact eq_zero_of_pOf_qOf v hp hq

/-! ## Three zeros on a two-tie: the kernel is the tied difference line -/

/-- `u = (1,1,-1,-1,0,0)`. -/
def tiedDiff : OctVertex → ℝ := pairVector ![1, -1, 0] 0

theorem tiedDiff_ne_zero : tiedDiff ≠ 0 := by
  intro h
  have := congrFun h (0, false)
  simp [tiedDiff, pairVector] at this

theorem betaOf_tiedDiff (x : OctVertex → ℝ) (hs : sOf x 0 = sOf x 1) : betaOf x tiedDiff = 0 := by
  rw [tiedDiff, betaOf_pairVector]; simp [hs]

/-- `u ∈ ker Ĝ` whenever `A_0 = A_1 = 0` and `s_0 = s_1` (any `A_2`). -/
theorem tiedDiff_mem_kerSpace (x : OctVertex → ℝ) (A : OppositeParams)
    (h0 : A 0 = 0) (h1 : A 1 = 0) (hs : sOf x 0 = sOf x 1) :
    tiedDiff ∈ kerSpace x A := by
  rw [mem_kerSpace_iff, tiedDiff, kernel_iff]
  have hβ : x ⬝ᵥ pairVector ![1, -1, 0] 0 = 0 := betaOf_tiedDiff x hs
  intro i
  rw [hβ]
  fin_cases i <;> simp [h0, h1]

/-- Three zeros on `(S, S, T)`, `S ≠ T`: `ker Ĝ = span {u}`. -/
theorem kerSpace_eq_span_tiedDiff (x : OctVertex → ℝ) (A : OppositeParams)
    (h0 : A 0 = 0) (h1 : A 1 = 0) (h2 : A 2 = 0) (hs : sOf x 0 = sOf x 1)
    (hST : sOf x 0 ≠ sOf x 2) :
    kerSpace x A = Submodule.span ℝ {tiedDiff} := by
  have hB : ∀ i, 4 - A i ≠ 0 := by intro i; fin_cases i <;> simp [h0, h1, h2]
  apply le_antisymm
  · intro v hv
    have hv' : normalizedGram x A *ᵥ v = 0 := (mem_kerSpace_iff x A v).1 hv
    rw [← pairVector_pOf_qOf v] at hv'
    have r0 := kernel_zero_row hv' 0 h0
    have r2 := kernel_zero_row hv' 2 h2
    have hβ : betaOf x (pairVector (pOf v) (qOf v)) = 0 := by
      have : betaOf x (pairVector (pOf v) (qOf v)) * (sOf x 0 - sOf x 2) = 0 := by
        linear_combination 2 * r0 - 2 * r2
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hST)
    have hα : 2 * (pOf v 0 + pOf v 1 + pOf v 2) = 0 := by rw [hβ] at r0; linarith
    have hq : ∀ i, qOf v i = 0 := by
      intro i; rw [kernel_q_eq hv' i (hB i), hβ]; ring
    have hw := kernel_beta_w hv' hB
    rw [hβ, hs] at hw
    have hp2 : pOf v 2 = 0 := by
      have : (sOf x 1 - sOf x 2) * pOf v 2 = 0 := by
        linear_combination sOf x 1 * hα / 2 + hw
      have hne : sOf x 1 - sOf x 2 ≠ 0 := by rw [← hs]; exact sub_ne_zero.2 hST
      exact (mul_eq_zero.1 this).resolve_left hne
    have hp1 : pOf v 1 = -pOf v 0 := by linarith
    rw [Submodule.mem_span_singleton]
    refine ⟨pOf v 0, ?_⟩
    have e1 : ∀ i, v (i, false) = pOf v i + qOf v i := by intro i; simp [pOf, qOf]; ring
    have e2 : ∀ i, v (i, true) = pOf v i - qOf v i := by intro i; simp [pOf, qOf]; ring
    funext u
    rcases u with ⟨i, b⟩
    fin_cases i <;> cases b <;> simp [tiedDiff, pairVector, e1, e2, hq, hp1, hp2]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact tiedDiff_mem_kerSpace x A h0 h1 hs

/-! ## Adjacent zeros `A_0 = A_1 = 0` on a two-tie: `finrank = 2 ↔` consistency -/

/-- The functional `v ↦ p_0(v) - p_1(v)` as a dot product. -/
def diffVec : OctVertex → ℝ := fun u => if u.1 = 0 then 1 / 2 else if u.1 = 1 then -1 / 2 else 0

theorem diffVec_dot (v : OctVertex → ℝ) : diffVec ⬝ᵥ v = pOf v 0 - pOf v 1 := by
  simp [diffVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, pOf]
  ring

/-- `v ↦ (β(v), p_0(v) - p_1(v))` as a linear map. -/
def bdMap (x : OctVertex → ℝ) : (OctVertex → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  Matrix.mulVecLin (Matrix.of ![x, diffVec])

theorem bdMap_apply_zero (x v : OctVertex → ℝ) : bdMap x v 0 = betaOf x v := by
  simp [bdMap, Matrix.mulVec, betaOf]

theorem bdMap_apply_one (x v : OctVertex → ℝ) : bdMap x v 1 = pOf v 0 - pOf v 1 := by
  rw [← diffVec_dot]; simp [bdMap, Matrix.mulVec]

/-- `A_0 = A_1 = 0`, `A_2 ≠ 0`, `s_0 = s_1`: `(β, p_0 - p_1)` is injective on the kernel. -/
theorem bdMap_injective_adjacent (x : OctVertex → ℝ) (A : OppositeParams)
    (h0 : A 0 = 0) (h2 : A 2 ≠ 0) (hB : ∀ i, 4 - A i ≠ 0) :
    Function.Injective ((bdMap x).comp (kerSpace x A).subtype) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨v, hv⟩ hz
  have hv' : normalizedGram x A *ᵥ v = 0 := (mem_kerSpace_iff x A v).1 hv
  have hz' : bdMap x v = 0 := by simpa using hz
  have hβ : betaOf x v = 0 := by rw [← bdMap_apply_zero, hz']; rfl
  have hd : pOf v 0 - pOf v 1 = 0 := by rw [← bdMap_apply_one, hz']; rfl
  rw [← pairVector_pOf_qOf v] at hv' hβ
  have hα : 2 * (pOf v 0 + pOf v 1 + pOf v 2) = 0 := by
    have := kernel_zero_row hv' 0 h0
    rw [hβ] at this; linarith
  have hq : ∀ i, qOf v i = 0 := by
    intro i; rw [kernel_q_eq hv' i (hB i), hβ]; ring
  have hp2 : pOf v 2 = 0 := by rw [kernel_p_eq hv' 2 h2, hα, hβ]; ring
  have hp0 : pOf v 0 = 0 := by linarith
  have hp1 : pOf v 1 = 0 := by linarith
  have hp : ∀ i, pOf v i = 0 := by
    intro i; fin_cases i
    · exact hp0
    · exact hp1
    · exact hp2
  exact Subtype.ext (eq_zero_of_pOf_qOf v hp hq)

theorem finrank_kerSpace_adjacent_le_two (x : OctVertex → ℝ) (A : OppositeParams)
    (h0 : A 0 = 0) (h2 : A 2 ≠ 0) (hB : ∀ i, 4 - A i ≠ 0) :
    Module.finrank ℝ (kerSpace x A) ≤ 2 := by
  have := LinearMap.finrank_le_finrank_of_injective (bdMap_injective_adjacent x A h0 h2 hB)
  simpa [Module.finrank_fin_fun] using this

/-- (⇒) A two-dimensional kernel with `A_0 = A_1 = 0`, `A_2 ≠ 0` on `(S, S, T)`
forces the consistency `A_2 (2w + S²) = 2 (S-T)²`. -/
theorem adjacent_consistency_of_finrank_two (x : OctVertex → ℝ) (A : OppositeParams)
    (h0 : A 0 = 0) (h2 : A 2 ≠ 0) (hB : ∀ i, 4 - A i ≠ 0) (S T : ℝ)
    (hs0 : sOf x 0 = S) (hs1 : sOf x 1 = S) (hs2 : sOf x 2 = T)
    (hdim : Module.finrank ℝ (kerSpace x A) = 2) :
    A 2 * (2 * wOf x A + S ^ 2) = 2 * (S - T) ^ 2 := by
  set f := (bdMap x).comp (kerSpace x A).subtype with hf
  have hinj : Function.Injective f := bdMap_injective_adjacent x A h0 h2 hB
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hdim, Module.finrank_fin_fun])).1 hinj
  obtain ⟨⟨z, hz⟩, hz2⟩ := hsurj ![2, 0]
  have hz' : normalizedGram x A *ᵥ z = 0 := (mem_kerSpace_iff x A z).1 hz
  have hβ : betaOf x z = 2 := by
    rw [← bdMap_apply_zero]; have := congrFun hz2 0; simpa [hf] using this
  rw [← pairVector_pOf_qOf z] at hz' hβ
  have r0 := kernel_zero_row hz' 0 h0
  have r2 := kernel_eq_A hz' 2
  have hw := kernel_beta_w hz' hB
  rw [hβ, hs0] at r0
  rw [hβ, hs2] at r2
  rw [hβ, hs0, hs1, hs2] at hw
  have hnf := twoZero_normal_form (pOf z 0) (pOf z 1) (pOf z 2) (A 2) S T (wOf x A)
    (by linarith) r2 (by linarith)
  exact twoZero_consistency (pOf z 2) (A 2) S T (wOf x A) hnf.1 hnf.2.2

/-- The second kernel vector of the adjacent pattern: `p = (-S/2 - (T-S)/A_2, 0, (T-S)/A_2)`,
`q_i = δ_i/B_i`. -/
def adjacentVec (x : OctVertex → ℝ) (A : OppositeParams) (S T : ℝ) : OctVertex → ℝ :=
  pairVector ![-S / 2 - (T - S) / A 2, 0, (T - S) / A 2] (fun i => dOf x i / (4 - A i))

theorem betaOf_adjacentVec (x : OctVertex → ℝ) (A : OppositeParams) (S T : ℝ)
    (h2 : A 2 ≠ 0) (hB : ∀ i, 4 - A i ≠ 0)
    (hs0 : sOf x 0 = S) (hs1 : sOf x 1 = S) (hs2 : sOf x 2 = T)
    (hcons : A 2 * (2 * wOf x A + S ^ 2) = 2 * (S - T) ^ 2) :
    betaOf x (adjacentVec x A S T) = 2 := by
  have hTS : (T - S) ^ 2 / A 2 = wOf x A + S ^ 2 / 2 := by
    field_simp
    linear_combination -hcons
  unfold adjacentVec
  rw [betaOf_pairVector]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  rw [hs0, hs1, hs2]
  have hB0 := hB 0; have hB1 := hB 1; have hB2 := hB 2
  unfold wOf at hTS
  field_simp at hTS ⊢
  linear_combination hTS

/-- `adjacentVec ∈ ker Ĝ` under the consistency. -/
theorem adjacentVec_mem_kerSpace (x : OctVertex → ℝ) (A : OppositeParams) (S T : ℝ)
    (h0 : A 0 = 0) (h1 : A 1 = 0) (h2 : A 2 ≠ 0) (hB : ∀ i, 4 - A i ≠ 0)
    (hs0 : sOf x 0 = S) (hs1 : sOf x 1 = S) (hs2 : sOf x 2 = T)
    (hcons : A 2 * (2 * wOf x A + S ^ 2) = 2 * (S - T) ^ 2) :
    adjacentVec x A S T ∈ kerSpace x A := by
  have hβ : x ⬝ᵥ adjacentVec x A S T = 2 :=
    betaOf_adjacentVec x A S T h2 hB hs0 hs1 hs2 hcons
  rw [mem_kerSpace_iff, adjacentVec, kernel_iff]
  rw [adjacentVec] at hβ
  intro i
  rw [hβ]
  have hB0 := hB 0; have hB1 := hB 1; have hB2 := hB 2
  have hs0' : x (0, false) + x (0, true) = S := hs0
  have hs1' : x (1, false) + x (1, true) = S := hs1
  have hs2' : x (2, false) + x (2, true) = T := hs2
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, dOf, h0, hs0']
    constructor
    · ring1
    · ring1
  · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, dOf, h1, hs1']
    constructor
    · ring1
    · ring1
  · have hl : A 2 * ((T - S) / A 2) =
        2 * (-S / 2 - (T - S) / A 2 + 0 + (T - S) / A 2) + 2 * (x (2, false) + x (2, true)) / 2 := by
      rw [hs2']; field_simp; ring
    have hr : (4 - A 2) * (dOf x 2 / (4 - A 2)) = 2 * (x (2, false) - x (2, true)) / 2 := by
      unfold dOf
      field_simp
    exact ⟨hl, hr⟩

theorem betaOf_smul_add (x u v : OctVertex → ℝ) (s t : ℝ) :
    betaOf x (s • u + t • v) = s * betaOf x u + t * betaOf x v := by
  simp [betaOf, dotProduct_add, dotProduct_smul]

/-- (⇐) The consistency gives `finrank = 2`. -/
theorem finrank_kerSpace_adjacent_of_consistency (x : OctVertex → ℝ) (A : OppositeParams)
    (h0 : A 0 = 0) (h1 : A 1 = 0) (h2 : A 2 ≠ 0) (hB : ∀ i, 4 - A i ≠ 0) (S T : ℝ)
    (hs0 : sOf x 0 = S) (hs1 : sOf x 1 = S) (hs2 : sOf x 2 = T)
    (hcons : A 2 * (2 * wOf x A + S ^ 2) = 2 * (S - T) ^ 2) :
    Module.finrank ℝ (kerSpace x A) = 2 := by
  apply le_antisymm (finrank_kerSpace_adjacent_le_two x A h0 h2 hB)
  have hu : tiedDiff ∈ kerSpace x A := tiedDiff_mem_kerSpace x A h0 h1 (hs0.trans hs1.symm)
  have hv : adjacentVec x A S T ∈ kerSpace x A :=
    adjacentVec_mem_kerSpace x A S T h0 h1 h2 hB hs0 hs1 hs2 hcons
  have hβu : betaOf x tiedDiff = 0 := betaOf_tiedDiff x (hs0.trans hs1.symm)
  have hβv : betaOf x (adjacentVec x A S T) = 2 := betaOf_adjacentVec x A S T h2 hB hs0 hs1 hs2 hcons
  have hli : LinearIndependent ℝ ![tiedDiff, adjacentVec x A S T] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hb := congrArg (betaOf x) hst
    rw [betaOf_smul_add, hβu, hβv] at hb
    simp only [betaOf, dotProduct_zero] at hb
    have ht : t = 0 := by linarith
    subst ht
    simp only [zero_smul, add_zero] at hst
    rcases smul_eq_zero.1 hst with hs | hu0
    · exact ⟨hs, rfl⟩
    · exact absurd hu0 tiedDiff_ne_zero
  have hli' : LinearIndependent ℝ (fun j : Fin 2 =>
      (![(⟨tiedDiff, hu⟩ : kerSpace x A), ⟨adjacentVec x A S T, hv⟩] j)) := by
    apply LinearIndependent.of_comp (kerSpace x A).subtype
    convert hli using 1
    funext j; fin_cases j <;> rfl
  have := hli'.fintype_card_le_finrank
  simpa using this

/-- Table row (8.6f), adjacent zeros: `finrank (ker Ĝ) = 2 ↔ A_2 (2w + S²) = 2 (S-T)²`. -/
theorem finrank_kerSpace_adjacent_iff (x : OctVertex → ℝ) (A : OppositeParams)
    (h0 : A 0 = 0) (h1 : A 1 = 0) (h2 : A 2 ≠ 0) (hB : ∀ i, 4 - A i ≠ 0) (S T : ℝ)
    (hs0 : sOf x 0 = S) (hs1 : sOf x 1 = S) (hs2 : sOf x 2 = T) :
    Module.finrank ℝ (kerSpace x A) = 2 ↔ A 2 * (2 * wOf x A + S ^ 2) = 2 * (S - T) ^ 2 :=
  ⟨adjacent_consistency_of_finrank_two x A h0 h2 hB S T hs0 hs1 hs2,
    finrank_kerSpace_adjacent_of_consistency x A h0 h1 h2 hB S T hs0 hs1 hs2⟩

end

end Packing.Octahedron
