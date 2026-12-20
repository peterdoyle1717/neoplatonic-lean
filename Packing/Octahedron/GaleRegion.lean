import Packing.Octahedron.GaleExist
import Packing.Octahedron.LorentzTriangle
import Packing.Octahedron.LorentzPersistence
import Mathlib

/-!
# C3a's inputs on the physical region

On the oriented region with noncoincident opposite pairs `physicalOpensD e`, restricted to the
all-nonzero stratum (`A_i ≠ 0`): the regular principal block makes the Lorentz factor surjective
(`LorentzGram.mulVec_surjective`), the locus gives a two-dimensional kernel
(`finrank_kerSpace_eq_two_of_schur`), `A_i < 4` (`A_lt_four_of_mem_physicalOpensD`) with the
inertia gives exactly one negative `y_i = 1/A_i` (`galeSigns_inv`), and the region's corner signs
give the common orientation of the Gale rows of the joint parameters; hence C3a's coordinate order
`gale_order_real` holds for `galeLam`.  The anchor has `A = 0`, so it lies outside the all-nonzero
stratum; the nonemptiness of that stratum within the region is not established here, and
`CommonCornerSign` remains stronger than the paper's link input.
-/

namespace Packing.Octahedron

open Matrix

noncomputable section

/-! ## C3a on the physical region -/

section region

variable (e : BlockSplit)

/-- The Lorentz factor of a Lorentz Gram is surjective when the principal block is regular. -/
theorem LorentzGram.mulVec_surjective {x : OctVertex → ℝ} {A : OppositeParams} (h : LorentzGram x A)
    (hP : (blockP e x A).det ≠ 0) : Function.Surjective h.Λ.mulVec := by
  have hPM : blockP e x A = congrJ (h.Λ.submatrix id (e ∘ Sum.inl)) := by
    rw [blockP, h.gram, congrJ, submatrix_congr]
  have hdet : (h.Λ.submatrix id (e ∘ Sum.inl)).det ≠ 0 := by
    intro hdet; apply hP; rw [hPM, det_congrJ, hdet]; ring
  intro w
  set M := h.Λ.submatrix id (e ∘ Sum.inl) with hM
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → ℝ, M *ᵥ u = w :=
    ⟨M⁻¹ *ᵥ w, by rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), one_mulVec]⟩
  refine ⟨Sum.elim u 0 ∘ e.symm, ?_⟩
  have h1 : h.Λ.submatrix id e = fromCols M (h.Λ.submatrix id (e ∘ Sum.inr)) := by
    ext i (j | j) <;> rfl
  have h2 : h.Λ *ᵥ (Sum.elim u 0 ∘ e.symm) = (h.Λ.submatrix id e) *ᵥ Sum.elim u 0 := by
    rw [Matrix.submatrix_mulVec_equiv]; rfl
  rw [h2, h1, fromCols_mulVec_sumElim, mulVec_zero, add_zero, hu]

/-- C3a's Gale-sign and orientation inputs on the oriented region with noncoincident pairs, on the
all-nonzero stratum: `y = 1/A` has exactly one negative pair and the Gale rows have a common
orientation. -/
theorem galeSigns_and_orientation_of_mem_physicalOpensD {q : schurZeroLocus e}
    (hq : q ∈ physicalOpensD e) (hA : ∀ i, q.1.2 i ≠ 0) :
    (∃! neg, GaleSigns neg (galeY q.1.2)) ∧
      ∃ c : ℝ, c ≠ 0 ∧ CommonOrientation (-c) (galeY q.1.2) (galeLam q.1.1 q.1.2) := by
  have h4 : ∀ i, q.1.2 i < 4 := A_lt_four_of_mem_physicalOpensD e hq
  obtain ⟨hO, hd⟩ := hq
  obtain ⟨⟨hP, hM⟩, hVGP, hfaces, h, hx, hs, hcorner⟩ := hO
  refine ⟨galeSigns_inv h hA h4, ?_⟩
  set R := Realization.ofLorentzGram h hx with hR
  have hr : ∀ v, 0 < radiusOfX (q.1.1 v) := fun v => radiusOfX_pos (hx v)
  have hsurj0 : Function.Surjective h.Λ.mulVec := h.mulVec_surjective e hP
  have hlam : (R.lorentzGram hr).Λ = h.Λ := by
    show R.lam = h.Λ
    rw [hR, Realization.lam_ofLorentzGram]
  have hsurj : Function.Surjective (R.lorentzGram hr).Λ.mulVec := by rw [hlam]; exact hsurj0
  have hS : schurMap e q.1.1 q.1.2 = 0 := schurMap_eq_zero_of_schurVec e q.1.1 q.1.2 q.2
  have hdim : Module.finrank ℝ (kerSpace (xOfRadius fun v => radiusOfX (q.1.1 v)) q.1.2) = 2 := by
    have hx' : xOfRadius (fun v => radiusOfX (q.1.1 v)) = q.1.1 :=
      funext fun v => xOfRadius_radiusOfX q.1.1 hx v
    rw [hx']
    exact finrank_kerSpace_eq_two_of_schur e q.1.1 q.1.2 hP hS
  have hB : ∀ i, 4 - q.1.2 i ≠ 0 := fun i => by have := h4 i; linarith
  have hx' : xOfRadius (fun v => radiusOfX (q.1.1 v)) = q.1.1 :=
    funext fun v => xOfRadius_radiusOfX q.1.1 hx v
  obtain ⟨c, hc, hor⟩ := commonOrientation_of_commonCornerSign_params R hr hsurj hA hB hdim
    (commonCornerSign_of_positive hcorner)
  refine ⟨c, hc, ?_⟩
  rw [hx'] at hor
  exact hor

/-- C3a on the region: the Gale rows of the joint parameters carry the cell's coordinate order of
`gale_order_real`. -/
theorem realDir_of_mem_physicalOpensD {q : schurZeroLocus e} (hq : q ∈ physicalOpensD e)
    (hA : ∀ i, q.1.2 i ≠ 0) :
    ∃ neg : Fin 3, GaleSigns neg (galeY q.1.2) ∧
      let d := cellDir neg (commonSign (rankOf (galeLam q.1.1 q.1.2)) neg)
      RealDir (galeLam q.1.1 q.1.2) d.1 d.2.1 d.2.2 := by
  obtain ⟨⟨neg, hneg, _⟩, c, hc, hor⟩ := galeSigns_and_orientation_of_mem_physicalOpensD e hq hA
  exact ⟨neg, hneg, gale_order_real (galeLam q.1.1 q.1.2) (-c) (galeY q.1.2) (neg_ne_zero.mpr hc) hneg hor⟩

end region

end

end Packing.Octahedron
