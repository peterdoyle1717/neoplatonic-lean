import Packing.Octahedron.CornerLinks
import Packing.Octahedron.AnchorCorners
import Mathlib

/-!
# `n₂ ≠ 0` from corner signs

`LinkBridge.n2_ne_zero` excludes `n₂ = 0` through the projected-turn proxy `PositiveLinkTurns`,
which fails at the anchor.  Here the same rank bound is turned into the vanishing of every corner
determinant at the vertex whose Gale row vanishes: the corner rows `X (opposite v₀), d_j, d_{j+1},
d_{j+2}` all lie in the column space of the five columns other than `v₀`, which has dimension at
most three, so the `4 × 4` determinant is zero.  Hence a single nonzero corner determinant at each
vertex `v₀` with `v₀.1 = 2` (the untied pair; in particular `PositiveCorners`,
`ConsistentCornerSigns`, or `CommonCornerSign`) gives `n₂ ≠ 0`, with no strict-VGP hypothesis.

Scope: these are alternative `n₂ ≠ 0` lemmas under the explicit replacement hypothesis on the
corner determinants, not a derivation from the paper's simple-link, fold-free and
supplied-orientation hypotheses (that implication remains untyped), and they do not by themselves
give `det M ≠ 0` (the `L_h ≠ 0` factor and the kernel-basis normalization are outside).
-/

namespace Packing.Octahedron

open Matrix

noncomputable section

section bridge

variable {r : OctVertex → ℝ} {A : OppositeParams}

theorem linkDirRaw_eq_linkDir (R : Realization r A) (v₀ : OctVertex) (j : Fin 4) :
    linkDirRaw R.X r v₀ j = linkDir R v₀ j := rfl

/-- The corner rows lie in the column space of the five columns other than `v₀`. -/
theorem cornerRows_mem_colSpan (R : Realization r A) (hr : ∀ v, 0 < r v) (v₀ : OctVertex)
    (j : Fin 4) (k : Fin 4) :
    (Matrix.of ![R.X (OctVertex.opposite v₀), linkDirRaw R.X r v₀ j,
      linkDirRaw R.X r v₀ (j + 1), linkDirRaw R.X r v₀ (j + 2)]) k ∈ colSpan R v₀ := by
  fin_cases k
  · exact X_mem_colSpan R hr v₀ (opposite_ne v₀)
  · exact linkDir_mem_colSpan R hr v₀ j
  · exact linkDir_mem_colSpan R hr v₀ (j + 1)
  · exact linkDir_mem_colSpan R hr v₀ (j + 2)

/-- A square matrix whose rows lie in a submodule of dimension `< card` is singular. -/
theorem det_eq_zero_of_rows_mem {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (W : Submodule ℝ (Fin n → ℝ))
    (hrows : ∀ k, M k ∈ W) (hW : Module.finrank ℝ W < n) : M.det = 0 := by
  by_contra hdet
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hdet)
  have hrank : M.rank = n := by rw [Matrix.rank_of_isUnit M hunit, Fintype.card_fin]
  have hspan : Submodule.span ℝ (Set.range M) ≤ W := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hrows k
  have h1 : M.rank ≤ Module.finrank ℝ W := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
    have hcol : Set.range Mᵀ.col = Set.range M := by
      ext y; constructor
      · rintro ⟨j, rfl⟩; exact ⟨j, by funext i; simp [Matrix.col, Matrix.transpose_apply]⟩
      · rintro ⟨j, rfl⟩; exact ⟨j, by funext i; simp [Matrix.col, Matrix.transpose_apply]⟩
    rw [hcol]
    exact Submodule.finrank_mono hspan
  omega

/-- With the five columns other than `v₀` of rank at most three, every corner determinant at `v₀`
vanishes. -/
theorem cornerDet_eq_zero_of_rank_le_three (R : Realization r A) (hr : ∀ v, 0 < r v)
    (v₀ : OctVertex) (hrank : (restrictColumns R.lam v₀).rank ≤ 3) (j : Fin 4) :
    cornerDet R v₀ j = 0 := by
  unfold cornerDet cornerDetRaw
  apply det_eq_zero_of_rows_mem _ (colSpan R v₀) (cornerRows_mem_colSpan R hr v₀ j)
  have := finrank_colSpan_le R v₀ hrank
  omega

/-- `n₂ ≠ 0` from one nonzero corner determinant at each vertex of the untied pair (pair `2` in
this normal form).  This is an alternative to `LinkBridge.n2_ne_zero` under the replacement
hypothesis `hcorner`; the implication from the paper's simple-link, fold-free and
supplied-orientation hypotheses to `hcorner` is not typed. -/
theorem n2_ne_zero_of_corner (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsurj : Function.Surjective (R.lorentzGram hr).Λ.mulVec) (p q : Fin 3 → ℝ)
    (hspan : kerSpace (xOfRadius r) A = Submodule.span ℝ (Set.range ![tiedDiff, pairVector p q]))
    (hfin : Module.finrank ℝ (kerSpace (xOfRadius r) A) = 2)
    (hcorner : ∀ v₀ : OctVertex, v₀.1 = 2 → ∃ j, cornerDet R v₀ j ≠ 0) :
    (p 2 + q 2) * (p 2 - q 2) ≠ 0 := by
  intro hn2
  obtain ⟨v₀, hv2, hvan⟩ := kernel_vanishes_of_n2_zero (xOfRadius r) A p q hspan hn2
  have hrank : (restrictColumns R.lam v₀).rank ≤ 3 :=
    five_columns_rank_le_three (R.lorentzGram hr) hsurj hfin v₀ hvan
  obtain ⟨j, hj⟩ := hcorner v₀ hv2
  exact hj (cornerDet_eq_zero_of_rank_le_three R hr v₀ hrank j)

theorem n2_ne_zero_of_positiveCorners (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsurj : Function.Surjective (R.lorentzGram hr).Λ.mulVec) (p q : Fin 3 → ℝ)
    (hspan : kerSpace (xOfRadius r) A = Submodule.span ℝ (Set.range ![tiedDiff, pairVector p q]))
    (hfin : Module.finrank ℝ (kerSpace (xOfRadius r) A) = 2)
    (hcorner : ∀ v₀ : OctVertex, v₀.1 = 2 → PositiveCorners R v₀) :
    (p 2 + q 2) * (p 2 - q 2) ≠ 0 :=
  n2_ne_zero_of_corner R hr hsurj p q hspan hfin fun v₀ h2 => ⟨0, (hcorner v₀ h2 0).ne'⟩

theorem n2_ne_zero_of_consistentCornerSigns (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsurj : Function.Surjective (R.lorentzGram hr).Λ.mulVec) (p q : Fin 3 → ℝ)
    (hspan : kerSpace (xOfRadius r) A = Submodule.span ℝ (Set.range ![tiedDiff, pairVector p q]))
    (hfin : Module.finrank ℝ (kerSpace (xOfRadius r) A) = 2)
    (hcorner : ∀ v₀ : OctVertex, v₀.1 = 2 → ConsistentCornerSigns R v₀) :
    (p 2 + q 2) * (p 2 - q 2) ≠ 0 :=
  n2_ne_zero_of_corner R hr hsurj p q hspan hfin fun v₀ h2 =>
    ⟨0, fun h0 => by have := hcorner v₀ h2 0 0; rw [h0, mul_zero] at this; exact lt_irrefl _ this⟩

theorem n2_ne_zero_of_commonCornerSign (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsurj : Function.Surjective (R.lorentzGram hr).Λ.mulVec) (p q : Fin 3 → ℝ)
    (hspan : kerSpace (xOfRadius r) A = Submodule.span ℝ (Set.range ![tiedDiff, pairVector p q]))
    (hfin : Module.finrank ℝ (kerSpace (xOfRadius r) A) = 2)
    (hcorner : CommonCornerSign R) :
    (p 2 + q 2) * (p 2 - q 2) ≠ 0 :=
  n2_ne_zero_of_consistentCornerSigns R hr hsurj p q hspan hfin fun v₀ _ =>
    consistentCornerSigns_of_common hcorner v₀

end bridge

end

end Packing.Octahedron
