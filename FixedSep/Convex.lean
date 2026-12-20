import FixedSep.Statement

/-!
# Strict convexity, convexity, and Lorentz invariance

First proof-layer packet of the fixed-separation theorem (G1 spec
`notes/g1-specs/2026-10-17-fixedsep-convex.md`).

* `convexRealization_of_strictlyConvex`: on a closed oriented net a strictly convex realization is
  a convex one. So the witness of `IdealExistence` is itself among the convex realizations it is
  unique among (`exists_convex_of_idealExistence`). Only `ClosedOriented` is used: at least four
  vertices, and every vertex on a face.
* `faceDet_eq_of_lorentzEquiv`: a proper Lorentz map preserves every face determinant, so
  `StrictlyConvex` and `ConvexRealization` are invariant under `LorentzEquiv`.
* `conjecture_weakToStrict` (target): for prime 6-nets every convex realization is strictly convex.
  `conjecture_allPrimeSixNets` implies it (`weakToStrict_of_all`), a consistency check only.
-/

namespace FixedSep

open Matrix

variable {N : Net}

/-! ## Nets -/

theorem four_le_of_closedOriented (hN : N.ClosedOriented) : 4 ≤ N.V := by
  unfold Net.ClosedOriented Net.closedOrientedB at hN
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hN
  exact hN.1.1.1

/-- Every vertex of a closed oriented net lies on a face. -/
theorem exists_face_of_closedOriented (hN : N.ClosedOriented) (v : Fin N.V) :
    ∃ f ∈ N.faces, v = f.1 ∨ v = f.2.1 ∨ v = f.2.2 := by
  unfold Net.ClosedOriented Net.closedOrientedB at hN
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hN
  obtain ⟨e, he, rfl⟩ := hN.2 v (List.mem_finRange v)
  simp only [Net.dedges, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at he
  obtain ⟨f, hf, he⟩ := he
  exact ⟨f, hf, by rcases he with rfl | rfl | rfl <;> simp⟩

/-- Every face of a closed oriented net misses some vertex (there are at least four). -/
theorem exists_offFace_of_closedOriented (hN : N.ClosedOriented)
    (f : Fin N.V × Fin N.V × Fin N.V) : ∃ x, OffFace f x := by
  have hV := four_le_of_closedOriented hN
  have hcard : ({f.1, f.2.1, f.2.2} : Finset (Fin N.V)).card < (Finset.univ : Finset (Fin N.V)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_le_three (by omega)
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨x, by simpa [OffFace, not_or] using hx⟩

/-! ## Null vectors and determinants -/

/-- Future null vectors with Minkowski product zero are proportional:
`Σᵢ (x₃ yᵢ − y₃ xᵢ)² = x₃² ⟨y,y⟩ + y₃² ⟨x,x⟩ − 2 x₃ y₃ ⟨x,y⟩` over the space indices `i < 3`. -/
theorem eq_smul_of_mink_eq_zero {x y : Fin 4 → ℝ} (hx : mink x x = 0) (hy : mink y y = 0)
    (hx3 : 0 < x 3) (hy3 : 0 < y 3) (h : mink x y = 0) : y = (y 3 / x 3) • x := by
  have key : (x 3 * y 0 - y 3 * x 0) ^ 2 + (x 3 * y 1 - y 3 * x 1) ^ 2
      + (x 3 * y 2 - y 3 * x 2) ^ 2 = 0 := by
    simp only [mink] at hx hy h
    linear_combination (x 3) ^ 2 * hy + (y 3) ^ 2 * hx - 2 * x 3 * y 3 * h
  have e0 : x 3 * y 0 - y 3 * x 0 = 0 := by
    nlinarith [sq_nonneg (x 3 * y 0 - y 3 * x 0), sq_nonneg (x 3 * y 1 - y 3 * x 1),
      sq_nonneg (x 3 * y 2 - y 3 * x 2)]
  have e1 : x 3 * y 1 - y 3 * x 1 = 0 := by
    nlinarith [sq_nonneg (x 3 * y 0 - y 3 * x 0), sq_nonneg (x 3 * y 1 - y 3 * x 1),
      sq_nonneg (x 3 * y 2 - y 3 * x 2)]
  have e2 : x 3 * y 2 - y 3 * x 2 = 0 := by
    nlinarith [sq_nonneg (x 3 * y 0 - y 3 * x 0), sq_nonneg (x 3 * y 1 - y 3 * x 1),
      sq_nonneg (x 3 * y 2 - y 3 * x 2)]
  have hx3' : x 3 ≠ 0 := hx3.ne'
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · show y 0 = y 3 / x 3 * x 0
    field_simp
    linarith
  · show y 1 = y 3 / x 3 * x 1
    field_simp
    linarith
  · show y 2 = y 3 / x 3 * x 2
    field_simp
    linarith
  · show y 3 = y 3 / x 3 * x 3
    field_simp

/-- A `4 × 4` determinant with one row a multiple of another vanishes. -/
theorem det_eq_zero_of_row_eq_smul {M : Matrix (Fin 4) (Fin 4) ℝ} {i j : Fin 4} (hij : i ≠ j)
    (c : ℝ) (h : M j = c • M i) : M.det = 0 := by
  have hM : M = M.updateRow j (c • M i) := by
    rw [← h, Matrix.updateRow_eq_self]
  rw [hM, Matrix.det_updateRow_smul,
    Matrix.det_zero_of_row_eq hij (by simp [Matrix.updateRow_ne hij]), mul_zero]

/-- A face determinant vanishes when two of its four vertices carry proportional vectors. -/
theorem faceDet_eq_zero_of_smul {R : IdealRealization N} {f : Fin N.V × Fin N.V × Fin N.V}
    {x a b : Fin N.V} (ha : a = f.1 ∨ a = f.2.1 ∨ a = f.2.2 ∨ a = x)
    (hb : b = f.1 ∨ b = f.2.1 ∨ b = f.2.2 ∨ b = x) (hab : a ≠ b) {c : ℝ}
    (h : R.vec b = c • R.vec a) : faceDet R f x = 0 := by
  have key : ∀ i j : Fin 4, i ≠ j →
      ![R.vec f.1, R.vec f.2.1, R.vec f.2.2, R.vec x] j
        = c • ![R.vec f.1, R.vec f.2.1, R.vec f.2.2, R.vec x] i → faceDet R f x = 0 :=
    fun i j hij hrc => det_eq_zero_of_row_eq_smul (M := Matrix.of ![R.vec f.1, R.vec f.2.1,
      R.vec f.2.2, R.vec x]) hij c hrc
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact key 0 1 (by decide) h
    | exact key 0 2 (by decide) h
    | exact key 0 3 (by decide) h
    | exact key 1 0 (by decide) h
    | exact key 1 2 (by decide) h
    | exact key 1 3 (by decide) h
    | exact key 2 0 (by decide) h
    | exact key 2 1 (by decide) h
    | exact key 2 3 (by decide) h
    | exact key 3 0 (by decide) h
    | exact key 3 1 (by decide) h
    | exact key 3 2 (by decide) h

/-! ## Strictly convex implies convex -/

/-- On a closed oriented net, a strictly convex realization is a convex realization. Distinct
ideal points: if `V_b ∝ V_a`, take a face through `a`; if it misses `b`, its determinant with `b`
vanishes, and otherwise its determinant with any vertex off it does. -/
theorem convexRealization_of_strictlyConvex (hN : N.ClosedOriented) {R : IdealRealization N}
    (h : StrictlyConvex R) : ConvexRealization R := by
  have hV := four_le_of_closedOriented hN
  obtain ⟨f0, hf0, -⟩ := exists_face_of_closedOriented hN ⟨0, by omega⟩
  obtain ⟨x0, hx0⟩ := exists_offFace_of_closedOriented hN f0
  refine ⟨fun a b hab hab0 => ?_, fun f hf x hx => (h f hf x hx).le,
    f0, hf0, x0, hx0, h f0 hf0 x0 hx0⟩
  have hc := eq_smul_of_mink_eq_zero (R.null a) (R.null b) (R.future a) (R.future b) hab0
  obtain ⟨f, hf, ha⟩ := exists_face_of_closedOriented hN a
  by_cases hb : OffFace f b
  · have hpos := h f hf b hb
    rw [faceDet_eq_zero_of_smul (by tauto) (Or.inr (Or.inr (Or.inr rfl))) hab hc] at hpos
    exact lt_irrefl _ hpos
  · obtain ⟨x, hx⟩ := exists_offFace_of_closedOriented hN f
    have hpos := h f hf x hx
    have hb' : b = f.1 ∨ b = f.2.1 ∨ b = f.2.2 := by
      unfold OffFace at hb
      tauto
    rw [faceDet_eq_zero_of_smul (by tauto) (by tauto) hab hc] at hpos
    exact lt_irrefl _ hpos

/-- The witness of `IdealExistence` is itself a convex realization, so the uniqueness clause is
not vacuous. -/
theorem exists_convex_of_idealExistence (hN : N.ClosedOriented) (h : IdealExistence N) :
    ∃ R : IdealRealization N, StrictlyConvex R ∧ ConvexRealization R ∧
      ∀ R' : IdealRealization N, ConvexRealization R' → LorentzEquiv R R' := by
  obtain ⟨R, hs, hu⟩ := h
  exact ⟨R, hs, convexRealization_of_strictlyConvex hN hs, hu⟩

/-! ## Lorentz invariance -/

/-- `det [A a; A b; A c; A d] = det A · det [a; b; c; d]`: the rows matrix is multiplied by
`Aᵀ` on the right. -/
theorem det4_mulVec (A : Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Fin 4 → ℝ) :
    det4 (A *ᵥ a) (A *ᵥ b) (A *ᵥ c) (A *ᵥ d) = A.det * det4 a b c d := by
  have hM : Matrix.of ![A *ᵥ a, A *ᵥ b, A *ᵥ c, A *ᵥ d] = Matrix.of ![a, b, c, d] * Aᵀ := by
    ext i k
    fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [det4, det4, hM, Matrix.det_mul, Matrix.det_transpose, mul_comm]

/-- Proper Lorentz equivalence preserves every face determinant. -/
theorem faceDet_eq_of_lorentzEquiv {R R' : IdealRealization N} (h : LorentzEquiv R R')
    (f : Fin N.V × Fin N.V × Fin N.V) (x : Fin N.V) : faceDet R' f x = faceDet R f x := by
  obtain ⟨A, hA, hv⟩ := h
  simp only [faceDet, hv, det4_mulVec, hA.2.1, one_mul]

theorem strictlyConvex_of_lorentzEquiv {R R' : IdealRealization N} (h : LorentzEquiv R R')
    (hR : StrictlyConvex R) : StrictlyConvex R' := fun f hf x hx => by
  rw [faceDet_eq_of_lorentzEquiv h]
  exact hR f hf x hx

theorem convexRealization_of_lorentzEquiv {R R' : IdealRealization N} (h : LorentzEquiv R R')
    (hR : ConvexRealization R) : ConvexRealization R' := by
  obtain ⟨hd, hw, f, hf, x, hx, hpos⟩ := hR
  refine ⟨fun a b hab => ?_, fun f hf x hx => ?_, f, hf, x, hx, ?_⟩
  · obtain ⟨A, hA, hv⟩ := h
    rw [hv a, hv b, hA.1]
    exact hd a b hab
  · rw [faceDet_eq_of_lorentzEquiv h]
    exact hw f hf x hx
  · rw [faceDet_eq_of_lorentzEquiv h]
    exact hpos

/-- Under `IdealExistence`, every convex realization is strictly convex: it is Lorentz-equivalent
to the strictly convex witness. -/
theorem strictlyConvex_of_idealExistence (h : IdealExistence N) {R' : IdealRealization N}
    (hR' : ConvexRealization R') : StrictlyConvex R' := by
  obtain ⟨R, hs, hu⟩ := h
  exact strictlyConvex_of_lorentzEquiv (hu R' hR') hs

/-! ## Weak to strict convexity -/

/-- **Weak to strict convexity** (target): for prime 6-nets every convex realization is strictly
convex. For `V ≥ 6`, nw95 (`neoconvex/chatgpt-group/nw95-zero-final/RESULT-2026-10-12.md`)
supplies the no-flat-edge conclusion only after proving that `ConvexRealization R` projectivizes
to an actual three-dimensional convex ideal polyhedron with distinct labeled vertices and that
the induced simplicial map from `N` to its hull boundary has degree one, hence subdivides its
polygonal faces by `N`. This geometric bridge is a separate proof obligation and is not
formalized here. After the common rescaling to nw95's lambda-one normalization, nw95 gives
`StrictlyConvex R`. For `V = 4`, use the consistently oriented tetrahedral determinant argument;
`V = 5` has no prime net. Used before convex uniqueness, to reduce it to strictly convex
competitors. -/
def conjecture_weakToStrict : Prop :=
  ∀ N : Net, N.IsPrimeSixNet → ∀ R : IdealRealization N, ConvexRealization R → StrictlyConvex R

/-- Sanity consequence, not a proof route: the full all-prime existence-and-uniqueness target
implies weak-to-strict convexity. -/
theorem weakToStrict_of_all (h : conjecture_allPrimeSixNets) : conjecture_weakToStrict :=
  fun N hN _ hR => strictlyConvex_of_idealExistence (h N hN) hR

end FixedSep
