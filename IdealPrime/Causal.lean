import IdealPrime.NoDouble

/-!
# Causal decrease along a row of heads

Second proof, package S, nw2920 §3. A *head* `u` is a vertex with a length-three unit sector whose first side is long
(`≥ 5/2`): in the fan at `u`, unit corners `a < b` with `b ≥ a + 2`, `p_b − p_a = 3`, `p_(a+1) − p_a ≥ 5/2`. Its state
is `z(u, v) = ℓ_u − ℓ_v / λ(u, v)²`, `v` the first nonunit neighbour, and the successor state is `z(u', v')`, `u'` the
far unit end and `v'` the last nonunit neighbour. The increment `Δ` is timelike and pairs positively with the future
null `ℓ_u`, so its time component is negative (`causal_step`): the time component of the state strictly decreases.

Repair of the hand proof: the bound on `D = L(v, v')` uses only the polygon side lengths, `D ≤ B K (p_(b−1) − p_(a+1))`
with `p_(b−1) − p_(a+1) < 1/2` from the long first side, in place of the ladder estimate `D < K/B` (which needs the
labels to climb); and `K ≥ 2 A'` from the last side `≤ 1/2` replaces `K/A' ≥ 5/2`. Then
`⟨Δ, Δ⟩ ≤ 6 − 2 (K/A')² (1 − (p_(b−1) − p_(a+1))²) < 0`, both with and without a climb.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset

noncomputable section

/-! ## Lorentz algebra -/

/-- Two future null vectors pair nonpositively. -/
theorem mink_null_nonpos {x y : Fin 4 → ℝ} (hx : mink x x = 0) (hy : mink y y = 0) (hx3 : 0 < x 3) (hy3 : 0 < y 3) :
    mink x y ≤ 0 := by
  simp only [mink] at hx hy ⊢
  have cs : (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2 ≤ (x 3 * y 3) ^ 2 := by
    have e : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2 =
        (x 0 * y 1 - x 1 * y 0) ^ 2 + (x 0 * y 2 - x 2 * y 0) ^ 2 + (x 1 * y 2 - x 2 * y 1) ^ 2 := by ring
    have e2 : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) = (x 3 * y 3) ^ 2 := by
      rw [mul_pow]; congr 1 <;> linarith
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0), sq_nonneg (x 1 * y 2 - x 2 * y 1)]
  have hp : 0 < x 3 * y 3 := mul_pos hx3 hy3
  linarith [(abs_le_of_sq_le_sq' cs hp.le).2]

/-- A timelike vector pairing positively with a future null vector is past directed. -/
theorem time_neg {Z U : Fin 4 → ℝ} (hU : mink U U = 0) (hU3 : 0 < U 3) (hZZ : mink Z Z < 0) (hZU : 0 < mink Z U) :
    Z 3 < 0 := by
  by_contra hc
  push Not at hc
  simp only [mink] at hU hZZ hZU
  have e : (Z 0 ^ 2 + Z 1 ^ 2 + Z 2 ^ 2) * (U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2) - (Z 0 * U 0 + Z 1 * U 1 + Z 2 * U 2) ^ 2 =
      (Z 0 * U 1 - Z 1 * U 0) ^ 2 + (Z 0 * U 2 - Z 2 * U 0) ^ 2 + (Z 1 * U 2 - Z 2 * U 1) ^ 2 := by ring
  have hU' : U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2 = U 3 ^ 2 := by linarith
  have hZ' : Z 0 ^ 2 + Z 1 ^ 2 + Z 2 ^ 2 < Z 3 ^ 2 := by linarith
  have h1 : Z 3 * U 3 < Z 0 * U 0 + Z 1 * U 1 + Z 2 * U 2 := by linarith
  have h0 : 0 ≤ Z 3 * U 3 := mul_nonneg hc hU3.le
  have h2 : (Z 3 * U 3) ^ 2 < (Z 0 * U 0 + Z 1 * U 1 + Z 2 * U 2) ^ 2 := by nlinarith
  have h3 : (Z 0 ^ 2 + Z 1 ^ 2 + Z 2 ^ 2) * U 3 ^ 2 ≤ Z 3 ^ 2 * U 3 ^ 2 :=
    mul_le_mul_of_nonneg_right hZ'.le (sq_nonneg _)
  nlinarith [sq_nonneg (Z 0 * U 1 - Z 1 * U 0), sq_nonneg (Z 0 * U 2 - Z 2 * U 0), sq_nonneg (Z 1 * U 2 - Z 2 * U 1)]

/-- **The causal step** (nw2920 §3): with `⟨U,U'⟩ = −1`, `⟨U,V⟩ = −B²`, `⟨U,V'⟩ = −K²`, `⟨U',V'⟩ = −A²`,
`⟨V,V'⟩ = −D²`, `⟨U',V⟩ ≤ 0`, all four null and `U` future, `K ≥ 2A`, `D ≤ B K δ`, `0 ≤ δ < 1/2`, the increment
`(U' − V'/A²) − (U − V/B²)` has negative time component. -/
theorem causal_lorentz {U U' V V' : Fin 4 → ℝ} (hU : mink U U = 0) (hU' : mink U' U' = 0) (hV : mink V V = 0)
    (hV' : mink V' V' = 0) (hU3 : 0 < U 3) {A B K D2 δ : ℝ} (hA : 0 < A) (hB : 0 < B) (hKA : 2 * A ≤ K)
    (h1 : mink U U' = -1) (h2 : mink U V = -B ^ 2) (h3 : mink U V' = -K ^ 2) (h4 : mink U' V' = -A ^ 2)
    (h5 : mink V V' = -D2) (h6 : mink U' V ≤ 0) (hD : D2 ≤ B ^ 2 * K ^ 2 * δ ^ 2) (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) :
    U' 3 - V' 3 / A ^ 2 < U 3 - V 3 / B ^ 2 := by
  -- the increment scaled by `A² B²`
  set Z : Fin 4 → ℝ := fun i => A ^ 2 * B ^ 2 * U' i - B ^ 2 * V' i - A ^ 2 * B ^ 2 * U i + A ^ 2 * V i with hZ
  have hA2 : 0 < A ^ 2 := by positivity
  have hB2 : 0 < B ^ 2 := by positivity
  obtain ⟨E, hE⟩ : ∃ E, E = mink U' V := ⟨_, rfl⟩
  rw [← hE] at h6
  have eZZ : mink Z Z = A ^ 2 * B ^ 2 * (6 * A ^ 2 * B ^ 2 + 2 * A ^ 2 * E - 2 * K ^ 2 * B ^ 2 + 2 * D2) := by
    simp only [mink, hZ] at hU hU' hV hV' h1 h2 h3 h4 h5 hE ⊢
    linear_combination (A ^ 4 * B ^ 4) * hU' + B ^ 4 * hV' + (A ^ 4 * B ^ 4) * hU + A ^ 4 * hV
      - (2 * A ^ 2 * B ^ 4) * h4 - (2 * A ^ 4 * B ^ 4) * h1 + (2 * A ^ 4 * B ^ 2) * hE.symm
      + (2 * A ^ 2 * B ^ 4) * h3 - (2 * A ^ 2 * B ^ 2) * h5 - (2 * A ^ 4 * B ^ 2) * h2
  have eZU : mink Z U = B ^ 2 * (K ^ 2 - 2 * A ^ 2) := by
    simp only [mink, hZ] at hU h1 h2 h3 ⊢
    linear_combination (A ^ 2 * B ^ 2) * h1 - B ^ 2 * h3 - (A ^ 2 * B ^ 2) * hU + A ^ 2 * h2
  have hK2 : 4 * A ^ 2 ≤ K ^ 2 := by nlinarith
  have hZZ : mink Z Z < 0 := by
    rw [eZZ]
    apply mul_neg_of_pos_of_neg (by positivity)
    have : 2 * D2 ≤ 2 * (B ^ 2 * K ^ 2 * δ ^ 2) := by linarith
    have hδ2 : δ ^ 2 < 1 / 4 := by nlinarith
    have : B ^ 2 * K ^ 2 * δ ^ 2 ≤ B ^ 2 * K ^ 2 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hδ2.le (by positivity)
    have : 0 ≤ A ^ 2 * (-E) := mul_nonneg hA2.le (by linarith)
    have : B ^ 2 * (4 * A ^ 2) ≤ B ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left hK2 hB2.le
    have : 0 < A ^ 2 * B ^ 2 := by positivity
    nlinarith
  have hZU : 0 < mink Z U := by
    rw [eZU]; apply mul_pos (by positivity); nlinarith
  have hZ3 := time_neg hU hU3 hZZ hZU
  simp only [hZ] at hZ3
  rw [← sub_neg]
  have e : U' 3 - V' 3 / A ^ 2 - (U 3 - V 3 / B ^ 2) =
      (A ^ 2 * B ^ 2 * U' 3 - B ^ 2 * V' 3 - A ^ 2 * B ^ 2 * U 3 + A ^ 2 * V 3) / (A ^ 2 * B ^ 2) := by
    field_simp; ring
  rw [e]
  exact div_neg_of_neg_of_pos hZ3 (by positivity)

/-! ## At a head -/

section Net

variable {N : Net} {R : RivinWitness N}

/-- The radial lambda length in the fan: `−⟨x, n_j⟩ = k_j²`. -/
theorem neg_mink_rad (F₀ : TFace R) (j : ℕ) :
    -mink (R.vec F₀.labs.1) (R.vec (ell F₀ j)) = ((tlam R (fseq F₀ j).t (fseq F₀ j).i : ℤ) : ℝ) ^ 2 := by
  have h := neg_mink_tlam R (fseq F₀ j).mem (fseq F₀ j).i
  have l := fseq_labs F₀ j
  simp only [TFace.labs] at l
  rw [l] at h
  exact h

/-- The far lambda length in the fan: `−⟨n_j, n_(j+1)⟩ = c_j²`. -/
theorem neg_mink_far (F₀ : TFace R) (j : ℕ) :
    -mink (R.vec (ell F₀ j)) (R.vec (ell F₀ (j + 1))) =
      ((tlam R (fseq F₀ j).t ((fseq F₀ j).i + 1) : ℤ) : ℝ) ^ 2 := by
  have h := neg_mink_tlam R (fseq F₀ j).mem ((fseq F₀ j).i + 1)
  have l := fseq_labs F₀ j
  simp only [TFace.labs] at l
  rw [rot3_iter_succ, l] at h
  simp only [rot3] at h
  exact h

/-- **Causal decrease at a head** (nw2920 §3): at `x` with unit fan corners `a` and `c + 1`, `a < c`, a sector of
length three whose first side is long, the time component of the state `ℓ_u − ℓ_v / λ(u,v)²` strictly decreases
from `(x, n_(a+1))` to `(n_(c+1), n_c)`. -/
theorem causal_step (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (F₀ : TFace R) {Y₀ : Z2}
    (hXY : det2 F₀.pts.1 Y₀ = 1) (hb0 : 0 ≤ fanB F₀ Y₀ 0) {a c : ℕ} (hac : a < c)
    (hk : tlam R (fseq F₀ (c + 1)).t (fseq F₀ (c + 1)).i = 1)
    (hlong : 5 / 2 ≤ fanB F₀ Y₀ a - fanB F₀ Y₀ (a + 1)) (h3 : fanB F₀ Y₀ a - fanB F₀ Y₀ (c + 1) = 3) :
    R.vec (ell F₀ (c + 1)) 3 - R.vec (ell F₀ c) 3 / -mink (R.vec (ell F₀ (c + 1))) (R.vec (ell F₀ c)) <
      R.vec F₀.labs.1 3 - R.vec (ell F₀ (a + 1)) 3 / -mink (R.vec F₀.labs.1) (R.vec (ell F₀ (a + 1))) := by
  set X := F₀.labs.1 with hXdef
  have hanti : Antitone (fanB F₀ Y₀) := (strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)).antitone
  -- the labels
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = ((tlam R (fseq F₀ c).t ((fseq F₀ c).i + 1) : ℤ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = ((tlam R (fseq F₀ (a + 1)).t (fseq F₀ (a + 1)).i : ℤ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = ((tlam R (fseq F₀ c).t (fseq F₀ c).i : ℤ) : ℝ) := ⟨_, rfl⟩
  have hA : 0 < A := by rw [hAd]; exact_mod_cast tlam_pos R (fseq F₀ c).mem _
  have hB : 0 < B := by rw [hBd]; exact_mod_cast tlam_pos R (fseq F₀ (a + 1)).mem _
  have hK : 0 < K := by rw [hKd]; exact_mod_cast tlam_pos R (fseq F₀ c).mem _
  have r1 := neg_mink_rad F₀ (c + 1)
  rw [hk, Int.cast_one, one_pow] at r1
  have r2 := neg_mink_rad F₀ (a + 1)
  rw [← hBd] at r2
  have r3 := neg_mink_rad F₀ c
  rw [← hKd] at r3
  have r4 := neg_mink_far F₀ c
  rw [← hAd] at r4
  -- the last side `A / K ≤ 1/2`
  have hlast : fanB F₀ Y₀ c - fanB F₀ Y₀ (c + 1) = A / K := by
    rw [fan_drop F₀ hXY c, fan_far_eq F₀ c, hk, hAd, hKd]; push_cast; ring
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = fanB F₀ Y₀ (a + 1) - fanB F₀ Y₀ c := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδd]; linarith [hanti (show a + 1 ≤ c by omega)]
  have hcl := fanB_lt F₀ hXY c
  have hδ : δ < 1 / 2 := by rw [hδd]; linarith
  have hKA : 2 * A ≤ K := by
    have : A / K ≤ 1 / 2 := by rw [← hlast]; linarith
    rw [div_le_iff₀ hK] at this; linarith
  -- `D² ≤ B² K² δ²` in the cusp chart at `x`
  have hvx : ell F₀ 0 ≠ X := (ell_ne_x F₀ 0).symm
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hvx
  obtain ⟨g, -, hside, -⟩ := cusp_from hN hP hF F₀ Y₀ rfl hXY hb0
  have hsd : ∀ i, ‖cpt F₀ e₁ e₂ (i + 1) - cpt F₀ e₁ e₂ i‖ = fanB F₀ Y₀ i - fanB F₀ Y₀ (i + 1) := fun i => by
    rw [hside i, fanB_drop F₀ hXY i]
  have hnear := norm_sub_le_drop (cpt F₀ e₁ e₂) (fanB F₀ Y₀) hsd (show a + 1 ≤ c by omega)
  rw [← hδd] at hnear
  have hv1 : ell F₀ (a + 1) ≠ X := (ell_ne_x F₀ (a + 1)).symm
  have hv2 : ell F₀ c ≠ X := (ell_ne_x F₀ c).symm
  have hD : -mink (R.vec (ell F₀ (a + 1))) (R.vec (ell F₀ c)) ≤ B ^ 2 * K ^ 2 * δ ^ 2 := by
    rw [hF.neg_mink_chart (R.null _) (R.null _) (ht_pos R hv1).ne' (ht_pos R hv2).ne']
    have e1 : ht (R.vec X) (R.vec (ell F₀ (a + 1))) = B ^ 2 := by simp only [ht]; rw [mink_comm]; exact r2
    have e2 : ht (R.vec X) (R.vec (ell F₀ c)) = K ^ 2 := by simp only [ht]; rw [mink_comm]; exact r3
    rw [e1, e2, norm_sub_rev]
    have : ‖cpt F₀ e₁ e₂ c - cpt F₀ e₁ e₂ (a + 1)‖ ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnear 2
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have h6 : mink (R.vec (ell F₀ (c + 1))) (R.vec (ell F₀ (a + 1))) ≤ 0 :=
    mink_null_nonpos (R.null _) (R.null _) (R.future _) (R.future _)
  have key := causal_lorentz (U := R.vec X) (U' := R.vec (ell F₀ (c + 1))) (V := R.vec (ell F₀ (a + 1)))
    (V' := R.vec (ell F₀ c)) (R.null _) (R.null _) (R.null _) (R.null _) (R.future _) hA hB hKA
    (by linarith) (by linarith) (by linarith) (by rw [mink_comm]; linarith) (neg_neg _).symm h6 hD hδ0 hδ
  have e4 : -mink (R.vec (ell F₀ (c + 1))) (R.vec (ell F₀ c)) = A ^ 2 := by rw [mink_comm]; exact r4
  rw [e4, r2]
  exact key

/-- **No infinite row** (nw2920 §3): pairs of vertices along which the time component of the state strictly
decreases cannot go on forever, there being finitely many pairs. -/
theorem no_infinite_row (f : ℕ → Fin N.V × Fin N.V)
    (h : ∀ n, R.vec (f (n + 1)).1 3 - R.vec (f (n + 1)).2 3 / -mink (R.vec (f (n + 1)).1) (R.vec (f (n + 1)).2) <
      R.vec (f n).1 3 - R.vec (f n).2 3 / -mink (R.vec (f n).1) (R.vec (f n).2)) : False := by
  have hs : StrictAnti fun n => R.vec (f n).1 3 - R.vec (f n).2 3 / -mink (R.vec (f n).1) (R.vec (f n).2) :=
    strictAnti_nat_of_succ_lt h
  have hi : Function.Injective f := fun m n e => hs.injective (by simp only [e])
  exact not_injective_infinite_finite f hi

end Net

end

end IdealPrime
