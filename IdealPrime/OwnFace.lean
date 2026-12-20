import IdealPrime.Anchor

/-!
# The own face at a closest pair, and F2

`notes/g1-specs/2026-11-05-idealprime-localization.md` §§3–4 (with the audit's changes 2–3). At a vertex `x` with the
fan of `exists_start` (`X = F₀.pts.1`, `det2 X Y₀ = 1`, `fanB 1 < 0 < fanB 0`), the own face `F₀ = (X, B, C)` of a
triangulation with every face in 111/112/125 is one of five: with `β = det2 X B`, `χ = det2 C X`, `b = det2 Y₀ B`,
`c = det2 Y₀ C`, all positive, `p_B = b/β`, `p_C = −c/χ` and `det2 B C = χ b + β c` (Plücker), so (`own_classify`)
F0 `(p_C, p_B) = (−1, 1)`, F1 `(−1, 3/2)`, F2 `(−2, 1/2)`, F1' `(−3/2, 1)`, F2' `(−1/2, 2)`. The face across `B C`
(`across_face`) has third point `J` with `det2 B J = μ`, `det2 C J = ν`, both positive and small with `det2 B C`. In F2
`J ∼ Y₀`, and the mark beyond the half-integer end develops through `F₀` to `−⟨D, y⟩ = (3q − 1)/2 < q` (`f2_false`).
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn

noncomputable section

/-! ## Integers -/

/-- The own face in integers (`β, χ, b, c > 0`, `μ = χ b + β c`, the face lambdas `β, μ, χ` small): F0, F1, F2, F1',
F2'. -/
theorem own_classify {β χ μ b c : ℤ} (hb : 0 < b) (hc : 0 < c) (hμ : μ = χ * b + β * c) (hs : Small β μ χ) :
    (β = 1 ∧ χ = 1 ∧ μ = 2 ∧ b = 1 ∧ c = 1) ∨ (β = 2 ∧ χ = 1 ∧ μ = 5 ∧ b = 3 ∧ c = 1) ∨
    (β = 2 ∧ χ = 1 ∧ μ = 5 ∧ b = 1 ∧ c = 2) ∨ (β = 1 ∧ χ = 2 ∧ μ = 5 ∧ b = 1 ∧ c = 3) ∨
    (β = 1 ∧ χ = 2 ∧ μ = 5 ∧ b = 2 ∧ c = 1) := by
  rw [small_iff] at hs
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

/-- A side of length `5` in a small face: the other two are `1` and `2`. -/
theorem small_five {μ ν : ℤ} (hs : Small 5 μ ν) : (μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1) := by
  rw [small_iff] at hs
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
  omega

theorem plucker (X Y₀ B C : Z2) : det2 X Y₀ * det2 B C = det2 X B * det2 Y₀ C - det2 X C * det2 Y₀ B := by
  simp only [det2]; ring

/-- A Farey point from its two coordinates against `X` and `Y₀`. -/
theorem eq_of_coords {X Y₀ V : Z2} (hXY : det2 X Y₀ = 1) {a b : ℤ} (ha : det2 X V = a) (hb : det2 Y₀ V = b) :
    V = a • Y₀ - b • X := by
  funext k
  rw [coord_split hXY V k, ha, hb]; simp

theorem det2_comb (X Y₀ : Z2) (a b a' b' : ℤ) :
    det2 (a • Y₀ - b • X) (a' • Y₀ - b' • X) = (a * b' - a' * b) * det2 X Y₀ := by
  simp only [det2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem det2_X_comb (X Y₀ : Z2) (a b : ℤ) : det2 X (a • Y₀ - b • X) = a * det2 X Y₀ := by
  simp only [det2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem det2_comb_X (X Y₀ : Z2) (a b : ℤ) : det2 (a • Y₀ - b • X) X = -(a * det2 X Y₀) := by
  simp only [det2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem det2_Y_comb (X Y₀ : Z2) (a b : ℤ) : det2 Y₀ (a • Y₀ - b • X) = b * det2 X Y₀ := by
  simp only [det2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-! ## Faces -/

variable {N : Net} {R : RivinWitness N}

theorem tlam_mod (t : Fin N.V × Fin N.V × Fin N.V) (j : ℕ) : tlam R t j = tlam R t (j % 3) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases lt_or_ge j 3 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
      rw [tlam_add_three, ih k (by omega), Nat.add_mod_right]

/-- A placed face of a triangulation in 111/112/125 is small in its own reading. -/
theorem TFace.small (hsmall : ∀ t ∈ R.T, SmallT R t) (F : TFace R) :
    Small (det2 F.pts.1 F.pts.2.1) (det2 F.pts.2.1 F.pts.2.2) (det2 F.pts.2.2 F.pts.1) := by
  rw [F.det_A, F.det_C, F.det_B, tlam_mod F.t F.i, tlam_mod F.t (F.i + 1), tlam_mod F.t (F.i + 2)]
  have h := hsmall F.t F.mem
  unfold SmallT at h
  rcases (by omega : F.i % 3 = 0 ∨ F.i % 3 = 1 ∨ F.i % 3 = 2) with e | e | e
  · rw [e, show (F.i + 1) % 3 = 1 by omega, show (F.i + 2) % 3 = 2 by omega]; exact h
  · rw [e, show (F.i + 1) % 3 = 2 by omega, show (F.i + 2) % 3 = 0 by omega]; exact small_rot.2 h
  · rw [e, show (F.i + 1) % 3 = 0 by omega, show (F.i + 2) % 3 = 1 by omega]; exact small_rot.2 (small_rot.2 h)

/-- **The face across `B C`**: its third point `J`, read so that `det2 B J = μ > 0` and `det2 C J = ν > 0`, with
`(det2 B C, μ, ν)` small and the lambda lengths from `B` and `C` to `J`. -/
theorem across_face (hsmall : ∀ t ∈ R.T, SmallT R t) (G : TFace R) :
    ∃ (J : Z2) (μ ν : ℤ), 0 < μ ∧ 0 < ν ∧ Small (det2 G.pts.2.1 G.pts.2.2) μ ν ∧
      det2 G.pts.2.1 J = μ ∧ det2 G.pts.2.2 J = ν ∧
      -mink (R.vec G.labs.2.1) (R.vec (R.lab J)) = (μ : ℝ) ^ 2 ∧
      -mink (R.vec G.labs.2.2) (R.vec (R.lab J)) = (ν : ℝ) ^ 2 := by
  obtain ⟨F', h1, h2, h3, h4⟩ := G.rot.neighbor
  rw [G.labs_rot] at h1 h2
  rw [G.pts_rot] at h3 h4
  simp only [rot3] at h1 h2 h3 h4
  obtain ⟨-, gBC, -⟩ := G.ccw
  obtain ⟨c1, c2, c3⟩ := F'.ccw
  have hs := F'.small hsmall
  have hd := F'.faceData
  have hJl : ∀ J, PEq J F'.pts.2.2 → R.lab J = F'.labs.2.2 := fun J hJ => by
    rcases hJ with rfl | rfl
    · exact F'.lab_pts.2.2
    · rw [R.farey.neg]; exact F'.lab_pts.2.2
  have lbc : -mink (R.vec G.labs.2.1) (R.vec F'.labs.2.2) = (det2 F'.pts.2.1 F'.pts.2.2 : ℝ) ^ 2 := by
    have := hd.lbc; simp only [TFace.vecs, h2] at this; exact this
  have lca : -mink (R.vec G.labs.2.2) (R.vec F'.labs.2.2) = (det2 F'.pts.2.2 F'.pts.1 : ℝ) ^ 2 := by
    have := hd.lca; simp only [TFace.vecs, h1] at this; rw [mink_comm]; exact this
  have nB : F'.labs.2.2 = R.lab F'.pts.2.2 := F'.lab_pts.2.2.symm
  rcases h3 with e3 | e3 <;> rcases h4 with e4 | e4
  · have : det2 F'.pts.1 F'.pts.2.1 = -det2 G.pts.2.1 G.pts.2.2 := by
      rw [e3, e4]; exact det2_comm _ _
    linarith
  · refine ⟨-F'.pts.2.2, det2 F'.pts.2.1 F'.pts.2.2, det2 F'.pts.2.2 F'.pts.1, c2, c3, ?_, ?_, ?_, ?_, ?_⟩
    · have : det2 F'.pts.1 F'.pts.2.1 = det2 G.pts.2.1 G.pts.2.2 := by
        rw [e3, e4]; simp only [det2, Pi.neg_apply]; ring
      rwa [this] at hs
    · rw [e4]; simp only [det2, Pi.neg_apply]; ring
    · rw [e3]; simp only [det2, Pi.neg_apply]; ring
    · rw [R.farey.neg, ← nB]; exact lbc
    · rw [R.farey.neg, ← nB]; exact lca
  · refine ⟨F'.pts.2.2, det2 F'.pts.2.1 F'.pts.2.2, det2 F'.pts.2.2 F'.pts.1, c2, c3, ?_, ?_, ?_, ?_, ?_⟩
    · have : det2 F'.pts.1 F'.pts.2.1 = det2 G.pts.2.1 G.pts.2.2 := by
        rw [e3, e4]; simp only [det2, Pi.neg_apply]; ring
      rwa [this] at hs
    · rw [e4]
    · rw [e3]; simp only [det2, Pi.neg_apply]; ring
    · rw [← nB]; exact lbc
    · rw [← nB]; exact lca
  · have : det2 F'.pts.1 F'.pts.2.1 = -det2 G.pts.2.1 G.pts.2.2 := by
      rw [e3, e4]; simp only [det2, Pi.neg_apply]; ring
    linarith

/-- **The own face** (§3): one of the five. -/
theorem own_cases (hsmall : ∀ t ∈ R.T, SmallT R t) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
    (hb0 : 0 < fanB F₀ Y₀ 0) (hb1 : fanB F₀ Y₀ 1 < 0) :
    (F₀.pts.2.1 = (1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1 ∧ F₀.pts.2.2 = (-1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1) ∨
    (F₀.pts.2.1 = (2 : ℤ) • Y₀ - (3 : ℤ) • F₀.pts.1 ∧ F₀.pts.2.2 = (-1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1) ∨
    (F₀.pts.2.1 = (2 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1 ∧ F₀.pts.2.2 = (-1 : ℤ) • Y₀ - (2 : ℤ) • F₀.pts.1) ∨
    (F₀.pts.2.1 = (1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1 ∧ F₀.pts.2.2 = (-2 : ℤ) • Y₀ - (3 : ℤ) • F₀.pts.1) ∨
    (F₀.pts.2.1 = (1 : ℤ) • Y₀ - (2 : ℤ) • F₀.pts.1 ∧ F₀.pts.2.2 = (-2 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1) := by
  have hβ := tlam_pos R F₀.mem F₀.i
  have hχ := tlam_pos R F₀.mem (F₀.i + 2)
  rw [← F₀.det_A] at hβ
  rw [← F₀.det_B] at hχ
  rw [fanB_zero, F₀.det_A.symm] at hb0
  rw [fanB_one, F₀.det_B.symm] at hb1
  have hb : 0 < det2 Y₀ F₀.pts.2.1 := by
    have h : (0 : ℝ) < det2 Y₀ F₀.pts.2.1 := by
      have := (div_pos_iff_of_pos_right (by exact_mod_cast hβ : (0 : ℝ) < det2 F₀.pts.1 F₀.pts.2.1)).1 hb0
      exact this
    exact_mod_cast h
  have hc : 0 < det2 Y₀ F₀.pts.2.2 := by
    have h : (0 : ℝ) < det2 Y₀ F₀.pts.2.2 := by
      have h' : (0 : ℝ) < (det2 Y₀ F₀.pts.2.2 : ℝ) / det2 F₀.pts.2.2 F₀.pts.1 := by linarith
      exact (div_pos_iff_of_pos_right (by exact_mod_cast hχ)).1 h'
    exact_mod_cast h
  have hμ : det2 F₀.pts.2.1 F₀.pts.2.2 =
      det2 F₀.pts.2.2 F₀.pts.1 * det2 Y₀ F₀.pts.2.1 + det2 F₀.pts.1 F₀.pts.2.1 * det2 Y₀ F₀.pts.2.2 := by
    have := plucker F₀.pts.1 Y₀ F₀.pts.2.1 F₀.pts.2.2
    rw [hXY, one_mul] at this
    rw [this, det2_comm F₀.pts.2.2 F₀.pts.1]; ring
  have hXC : det2 F₀.pts.1 F₀.pts.2.2 = -det2 F₀.pts.2.2 F₀.pts.1 := by rw [det2_comm F₀.pts.2.2]
  rcases own_classify hb hc hμ (F₀.small hsmall) with
    ⟨e1, e2, -, e4, e5⟩ | ⟨e1, e2, -, e4, e5⟩ | ⟨e1, e2, -, e4, e5⟩ | ⟨e1, e2, -, e4, e5⟩ | ⟨e1, e2, -, e4, e5⟩
  · exact Or.inl ⟨eq_of_coords hXY e1 e4, eq_of_coords hXY (by rw [hXC, e2]) e5⟩
  · exact Or.inr (Or.inl ⟨eq_of_coords hXY e1 e4, eq_of_coords hXY (by rw [hXC, e2]) e5⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨eq_of_coords hXY e1 e4, eq_of_coords hXY (by rw [hXC, e2]) e5⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨eq_of_coords hXY e1 e4, eq_of_coords hXY (by rw [hXC, e2]) e5⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨eq_of_coords hXY e1 e4, eq_of_coords hXY (by rw [hXC, e2]) e5⟩)))

theorem det2_comb_left (X Y₀ V : Z2) (a b : ℤ) : det2 (a • Y₀ - b • X) V = a * det2 Y₀ V - b * det2 X V := by
  simp only [det2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- `−⟨D W, v⟩` from the development's coefficients. -/
theorem TFace.neg_mink_dev_at (F : TFace R) (W : Z2) (v : Fin N.V) :
    -mink (F.dev W) (R.vec v) =
      coef F.pts.1 F.pts.2.1 F.pts.2.2 W * -mink (R.vec F.labs.1) (R.vec v) +
      coef F.pts.2.1 F.pts.2.2 F.pts.1 W * -mink (R.vec F.labs.2.1) (R.vec v) +
      coef F.pts.2.2 F.pts.1 F.pts.2.1 W * -mink (R.vec F.labs.2.2) (R.vec v) := by
  simp only [TFace.dev, IdealPrime.dev, TFace.vecs, mink_add_l, mink_smul_l]; ring

/-- **F2 is impossible** (§4, audit change 3): the face across the long side is `(·, ·, y)`, and the mark beyond the
half-integer end develops through the own face to `−⟨D, y⟩ = (3q − 1)/2 < q`. -/
theorem f2_false (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hsmall : ∀ t ∈ R.T, SmallT R t)
    (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) {y : Fin N.V} (hlY : R.lab Y₀ = y)
    (hq1 : -mink (R.vec F₀.labs.1) (R.vec y) < 1)
    (hmin : ∀ u v, u ≠ v → -mink (R.vec F₀.labs.1) (R.vec y) ≤ -mink (R.vec u) (R.vec v))
    (hcase : (F₀.pts.2.1 = (2 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1 ∧ F₀.pts.2.2 = (-1 : ℤ) • Y₀ - (2 : ℤ) • F₀.pts.1) ∨
      (F₀.pts.2.1 = (1 : ℤ) • Y₀ - (2 : ℤ) • F₀.pts.1 ∧ F₀.pts.2.2 = (-2 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1)) :
    False := by
  have hH := hingeCmp_of_poly hP
  obtain ⟨J, μ, ν, hμ, hν, hs, hBJ, hCJ, lB, lC⟩ := across_face hsmall F₀
  set q := -mink (R.vec F₀.labs.1) (R.vec y) with hqdef
  have hlB : F₀.labs.2.1 = R.lab F₀.pts.2.1 := F₀.lab_pts.2.1.symm
  have hlX : R.lab F₀.pts.1 = F₀.labs.1 := F₀.lab_pts.1
  have hJy : ∀ a b : ℤ, J = a • Y₀ - b • F₀.pts.1 → a = -1 → b = 0 → R.lab J = y := fun a b hJ ha hb => by
    rw [hJ, ha, hb]; simp only [neg_smul, one_smul, zero_smul, sub_zero]; rw [R.farey.neg, hlY]
  rcases hcase with ⟨hB, hC⟩ | ⟨hB, hC⟩
  · -- F2: `(p_C, p_B) = (−2, 1/2)`, `W = Y₀ − X` across the edge `X B`
    have h5 : det2 F₀.pts.2.1 F₀.pts.2.2 = 5 := by rw [hB, hC, det2_comb, hXY]; norm_num
    rw [h5] at hs
    rw [hB, det2_comb_left] at hBJ
    rw [hC, det2_comb_left] at hCJ
    have hJ := eq_of_coords hXY (V := J) rfl rfl
    rcases small_five hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hy := hJy _ _ hJ (by omega) (by omega)
      rw [hy] at lB lC
      set W : Z2 := (1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1 with hW
      have hXW : det2 F₀.pts.1 W = 1 := by rw [hW, det2_X_comb, hXY]; norm_num
      have hside : side F₀.rot.rot.pts.2.1 F₀.rot.rot.pts.2.2 W ≤ 0 := by
        rw [TFace.pts_rot_rot]; simp only [side]
        rw [hXW, hB, hW, det2_comb, det2_X_comb, hXY]; norm_num
      have harm := arm_at hH F₀.rot.rot (primitive_of_det2 hXW) hside y
      rw [TFace.dev_rot', TFace.dev_rot', TFace.neg_mink_dev_at] at harm
      have c1 : coef F₀.pts.1 F₀.pts.2.1 F₀.pts.2.2 W = 3 / 2 := by
        simp only [coef]; rw [hB, hC, hW, det2_comb, det2_comb, det2_X_comb, det2_X_comb, hXY]; norm_num
      have c2 : coef F₀.pts.2.1 F₀.pts.2.2 F₀.pts.1 W = 3 / 10 := by
        simp only [coef]; rw [hB, hC, hW, det2_comb, det2_comb, det2_comb_X, det2_comb_X, hXY]; norm_num
      have c3 : coef F₀.pts.2.2 F₀.pts.1 F₀.pts.2.1 W = -1 / 5 := by
        simp only [coef]; rw [hB, hC, hW, det2_comb, det2_comb, det2_comb_X, det2_comb_X, hXY]; norm_num
      rw [c1, c2, c3, lB, lC] at harm
      have hne : R.lab W ≠ y := by
        have ha := arc_line (R := R) hN hXW 0
        have e : W + ((0 + 1 : ℕ) : ℤ) • F₀.pts.1 = Y₀ := by
          rw [hW]; funext k; simp
        rw [e, hlY] at ha
        simpa using (ne_of_mem_linkArcs hN ha).2.1
      have := hmin _ _ hne
      push_cast at harm
      linarith
    · omega
  · -- F2': `(p_C, p_B) = (−1/2, 2)`, `W = Y₀ + X` across the edge `C X`
    have h5 : det2 F₀.pts.2.1 F₀.pts.2.2 = 5 := by rw [hB, hC, det2_comb, hXY]; norm_num
    rw [h5] at hs
    rw [hB, det2_comb_left] at hBJ
    rw [hC, det2_comb_left] at hCJ
    have hJ := eq_of_coords hXY (V := J) rfl rfl
    rcases small_five hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · have hy := hJy _ _ hJ (by omega) (by omega)
      rw [hy] at lB lC
      set W : Z2 := (1 : ℤ) • Y₀ - (-1 : ℤ) • F₀.pts.1 with hW
      have hXW : det2 F₀.pts.1 W = 1 := by rw [hW, det2_X_comb, hXY]; norm_num
      have hside : side F₀.rot.pts.2.1 F₀.rot.pts.2.2 W ≤ 0 := by
        rw [TFace.pts_rot]; simp only [side, rot3]
        rw [hC, hW, det2_comb, det2_comb_X, det2_comb_X, hXY]; norm_num
      have harm := arm_at hH F₀.rot (primitive_of_det2 hXW) hside y
      rw [TFace.dev_rot', TFace.neg_mink_dev_at] at harm
      have c1 : coef F₀.pts.1 F₀.pts.2.1 F₀.pts.2.2 W = 3 / 2 := by
        simp only [coef]; rw [hB, hC, hW, det2_comb, det2_comb, det2_X_comb, det2_X_comb, hXY]; norm_num
      have c2 : coef F₀.pts.2.1 F₀.pts.2.2 F₀.pts.1 W = -1 / 5 := by
        simp only [coef]; rw [hB, hC, hW, det2_comb, det2_comb, det2_comb_X, det2_comb_X, hXY]; norm_num
      have c3 : coef F₀.pts.2.2 F₀.pts.1 F₀.pts.2.1 W = 3 / 10 := by
        simp only [coef]; rw [hB, hC, hW, det2_comb, det2_comb, det2_comb_X, det2_comb_X, hXY]; norm_num
      rw [c1, c2, c3, lB, lC] at harm
      have hne : R.lab W ≠ y := by
        have ha := arc_line (R := R) hN hXY 0
        have e : Y₀ + ((0 + 1 : ℕ) : ℤ) • F₀.pts.1 = W := by
          rw [hW]; funext k; simp
        rw [e] at ha
        simp only [Nat.cast_zero, zero_smul, add_zero] at ha
        rw [hlY] at ha
        exact fun h => (ne_of_mem_linkArcs hN ha).2.1 h.symm
      have := hmin _ _ hne
      push_cast at harm
      linarith

end

end IdealPrime
