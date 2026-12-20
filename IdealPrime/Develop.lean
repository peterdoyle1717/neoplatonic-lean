import IdealPrime.Rivin
import FixedSep.Nondeg

/-!
# Development into a face, and the one-hinge arm comparison (IdealPrime step 3a)

A lifted face of `T` has vertices `a, b, c` at Farey points `A, B, C`. The development of a Farey point
`Y` into its plane is the Lagrange interpolation of `Y ⊗ Y` from `A ⊗ A, B ⊗ B, C ⊗ C`: the coefficient of
`a` is `det2 Y B det2 Y C / (det2 A B det2 A C)`, so that `-mink (dev …) v = det2 V Y ^ 2` at the three
vertices (`plucker_sq`). Across a hinge `ab` to the face `(b, a, d)`, a point `Y` beyond the hinge
(`side A B Y ≤ 0`) develops no farther from any vertex `q` on the inner side of both planes into the
far face than into the near one (`hinge_le`). The fold, `det4 a b c d = 0` with `-mink c d < det2 C D ^ 2`,
is excluded by hypothesis: there the comparison fails (G1 audit fixture,
`notes/g1-specs/2026-11-05-idealprime-develop.md`).
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests Matrix

/-- `Y` against the line `AB`: negative iff `Y` lies across `AB` from the third vertex of a face. -/
def side (A B Y : Z2) : ℤ := det2 A Y * det2 Y B * det2 A B

/-- The coefficient of the vertex `A` of the face `(A, B, C)` in the development of `Y`. -/
noncomputable def coef (A B C Y : Z2) : ℝ :=
  ((det2 Y B : ℝ) * det2 Y C) / ((det2 A B : ℝ) * det2 A C)

/-- The development of the Farey point `Y` into the plane of the face with vertices `a, b, c` at `A, B, C`. -/
noncomputable def dev (a b c : Fin 4 → ℝ) (A B C Y : Z2) : Fin 4 → ℝ :=
  coef A B C Y • a + coef B C A Y • b + coef C A B Y • c

/-- A lifted face: null vertices whose products are the squared Farey lambda lengths. -/
structure FaceData (a b c : Fin 4 → ℝ) (A B C : Z2) : Prop where
  na : mink a a = 0
  nb : mink b b = 0
  nc : mink c c = 0
  hAB : det2 A B ≠ 0
  hBC : det2 B C ≠ 0
  hCA : det2 C A ≠ 0
  lab : -mink a b = (det2 A B : ℝ) ^ 2
  lbc : -mink b c = (det2 B C : ℝ) ^ 2
  lca : -mink c a = (det2 C A : ℝ) ^ 2

theorem det2_cast (X Y : Z2) : (det2 X Y : ℝ) = (X 0 : ℝ) * Y 1 - X 1 * Y 0 := by
  simp [det2]

theorem det2_self (X : Z2) : det2 X X = 0 := by simp [det2]; ring

theorem det2_sq_comm (X Y : Z2) : (det2 X Y : ℝ) ^ 2 = (det2 Y X : ℝ) ^ 2 := by
  simp only [det2_cast]; ring

theorem det2_neg_left (X Y : Z2) : det2 (-X) Y = -det2 X Y := by simp [det2]; ring

theorem det2_neg_right (X Y : Z2) : det2 X (-Y) = -det2 X Y := by simp [det2]; ring

theorem det2_mulVec (g : Matrix (Fin 2) (Fin 2) ℤ) (X Y : Z2) :
    det2 (g *ᵥ X) (g *ᵥ Y) = g.det * det2 X Y := by
  simp [det2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

/-- The Farey interpolation identity: `Y ⊗ Y = Σ coef • V ⊗ V`, read against `Z ⊗ Z`. -/
theorem plucker_sq {A B C : Z2} (hAB : det2 A B ≠ 0) (hBC : det2 B C ≠ 0) (hCA : det2 C A ≠ 0)
    (Y Z : Z2) :
    coef A B C Y * (det2 A Z : ℝ) ^ 2 + coef B C A Y * (det2 B Z : ℝ) ^ 2 +
      coef C A B Y * (det2 C Z : ℝ) ^ 2 = (det2 Y Z : ℝ) ^ 2 := by
  have h1 : (A 0 : ℝ) * B 1 - A 1 * B 0 ≠ 0 := by rw [← det2_cast]; exact_mod_cast hAB
  have h2 : (B 0 : ℝ) * C 1 - B 1 * C 0 ≠ 0 := by rw [← det2_cast]; exact_mod_cast hBC
  have h3 : (C 0 : ℝ) * A 1 - C 1 * A 0 ≠ 0 := by rw [← det2_cast]; exact_mod_cast hCA
  have h1' : (B 0 : ℝ) * A 1 - B 1 * A 0 ≠ 0 := fun h => h1 (by linear_combination -h)
  have h2' : (C 0 : ℝ) * B 1 - C 1 * B 0 ≠ 0 := fun h => h2 (by linear_combination -h)
  have h3' : (A 0 : ℝ) * C 1 - A 1 * C 0 ≠ 0 := fun h => h3 (by linear_combination -h)
  simp only [coef, det2_cast]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_add_div _ _ (mul_ne_zero h1 h3') (mul_ne_zero h2 h1'),
    div_add_div _ _ (mul_ne_zero (mul_ne_zero h1 h3') (mul_ne_zero h2 h1')) (mul_ne_zero h3 h2'),
    div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h3') (mul_ne_zero h2 h1')) (mul_ne_zero h3 h2'))]
  ring

theorem coef_neg_Y (A B C Y : Z2) : coef A B C (-Y) = coef A B C Y := by
  simp only [coef, det2_neg_left]; push_cast; ring

theorem coef_neg_A (A B C Y : Z2) : coef (-A) B C Y = coef A B C Y := by
  simp only [coef, det2_neg_left]; push_cast; ring

theorem coef_neg_B (A B C Y : Z2) : coef A (-B) C Y = coef A B C Y := by
  simp only [coef, det2_neg_right]; push_cast; ring

theorem coef_neg_C (A B C Y : Z2) : coef A B (-C) Y = coef A B C Y := by
  simp only [coef, det2_neg_right]; push_cast; ring

/-- `dev` reads its Farey points up to sign. -/
theorem dev_neg (a b c : Fin 4 → ℝ) (A B C Y : Z2) :
    dev a b c (-A) B C Y = dev a b c A B C Y ∧ dev a b c A (-B) C Y = dev a b c A B C Y ∧
      dev a b c A B (-C) Y = dev a b c A B C Y ∧ dev a b c A B C (-Y) = dev a b c A B C Y := by
  simp only [dev, coef_neg_A, coef_neg_B, coef_neg_C, coef_neg_Y, and_self]

/-- `dev` is invariant under `SL(2, ℤ)` acting on all four Farey points. -/
theorem dev_mulVec (a b c : Fin 4 → ℝ) (A B C Y : Z2) {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    dev a b c (g *ᵥ A) (g *ᵥ B) (g *ᵥ C) (g *ᵥ Y) = dev a b c A B C Y := by
  simp only [dev, coef, det2_mulVec, hg, one_mul]

theorem neg_mink_dev (a b c : Fin 4 → ℝ) (A B C Y : Z2) (q : Fin 4 → ℝ) :
    -mink (dev a b c A B C Y) q =
      coef A B C Y * -mink a q + coef B C A Y * -mink b q + coef C A B Y * -mink c q := by
  simp only [dev, mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Interpolation: where `q` has the Farey products of `Q` with the three vertices, it has them with `dev`. -/
theorem dev_interp {a b c q : Fin 4 → ℝ} {A B C Q : Z2} (hAB : det2 A B ≠ 0) (hBC : det2 B C ≠ 0)
    (hCA : det2 C A ≠ 0) (Y : Z2) (ha : -mink a q = (det2 A Q : ℝ) ^ 2)
    (hb : -mink b q = (det2 B Q : ℝ) ^ 2) (hc : -mink c q = (det2 C Q : ℝ) ^ 2) :
    -mink (dev a b c A B C Y) q = (det2 Y Q : ℝ) ^ 2 := by
  rw [neg_mink_dev, ha, hb, hc]; exact plucker_sq hAB hBC hCA Y Q

namespace FaceData

variable {a b c : Fin 4 → ℝ} {A B C : Z2}

theorem rot (h : FaceData a b c A B C) : FaceData b c a B C A :=
  ⟨h.nb, h.nc, h.na, h.hBC, h.hCA, h.hAB, h.lbc, h.lca, h.lab⟩

theorem va (h : FaceData a b c A B C) : -mink a a = (det2 A A : ℝ) ^ 2 := by
  rw [h.na, det2_self]; simp

theorem vb (h : FaceData a b c A B C) : -mink b a = (det2 B A : ℝ) ^ 2 := by
  rw [mink_comm, h.lab, det2_sq_comm]

theorem vc (h : FaceData a b c A B C) : -mink c a = (det2 C A : ℝ) ^ 2 := h.lca

/-- At a vertex the development is that vertex's Farey product. -/
theorem mink_dev_a (h : FaceData a b c A B C) (Y : Z2) :
    -mink (dev a b c A B C Y) a = (det2 A Y : ℝ) ^ 2 := by
  rw [dev_interp h.hAB h.hBC h.hCA Y h.va h.vb h.vc, det2_sq_comm]

end FaceData

theorem dev_rot (a b c : Fin 4 → ℝ) (A B C Y : Z2) : dev b c a B C A Y = dev a b c A B C Y := by
  simp only [dev]; abel

theorem FaceData.mink_dev_b {a b c : Fin 4 → ℝ} {A B C : Z2} (h : FaceData a b c A B C) (Y : Z2) :
    -mink (dev a b c A B C Y) b = (det2 B Y : ℝ) ^ 2 := by
  rw [← dev_rot]; exact h.rot.mink_dev_a Y

theorem FaceData.mink_dev_c {a b c : Fin 4 → ℝ} {A B C : Z2} (h : FaceData a b c A B C) (Y : Z2) :
    -mink (dev a b c A B C Y) c = (det2 C Y : ℝ) ^ 2 := by
  rw [← dev_rot, ← dev_rot]; exact h.rot.rot.mink_dev_a Y

/-- The coefficient of the third vertex is the ratio of sides. -/
theorem coef_third {A B C : Z2} (h : side A B C ≠ 0) (Y : Z2) :
    coef C A B Y = (side A B Y : ℝ) / side A B C := by
  have h' : (side A B C : ℝ) ≠ 0 := by exact_mod_cast h
  have hCA : (det2 C A : ℝ) ≠ 0 := by
    intro h0; apply h'; simp only [side, Int.cast_mul]
    rw [show (det2 A C : ℝ) = -det2 C A by simp only [det2_cast]; ring, h0]; ring
  have hCB : (det2 C B : ℝ) ≠ 0 := by
    intro h0; apply h'; simp only [side, Int.cast_mul, h0]; ring
  rw [coef, eq_div_iff h', div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hCA hCB)]
  simp only [side, Int.cast_mul, det2_cast]; ring

theorem side_swap (A B Y : Z2) : side B A Y = -side A B Y := by
  simp only [side, det2]; ring

/-- The determinant of a symmetric `4 × 4` matrix with zero diagonal. -/
theorem det4_gram_zero_diag (x y z u v w : ℝ) :
    det4 ![0, x, y, z] ![x, 0, u, v] ![y, u, 0, w] ![z, v, w, 0] =
      x ^ 2 * w ^ 2 + y ^ 2 * v ^ 2 + z ^ 2 * u ^ 2 - 2 * (x * w * y * v + x * w * z * u + y * v * z * u) := by
  simp [det4_eq]; ring

/-- Ptolemy at a hinge: the sixth product is at most the Farey one. -/
theorem ptolemy_le {a b c d : Fin 4 → ℝ} {A B C D : Z2} (hF : FaceData a b c A B C)
    (hF' : FaceData b a d B A D) (hC : 0 < side A B C) (hD : side A B D < 0) :
    -mink c d ≤ (det2 C D : ℝ) ^ 2 := by
  set X := -mink c d with hX
  set P : ℝ := (det2 C A : ℝ) * det2 D B with hP
  set R : ℝ := (det2 A D : ℝ) * det2 B C with hR
  set ℓ : ℝ := (det2 A B : ℝ) ^ 2 with hℓ
  have hab : mink a b = -ℓ := by linarith [hF.lab]
  have hba : mink b a = -ℓ := by rw [mink_comm]; exact hab
  have hbc : mink b c = -(det2 B C : ℝ) ^ 2 := by linarith [hF.lbc]
  have hcb : mink c b = -(det2 B C : ℝ) ^ 2 := by rw [mink_comm]; exact hbc
  have hca : mink c a = -(det2 C A : ℝ) ^ 2 := by linarith [hF.lca]
  have hac : mink a c = -(det2 C A : ℝ) ^ 2 := by rw [mink_comm]; exact hca
  have had : mink a d = -(det2 A D : ℝ) ^ 2 := by linarith [hF'.lbc]
  have hda : mink d a = -(det2 A D : ℝ) ^ 2 := by rw [mink_comm]; exact had
  have hdb : mink d b = -(det2 D B : ℝ) ^ 2 := by linarith [hF'.lca]
  have hbd : mink b d = -(det2 D B : ℝ) ^ 2 := by rw [mink_comm]; exact hdb
  have hcd : mink c d = -X := by rw [hX]; ring
  have hdc : mink d c = -X := by rw [mink_comm]; exact hcd
  have hG : det4 a b c d * det4 a b c d = -((ℓ * X - (P + R) ^ 2) * (ℓ * X - (P - R) ^ 2)) := by
    rw [gram_det, hF.na, hF.nb, hF.nc, hF'.nc, hab, hba, hbc, hcb, hca, hac, had, hda, hdb, hbd,
      hcd, hdc]
    rw [det4_gram_zero_diag]
    ring
  have hpl : (det2 A B : ℝ) * det2 C D = P - R := by
    simp only [hP, hR, det2_cast]; ring
  have hsides : ((side A B C : ℤ) : ℝ) * (side A B D : ℝ) = ℓ * (P * R) := by
    simp only [side, Int.cast_mul, hℓ, hP, hR, det2_cast]; ring
  have hCD : ((side A B C : ℤ) : ℝ) * (side A B D : ℝ) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast hC) (by exact_mod_cast hD)
  have hℓ0 : 0 < ℓ := by
    have : (det2 A B : ℝ) ≠ 0 := by exact_mod_cast hF.hAB
    positivity
  have hPR : P * R < 0 := by
    by_contra h; push Not at h; nlinarith [mul_nonneg hℓ0.le h]
  have hsq : 0 ≤ det4 a b c d * det4 a b c d := mul_self_nonneg _
  by_contra hlt
  push Not at hlt
  have h1 : (P - R) ^ 2 < ℓ * X := by
    rw [← hpl, mul_pow]; exact mul_lt_mul_of_pos_left hlt hℓ0
  have h2 : 0 < (ℓ * X - (P + R) ^ 2) * (ℓ * X - (P - R) ^ 2) :=
    mul_pos (by nlinarith) (by linarith)
  linarith

/-- A null vector orthogonal to a nonzero null vector `a` is a multiple of it. -/
theorem null_perp {a w : Fin 4 → ℝ} (ha : mink a a = 0) (h3 : a 3 ≠ 0) (hw : mink w w = 0)
    (hwa : mink w a = 0) : w = (w 3 / a 3) • a := by
  set s := w 3 / a 3 with hs
  have hz3 : w 3 - s * a 3 = 0 := by rw [hs]; field_simp; ring
  have hsum : (w 0 - s * a 0) ^ 2 + (w 1 - s * a 1) ^ 2 + (w 2 - s * a 2) ^ 2 = 0 := by
    have e : (w 0 - s * a 0) ^ 2 + (w 1 - s * a 1) ^ 2 + (w 2 - s * a 2) ^ 2 - (w 3 - s * a 3) ^ 2 =
        mink w w - 2 * s * mink w a + s ^ 2 * mink a a := by simp only [mink]; ring
    rw [hw, hwa, ha, hz3] at e; linarith
  have e0 : w 0 - s * a 0 = 0 := by
    nlinarith [sq_nonneg (w 0 - s * a 0), sq_nonneg (w 1 - s * a 1), sq_nonneg (w 2 - s * a 2)]
  have e1 : w 1 - s * a 1 = 0 := by
    nlinarith [sq_nonneg (w 0 - s * a 0), sq_nonneg (w 1 - s * a 1), sq_nonneg (w 2 - s * a 2)]
  have e2 : w 2 - s * a 2 = 0 := by
    nlinarith [sq_nonneg (w 0 - s * a 0), sq_nonneg (w 1 - s * a 1), sq_nonneg (w 2 - s * a 2)]
  funext i
  fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul] <;> simp <;> linarith

/-- A null vector with a nonzero product with another vector has nonzero time coordinate. -/
theorem time_ne_zero {a b : Fin 4 → ℝ} (ha : mink a a = 0) (hab : mink a b ≠ 0) : a 3 ≠ 0 := by
  intro h3
  have hsum : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 0 := by
    have := ha; simp only [mink, h3] at this; nlinarith
  have e0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
  have e1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
  have e2 : a 2 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
  apply hab; simp only [mink, e0, e1, e2, h3]; ring

/-- A flat hinge: the two faces develop every Farey point to the same vector. -/
theorem dev_flat {a b c d : Fin 4 → ℝ} {A B C D : Z2} (hF : FaceData a b c A B C)
    (hF' : FaceData b a d B A D) (hflat : -mink c d = (det2 C D : ℝ) ^ 2) (Y : Z2) :
    dev a b c A B C Y = dev b a d B A D Y := by
  set u := dev a b c A B C Y
  set u' := dev b a d B A D Y
  set w := u - u' with hw
  have hmw : ∀ v, mink w v = mink u v - mink u' v := fun v => by
    rw [hw, mink_comm, mink_sub_right, mink_comm v, mink_comm v]
  -- the six products of the four vertices
  have hda : -mink d a = (det2 D A : ℝ) ^ 2 := by rw [mink_comm, hF'.lbc, det2_sq_comm]
  have hdb : -mink d b = (det2 D B : ℝ) ^ 2 := hF'.lca
  have hdc : -mink d c = (det2 D C : ℝ) ^ 2 := by rw [mink_comm, hflat, det2_sq_comm]
  have hdd : -mink d d = (det2 D D : ℝ) ^ 2 := by rw [hF'.nc, det2_self]; simp
  have hcd : -mink c d = (det2 C D : ℝ) ^ 2 := hflat
  have hFa := hF.mink_dev_a Y
  have hFb := hF.mink_dev_b Y
  have hFc := hF.mink_dev_c Y
  have hF'a := hF'.mink_dev_b Y
  have hF'b := hF'.mink_dev_a Y
  have hF'd := hF'.mink_dev_c Y
  have hFd : -mink u d = (det2 D Y : ℝ) ^ 2 := by
    rw [dev_interp hF.hAB hF.hBC hF.hCA Y hF'.lbc
      (by rw [mink_comm, hF'.lca, det2_sq_comm]) hcd, det2_sq_comm]
  have hF'c : -mink u' c = (det2 C Y : ℝ) ^ 2 := by
    rw [dev_interp hF'.hAB hF'.hBC hF'.hCA Y hF.lbc (by rw [mink_comm, hF.lca, det2_sq_comm]) hdc,
      det2_sq_comm]
  have wa : mink w a = 0 := by rw [hmw]; linarith
  have wb : mink w b = 0 := by rw [hmw]; linarith
  have wc : mink w c = 0 := by rw [hmw]; linarith
  have wd : mink w d = 0 := by rw [hmw]; linarith
  have ww : mink w w = 0 := by
    have e : mink w w = mink w u - mink w u' := by
      rw [show mink w u = mink u w from mink_comm _ _, show mink w u' = mink u' w from mink_comm _ _,
        ← hmw]
    have eu : mink u w = 0 := by
      have := neg_mink_dev a b c A B C Y w
      rw [mink_comm a, mink_comm b, mink_comm c, wa, wb, wc] at this; linarith
    have eu' : mink u' w = 0 := by
      have := neg_mink_dev b a d B A D Y w
      rw [mink_comm b, mink_comm a, mink_comm d, wa, wb, wd] at this; linarith
    rw [e, mink_comm w u, mink_comm w u', eu, eu']; ring
  have hab0 : mink a b ≠ 0 := by
    have : (det2 A B : ℝ) ≠ 0 := by exact_mod_cast hF.hAB
    have := pow_pos (abs_pos.2 this) 2
    rw [sq_abs] at this; linarith [hF.lab]
  have hw0 : w = (w 3 / a 3) • a := null_perp hF.na (time_ne_zero hF.na hab0) ww wa
  have hs : w 3 / a 3 = 0 := by
    have := wb; rw [hw0, mink_comm, mink_smul_right, mink_comm] at this
    exact (mul_eq_zero.1 this).resolve_right hab0
  have : w = 0 := by rw [hw0, hs, zero_smul]
  exact sub_eq_zero.1 this

/-- **The one-hinge arm comparison.** Across the hinge `ab` from the face `(a, b, c)` to `(b, a, d)`, a
Farey point `Y` beyond the hinge develops no farther from a vertex `q` on the inner side of both faces
into the far face than into the near one. The fold is excluded by `hconv`. -/
theorem hinge_le {a b c d q : Fin 4 → ℝ} {A B C D Y : Z2} (hF : FaceData a b c A B C)
    (hF' : FaceData b a d B A D) (hC : 0 < side A B C) (hD : side A B D < 0)
    (hconv : 0 < det4 a b c d ∨ -mink c d = (det2 C D : ℝ) ^ 2) (hY : side A B Y ≤ 0)
    (hq : 0 ≤ det4 a b c q) (hq' : 0 ≤ det4 b a d q) :
    -mink (dev b a d B A D Y) q ≤ -mink (dev a b c A B C Y) q := by
  rcases hconv with hpos | hflat
  swap
  · rw [dev_flat hF hF' hflat Y]
  set u := dev a b c A B C Y
  set u' := dev b a d B A D Y
  set w := u' - u with hw
  have hmw : ∀ v, mink w v = mink u' v - mink u v := fun v => by
    rw [hw, mink_comm, mink_sub_right, mink_comm v, mink_comm v]
  set X := -mink c d with hX
  have hpt : X ≤ (det2 C D : ℝ) ^ 2 := ptolemy_le hF hF' hC hD
  -- the coefficients of the two third vertices
  have hCne : side A B C ≠ 0 := hC.ne'
  have hcC : coef C A B Y ≤ 0 := by
    rw [coef_third hCne]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hY) (by exact_mod_cast hC.le)
  have hcD : 0 ≤ coef D B A Y := by
    rw [coef_third (by rw [side_swap]; exact neg_ne_zero.2 hD.ne), side_swap A B Y, side_swap A B D]
    push_cast
    rw [neg_div_neg_eq]
    exact div_nonneg_of_nonpos (by exact_mod_cast hY) (by exact_mod_cast hD.le)
  -- φ at the four vertices
  have wa : mink w a = 0 := by rw [hmw]; linarith [hF.mink_dev_a Y, hF'.mink_dev_b Y]
  have wb : mink w b = 0 := by rw [hmw]; linarith [hF.mink_dev_b Y, hF'.mink_dev_a Y]
  have wd : 0 ≤ mink w d := by
    have e1 := neg_mink_dev a b c A B C Y d
    have e2 := plucker_sq hF.hAB hF.hBC hF.hCA Y D
    have hda : -mink a d = (det2 A D : ℝ) ^ 2 := hF'.lbc
    have hdb : -mink b d = (det2 B D : ℝ) ^ 2 := by rw [mink_comm, hF'.lca, det2_sq_comm]
    have e3 := hF'.mink_dev_c Y
    rw [hmw]
    have : -mink u d = (det2 Y D : ℝ) ^ 2 + coef C A B Y * (X - (det2 C D : ℝ) ^ 2) := by
      rw [e1, hda, hdb, ← hX]; linarith
    rw [det2_sq_comm] at e3
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hcC (by linarith : X - (det2 C D : ℝ) ^ 2 ≤ 0)]
  have wc : 0 ≤ mink w c := by
    have e1 := neg_mink_dev b a d B A D Y c
    have e2 := plucker_sq hF'.hAB hF'.hBC hF'.hCA Y C
    have hcb : -mink b c = (det2 B C : ℝ) ^ 2 := hF.lbc
    have hca : -mink a c = (det2 A C : ℝ) ^ 2 := by rw [mink_comm, hF.lca, det2_sq_comm]
    have hcd : -mink d c = X := by rw [hX, mink_comm]
    have e3 := hF.mink_dev_c Y
    rw [hmw]
    have : -mink u' c = (det2 Y C : ℝ) ^ 2 + coef D B A Y * (X - (det2 D C : ℝ) ^ 2) := by
      rw [e1, hcb, hca, hcd]; linarith
    rw [det2_sq_comm] at e3
    rw [det2_sq_comm D C] at this
    nlinarith [mul_nonneg hcD (by linarith : 0 ≤ (det2 C D : ℝ) ^ 2 - X)]
  -- Cramer
  have hcr := cramer a b c d q w
  rw [wa, wb] at hcr
  have hperm : det4 a b q d = det4 b a d q := by simp only [det4_eq]; ring
  rw [hperm] at hcr
  have hφ : 0 ≤ mink w q := by
    by_contra h
    push Not at h
    have h1 : det4 a b c d * mink w q < 0 := mul_neg_of_pos_of_neg hpos h
    nlinarith [mul_nonneg hq' wc, mul_nonneg hq wd]
  rw [hmw] at hφ
  linarith

end IdealPrime
