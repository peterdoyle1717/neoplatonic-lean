import IdealPrime.Placed

/-!
# The development at real Farey points (IdealPrime step 3c, part 2)

The interior lemma follows the real Farey point of a vertex `y` lying in a face plane, which is not known to be
integral until the walk ends. Here the step-3a development `dev` is read at a real point `w ∈ ℝ²`: `devR` is the
same Lagrange interpolation, `devR_cast` recovers `dev`, and the interpolation identities hold verbatim
(`plucker_sqR`, `interpR`). A real development is a binary quadratic form, fixed by three values
(`devR_quad`). The side of a real point against a Farey edge is `sideR`; for a counterclockwise triangle the
three sides at a point obey the Plücker relation (`sideR_trichotomy`, `sideR_one_beyond`, `sideR_split`).
G1 spec `notes/g1-specs/2026-11-05-idealprime-cuspgon.md`, §1.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests Matrix

/-- A real point of the Farey plane. -/
abbrev Z2R := Fin 2 → ℝ

/-- The real determinant. -/
def detR (u w : Z2R) : ℝ := u 0 * w 1 - u 1 * w 0

/-- A Farey point as a real point. -/
def castR (W : Z2) : Z2R := fun i => (W i : ℝ)

/-- The coefficient of the vertex `A` of `(A, B, C)` in the development of the real point `w`. -/
noncomputable def coefR (A B C : Z2) (w : Z2R) : ℝ :=
  detR w (castR B) * detR w (castR C) / ((det2 A B : ℝ) * det2 A C)

/-- The development of the real point `w` into the face with vertices `a, b, c` at `A, B, C`. -/
noncomputable def devR (a b c : Fin 4 → ℝ) (A B C : Z2) (w : Z2R) : Fin 4 → ℝ :=
  coefR A B C w • a + coefR B C A w • b + coefR C A B w • c

/-- The real point `w` against the Farey edge `AB` (`side` at a real point). -/
def sideR (A B : Z2) (w : Z2R) : ℝ := detR (castR A) w * detR w (castR B) * det2 A B

theorem detR_cast (X Y : Z2) : detR (castR X) (castR Y) = det2 X Y := by
  simp [detR, castR, det2]

theorem detR_comm (u w : Z2R) : detR w u = -detR u w := by simp only [detR]; ring

theorem detR_self (u : Z2R) : detR u u = 0 := by simp only [detR]; ring

theorem detR_sq_comm (u w : Z2R) : detR u w ^ 2 = detR w u ^ 2 := by simp only [detR]; ring

theorem coefR_cast (A B C Y : Z2) : coefR A B C (castR Y) = coef A B C Y := by
  simp only [coefR, coef, detR_cast]

theorem devR_cast (a b c : Fin 4 → ℝ) (A B C Y : Z2) : devR a b c A B C (castR Y) = dev a b c A B C Y := by
  simp only [devR, dev, coefR_cast]

theorem sideR_cast (A B Y : Z2) : sideR A B (castR Y) = side A B Y := by
  simp only [sideR, side, detR_cast]; push_cast; ring

theorem neg_mink_devR (a b c : Fin 4 → ℝ) (A B C : Z2) (w : Z2R) (q : Fin 4 → ℝ) :
    -mink (devR a b c A B C w) q =
      coefR A B C w * -mink a q + coefR B C A w * -mink b q + coefR C A B w * -mink c q := by
  simp only [devR, mink, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The Farey interpolation identity at real points. -/
theorem plucker_sqR {A B C : Z2} (hAB : det2 A B ≠ 0) (hBC : det2 B C ≠ 0) (hCA : det2 C A ≠ 0)
    (u w : Z2R) :
    coefR A B C u * detR (castR A) w ^ 2 + coefR B C A u * detR (castR B) w ^ 2 +
      coefR C A B u * detR (castR C) w ^ 2 = detR u w ^ 2 := by
  have h1 : (A 0 : ℝ) * B 1 - A 1 * B 0 ≠ 0 := by rw [← det2_cast]; exact_mod_cast hAB
  have h2 : (B 0 : ℝ) * C 1 - B 1 * C 0 ≠ 0 := by rw [← det2_cast]; exact_mod_cast hBC
  have h3 : (C 0 : ℝ) * A 1 - C 1 * A 0 ≠ 0 := by rw [← det2_cast]; exact_mod_cast hCA
  have h1' : (B 0 : ℝ) * A 1 - B 1 * A 0 ≠ 0 := fun h => h1 (by linear_combination -h)
  have h2' : (C 0 : ℝ) * B 1 - C 1 * B 0 ≠ 0 := fun h => h2 (by linear_combination -h)
  have h3' : (A 0 : ℝ) * C 1 - A 1 * C 0 ≠ 0 := fun h => h3 (by linear_combination -h)
  simp only [coefR, detR, castR, det2_cast]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_add_div _ _ (mul_ne_zero h1 h3') (mul_ne_zero h2 h1'),
    div_add_div _ _ (mul_ne_zero (mul_ne_zero h1 h3') (mul_ne_zero h2 h1')) (mul_ne_zero h3 h2'),
    div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h3') (mul_ne_zero h2 h1')) (mul_ne_zero h3 h2'))]
  ring

/-- Interpolation at real points. -/
theorem interpR {a b c q : Fin 4 → ℝ} {A B C : Z2} (hAB : det2 A B ≠ 0) (hBC : det2 B C ≠ 0)
    (hCA : det2 C A ≠ 0) (u w : Z2R) (ha : -mink a q = detR (castR A) w ^ 2)
    (hb : -mink b q = detR (castR B) w ^ 2) (hc : -mink c q = detR (castR C) w ^ 2) :
    -mink (devR a b c A B C u) q = detR u w ^ 2 := by
  rw [neg_mink_devR, ha, hb, hc]; exact plucker_sqR hAB hBC hCA u w

namespace FaceData

variable {a b c : Fin 4 → ℝ} {A B C : Z2}

theorem mink_devR_a (h : FaceData a b c A B C) (u : Z2R) :
    -mink (devR a b c A B C u) a = detR (castR A) u ^ 2 := by
  rw [interpR h.hAB h.hBC h.hCA u (castR A) (by rw [h.na, detR_self]; simp)
    (by rw [detR_cast]; exact h.vb) (by rw [detR_cast]; exact h.vc), detR_sq_comm]

theorem mink_devR_b (h : FaceData a b c A B C) (u : Z2R) :
    -mink (devR a b c A B C u) b = detR (castR B) u ^ 2 := by
  have e : devR a b c A B C u = devR b c a B C A u := by simp only [devR]; abel
  rw [e]; exact h.rot.mink_devR_a u

theorem mink_devR_c (h : FaceData a b c A B C) (u : Z2R) :
    -mink (devR a b c A B C u) c = detR (castR C) u ^ 2 := by
  have e : devR a b c A B C u = devR c a b C A B u := by simp only [devR]; abel
  rw [e]; exact h.rot.rot.mink_devR_a u

/-- The real development is null. -/
theorem devR_null (h : FaceData a b c A B C) (u : Z2R) : mink (devR a b c A B C u) (devR a b c A B C u) = 0 := by
  have := interpR (q := devR a b c A B C u) h.hAB h.hBC h.hCA u u
    (by rw [mink_comm]; exact h.mink_devR_a u) (by rw [mink_comm]; exact h.mink_devR_b u)
    (by rw [mink_comm]; exact h.mink_devR_c u)
  rw [detR_self] at this; linarith

/-- The real development against an integer development. -/
theorem neg_mink_devR_dev (h : FaceData a b c A B C) (u : Z2R) (W : Z2) :
    -mink (devR a b c A B C u) (dev a b c A B C W) = detR u (castR W) ^ 2 := by
  apply interpR h.hAB h.hBC h.hCA u (castR W)
  · rw [mink_comm, h.mink_dev_a, detR_cast]
  · rw [mink_comm, h.mink_dev_b, detR_cast]
  · rw [mink_comm, h.mink_dev_c, detR_cast]

end FaceData

/-- The coefficient of the third vertex is the ratio of sides, at real points. -/
theorem coefR_third {A B C : Z2} (h : side A B C ≠ 0) (w : Z2R) :
    coefR C A B w = sideR A B w / side A B C := by
  have h' : (side A B C : ℝ) ≠ 0 := by exact_mod_cast h
  have hCA : (det2 C A : ℝ) ≠ 0 := by
    intro h0; apply h'; simp only [side, Int.cast_mul]
    rw [show (det2 A C : ℝ) = -det2 C A by simp only [det2_cast]; ring, h0]; ring
  have hCB : (det2 C B : ℝ) ≠ 0 := by
    intro h0; apply h'; simp only [side, Int.cast_mul, h0]; ring
  rw [coefR, eq_div_iff h', div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hCA hCB)]
  simp only [side, sideR, Int.cast_mul, det2_cast, detR, castR]; ring

/-- The unit points `(1, 0)`, `(0, 1)`, `(1, 1)`. -/
def uR0 : Z2R := ![1, 0]
def uR1 : Z2R := ![0, 1]
def uR01 : Z2R := ![1, 1]

/-- A real development is a binary quadratic form. -/
theorem devR_quad (a b c : Fin 4 → ℝ) (A B C : Z2) (w : Z2R) :
    devR a b c A B C w = (w 0 ^ 2) • devR a b c A B C uR0 + (w 1 ^ 2) • devR a b c A B C uR1 +
      (w 0 * w 1) • (devR a b c A B C uR01 - devR a b c A B C uR0 - devR a b c A B C uR1) := by
  funext i
  simp only [devR, coefR, detR, castR, uR0, uR1, uR01, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Two real developments agreeing at the three unit points agree everywhere. -/
theorem devR_determined {a b c a' b' c' : Fin 4 → ℝ} {A B C A' B' C' : Z2}
    (h0 : devR a b c A B C uR0 = devR a' b' c' A' B' C' uR0) (h1 : devR a b c A B C uR1 = devR a' b' c' A' B' C' uR1)
    (h01 : devR a b c A B C uR01 = devR a' b' c' A' B' C' uR01) (w : Z2R) :
    devR a b c A B C w = devR a' b' c' A' B' C' w := by
  rw [devR_quad, devR_quad a' b' c' A' B' C' w, h0, h1, h01]

theorem castR_e0 : castR ![1, 0] = uR0 := by funext i; fin_cases i <;> simp [castR, uR0]
theorem castR_e1 : castR ![0, 1] = uR1 := by funext i; fin_cases i <;> simp [castR, uR1]
theorem castR_e01 : castR ![1, 1] = uR01 := by funext i; fin_cases i <;> simp [castR, uR01]

/-- Agreement of the integer developments gives agreement of the real ones. -/
theorem devR_eq_of_dev_eq {a b c a' b' c' : Fin 4 → ℝ} {A B C A' B' C' : Z2}
    (h : ∀ W, dev a b c A B C W = dev a' b' c' A' B' C' W) (w : Z2R) :
    devR a b c A B C w = devR a' b' c' A' B' C' w := by
  apply devR_determined _ _ _ w
  · rw [← castR_e0, devR_cast, devR_cast, h]
  · rw [← castR_e1, devR_cast, devR_cast, h]
  · rw [← castR_e01, devR_cast, devR_cast, h]

/-! ## Sides at real points -/

theorem sideR_eq (A B : Z2) (w : Z2R) :
    sideR A B w = -(detR (castR A) w * detR (castR B) w) * det2 A B := by
  simp only [sideR, detR]; ring

/-- The Plücker relation among the three linear forms of a triangle. -/
theorem plucker_lin (A B C : Z2) (w : Z2R) :
    (det2 B C : ℝ) * detR (castR A) w + det2 C A * detR (castR B) w + det2 A B * detR (castR C) w = 0 := by
  simp only [detR, castR, det2_cast]; ring

theorem sideR_neg_left (A B : Z2) (w : Z2R) : sideR (-A) B w = sideR A B w := by
  simp only [sideR, detR, castR, det2_cast, Pi.neg_apply, Int.cast_neg]; ring

theorem sideR_neg_right (A B : Z2) (w : Z2R) : sideR A (-B) w = sideR A B w := by
  simp only [sideR, detR, castR, det2_cast, Pi.neg_apply, Int.cast_neg]; ring

theorem sideR_peq {A A' B B' : Z2} (hA : PEq A A') (hB : PEq B B') (w : Z2R) : sideR A B w = sideR A' B' w := by
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
    simp only [sideR_neg_left, sideR_neg_right]

theorem sideR_swap (A B : Z2) (w : Z2R) : sideR B A w = -sideR A B w := by
  simp only [sideR, detR, castR, det2_cast]; ring

section Triangle

variable {A B C : Z2} (h1 : 0 < det2 A B) (h2 : 0 < det2 B C) (h3 : 0 < det2 C A) (w : Z2R)
include h1 h2 h3

/-- Some linear form vanishes, or the point lies beyond some edge. -/
theorem sideR_trichotomy :
    detR (castR A) w = 0 ∨ detR (castR B) w = 0 ∨ detR (castR C) w = 0 ∨
      sideR A B w < 0 ∨ sideR B C w < 0 ∨ sideR C A w < 0 := by
  have r1 : (0 : ℝ) < det2 A B := by exact_mod_cast h1
  have r2 : (0 : ℝ) < det2 B C := by exact_mod_cast h2
  have r3 : (0 : ℝ) < det2 C A := by exact_mod_cast h3
  rw [sideR_eq, sideR_eq, sideR_eq]
  set x := detR (castR A) w; set y := detR (castR B) w; set z := detR (castR C) w
  by_contra hc
  simp only [not_or, not_lt] at hc
  obtain ⟨hx, hy, hz, s1, s2, s3⟩ := hc
  have q1 : x * y < 0 := lt_of_le_of_ne (by nlinarith) (mul_ne_zero hx hy)
  have q2 : y * z < 0 := lt_of_le_of_ne (by nlinarith) (mul_ne_zero hy hz)
  have q3 : z * x < 0 := lt_of_le_of_ne (by nlinarith) (mul_ne_zero hz hx)
  have e : (x * y) * (y * z) * (z * x) = (x * y * z) ^ 2 := by ring
  have : (x * y) * (y * z) * (z * x) < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg q1 q2) q3
  nlinarith [sq_nonneg (x * y * z)]

/-- Beyond one edge, a point is inside the other two. -/
theorem sideR_one_beyond (hw : sideR B C w < 0) : 0 < sideR A B w ∧ 0 < sideR C A w := by
  have p := plucker_lin A B C w
  have r1 : (0 : ℝ) < det2 A B := by exact_mod_cast h1
  have r2 : (0 : ℝ) < det2 B C := by exact_mod_cast h2
  have r3 : (0 : ℝ) < det2 C A := by exact_mod_cast h3
  rw [sideR_eq] at hw ⊢; rw [sideR_eq]
  set x := detR (castR A) w; set y := detR (castR B) w; set z := detR (castR C) w
  have hyz : 0 < y * z := by nlinarith
  have uR1 : (det2 B C : ℝ) * (x * y) = -((det2 C A : ℝ) * y ^ 2 + det2 A B * (y * z)) := by
    linear_combination y * p
  have e2 : (det2 B C : ℝ) * (z * x) = -((det2 C A : ℝ) * (y * z) + det2 A B * z ^ 2) := by
    linear_combination z * p
  have hxy : x * y < 0 := by
    by_contra h; push Not at h; nlinarith [sq_nonneg y, mul_nonneg r2.le h]
  have hzx : z * x < 0 := by
    by_contra h; push Not at h; nlinarith [sq_nonneg z, mul_nonneg r2.le h]
  constructor <;> nlinarith

/-- Inside one edge, a point is at the opposite vertex or beyond one of the other two edges. -/
theorem sideR_split (hw : 0 < sideR A B w) :
    detR (castR C) w = 0 ∨ sideR B C w < 0 ∨ sideR C A w < 0 := by
  have r1 : (0 : ℝ) < det2 A B := by exact_mod_cast h1
  have r2 : (0 : ℝ) < det2 B C := by exact_mod_cast h2
  have r3 : (0 : ℝ) < det2 C A := by exact_mod_cast h3
  rw [sideR_eq] at hw ⊢; rw [sideR_eq]
  set x := detR (castR A) w; set y := detR (castR B) w; set z := detR (castR C) w
  have hxy : x * y < 0 := by nlinarith
  rcases eq_or_ne z 0 with hz | hz
  · exact Or.inl hz
  right
  have hz2 : 0 < z ^ 2 := by positivity
  have e : (y * z) * (z * x) = z ^ 2 * (x * y) := by ring
  have hp : (y * z) * (z * x) < 0 := by rw [e]; exact mul_neg_of_pos_of_neg hz2 hxy
  by_contra hc
  simp only [not_or, not_lt] at hc
  have a1 : y * z ≤ 0 := by nlinarith
  have a2 : z * x ≤ 0 := by nlinarith
  nlinarith [mul_nonneg_of_nonpos_of_nonpos a1 a2]

end Triangle

end IdealPrime
