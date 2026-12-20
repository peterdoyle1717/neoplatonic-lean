import FixedSep.Contraction

/-!
# Lemma P, part 1: the triangular lattice, product-length and chord angles, the linear row

Blueprint node E2 (G1 spec `notes/g1-specs/2026-10-17-fixedsep-discrete-exp.md`, revised after the
G1 audit of 2026-10-17 15:31): the definitions and items 1–6 and 10 of the spec.

* the lattice `ℤ × ℤ ∋ (m, n) ↦ m + n ω`, `ω = e^{iπ/3}`; its up faces `z, z+1, z+ω` and down faces
  `z+1, z+1+ω, z+ω`; the six (face, corner) pairs of a vertex star (`latStar`);
* `rowAngle q F j`: the angle at corner `j` for the product lengths `exp (q a + q b)` (the same
  formula as `Net.angle`); `chordAngle P F j`: the angle of the triangle `P x, P y, P z`;
* the linear row `rowX A B (m, n) = (m Re A + n Re B)/2` (the proof's `q_P`) and the development
  `devX A B (m, n) = exp (m A + n B)` (the proof's `P`); the modulus condition `ModulusEq A B`
  (`|sinh (A/2)| = |sinh (B/2)| = |sinh ((B − A)/2)|`);
* (1) `sinhSq_eq`, `norm_exp_sub_exp_sq`; (2) lattice facts; (3) flatness of the linear row
  (`latExcess_rowX_eq_zero`, from strict shapes; `latExcess_rowX_eq_zero_of_abs_le`); (4)
  periodicity; (5) edges and `chordAngle_devX_eq_rowAngle`; (6) the slope; (10) exact flatness of
  every chord star (`chordExcess_eq_zero`).

Every face is a translate of `upFace 0 0` or `downFace 0 0`; a linear row scales the three product
sides of a translate by a common factor and an exponential multiplies its corners by a common
factor, so both angles are translation invariant (`rowAngle_rowX_transFace`,
`chordAngle_devX_transFace`).
-/

set_option autoImplicit false

namespace FixedSep

noncomputable section

open Complex

open scoped Real

/-! ## The lattice -/

/-- `ω = e^{iπ/3}`. -/
def ω : ℂ := ⟨1 / 2, √3 / 2⟩

@[simp] theorem ω_re : ω.re = 1 / 2 := rfl

@[simp] theorem ω_im : ω.im = √3 / 2 := rfl

theorem sqrt3_mul_self : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem sqrt3_pos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)

theorem ω_sq : ω ^ 2 = ω - 1 := by
  apply Complex.ext
  · simp only [sq, Complex.mul_re, ω_re, ω_im, Complex.sub_re, Complex.one_re]
    linear_combination (-1 / 4 : ℝ) * sqrt3_mul_self
  · simp only [sq, Complex.mul_im, ω_re, ω_im, Complex.sub_im, Complex.one_im]
    ring

theorem conj_ω : (starRingEnd ℂ) ω = 1 - ω := by
  apply Complex.ext
  · simp; norm_num
  · simp

theorem norm_ω : ‖ω‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply, ω_re, ω_im]
  rw [show 1 / 2 * (1 / 2 : ℝ) + √3 / 2 * (√3 / 2) = 1 by linear_combination (1 / 4 : ℝ) * sqrt3_mul_self]
  exact Real.sqrt_one

theorem norm_ω_sub_one : ‖ω - 1‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, ω_re, ω_im, Complex.one_re, Complex.one_im]
  rw [show (1 / 2 - 1) * (1 / 2 - 1 : ℝ) + (√3 / 2 - 0) * (√3 / 2 - 0) = 1 by
    linear_combination (1 / 4 : ℝ) * sqrt3_mul_self]
  exact Real.sqrt_one

/-- The lattice point `m + n ω`. -/
def latPt (m n : ℤ) : ℂ := m + n * ω

@[simp] theorem latPt_re (m n : ℤ) : (latPt m n).re = m + n / 2 := by
  simp [latPt]; ring

@[simp] theorem latPt_im (m n : ℤ) : (latPt m n).im = n * (√3 / 2) := by
  simp [latPt]

theorem norm_latPt_sq (m n : ℤ) : ‖latPt m n‖ ^ 2 = (m : ℝ) ^ 2 + m * n + n ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, latPt_re, latPt_im]
  linear_combination ((n : ℝ) ^ 2 / 4) * sqrt3_mul_self

/-! ## Corners, product-length angles, chord angles -/

/-- Corner `j` of a triple (the same if-chain as `Net.faceVertex`). -/
def corner {ι : Type*} (f : ι × ι × ι) (j : Fin 3) : ι :=
  if j = 0 then f.1 else if j = 1 then f.2.1 else f.2.2

@[simp] theorem corner_zero {ι : Type*} (f : ι × ι × ι) : corner f 0 = f.1 := rfl

@[simp] theorem corner_one {ι : Type*} (f : ι × ι × ι) : corner f 1 = f.2.1 := rfl

@[simp] theorem corner_two {ι : Type*} (f : ι × ι × ι) : corner f 2 = f.2.2 := rfl

/-- The angle at corner `j` for the product lengths `exp (q a + q b)`: `Net.angle` for any vertex
type. -/
def rowAngle {ι : Type*} (q : ι → ℝ) (f : ι × ι × ι) (j : Fin 3) : ℝ :=
  triAngle (Real.exp (q (corner f (j + 1)) + q (corner f (j + 2))))
    (Real.exp (q (corner f (j + 2)) + q (corner f j)))
    (Real.exp (q (corner f j) + q (corner f (j + 1))))

theorem _root_.Net.angle_eq_rowAngle (N : Net) (q : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V)
    (j : Fin 3) : N.angle q f j = rowAngle q f j := rfl

/-- The unsigned angle at corner `j` of the triangle `P x, P y, P z` (law of cosines). -/
def chordAngle {ι : Type*} (P : ι → ℂ) (f : ι × ι × ι) (j : Fin 3) : ℝ :=
  triAngle ‖P (corner f (j + 1)) - P (corner f (j + 2))‖ ‖P (corner f (j + 2)) - P (corner f j)‖
    ‖P (corner f j) - P (corner f (j + 1))‖

/-- The three angles of a face with strict product sides sum to `π`. -/
theorem rowAngle_sum {ι : Type*} (q : ι → ℝ) (f : ι × ι × ι)
    (h : TriStrict (Real.exp (q f.2.1 + q f.2.2)) (Real.exp (q f.2.2 + q f.1))
      (Real.exp (q f.1 + q f.2.1))) :
    rowAngle q f 0 + rowAngle q f 1 + rowAngle q f 2 = π := by
  have := triAngle_add_add h
  simp only [rowAngle, corner] at this ⊢
  simpa using this

/-- The three angles of a triangle with strict chord sides sum to `π`. -/
theorem chordAngle_sum {ι : Type*} (P : ι → ℂ) (f : ι × ι × ι)
    (h : TriStrict ‖P f.2.1 - P f.2.2‖ ‖P f.2.2 - P f.1‖ ‖P f.1 - P f.2.1‖) :
    chordAngle P f 0 + chordAngle P f 1 + chordAngle P f 2 = π := by
  have := triAngle_add_add h
  simp only [chordAngle, corner] at this ⊢
  simpa using this

/-! ## Lattice faces and stars -/

/-- A face of the triangular lattice, as its three corners. -/
abbrev LatFace := (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)

/-- The up face `z, z + 1, z + ω` at `z = p + r ω`. -/
def upFace (p r : ℤ) : LatFace := ((p, r), (p + 1, r), (p, r + 1))

/-- The down face `z + 1, z + 1 + ω, z + ω` at `z = p + r ω`. -/
def downFace (p r : ℤ) : LatFace := ((p + 1, r), (p + 1, r + 1), (p, r + 1))

def IsLatFace (F : LatFace) : Prop := ∃ p r : ℤ, F = upFace p r ∨ F = downFace p r

/-- The face `F` translated by `t`. -/
def transFace (F : LatFace) (t : ℤ × ℤ) : LatFace := (F.1 + t, F.2.1 + t, F.2.2 + t)

theorem corner_transFace (F : LatFace) (t : ℤ × ℤ) (j : Fin 3) :
    corner (transFace F t) j = corner F j + t := by
  fin_cases j <;> rfl

theorem upFace_eq_trans (p r : ℤ) : upFace p r = transFace (upFace 0 0) (p, r) := by
  simp [upFace, transFace, add_comm]

theorem downFace_eq_trans (p r : ℤ) : downFace p r = transFace (downFace 0 0) (p, r) := by
  simp [downFace, transFace, add_comm]

/-- The six (face, corner) pairs at the vertex `v = (m, n)`. -/
def latStar (v : ℤ × ℤ) : List (LatFace × Fin 3) :=
  [(upFace v.1 v.2, 0), (upFace (v.1 - 1) v.2, 1), (upFace v.1 (v.2 - 1), 2),
    (downFace (v.1 - 1) v.2, 0), (downFace (v.1 - 1) (v.2 - 1), 1), (downFace v.1 (v.2 - 1), 2)]

/-- Every (face, corner) pair of the lattice is in the star of its corner. -/
theorem mem_latStar {F : LatFace} (hF : IsLatFace F) (j : Fin 3) : (F, j) ∈ latStar (corner F j) := by
  obtain ⟨p, r, rfl | rfl⟩ := hF <;> fin_cases j <;> simp [latStar, upFace, downFace]

/-- The sum of an angle function over the star of `v`. -/
def starSum (ang : LatFace → Fin 3 → ℝ) (v : ℤ × ℤ) : ℝ :=
  ((latStar v).map fun p => ang p.1 p.2).sum

/-- The angle sum at `v` minus `2π` for the product lengths of `q` (the proof's `F`). -/
def latExcess (q : ℤ × ℤ → ℝ) (v : ℤ × ℤ) : ℝ := starSum (rowAngle q) v - 2 * π

/-- The chord-angle sum at `v` minus `2π`. -/
def chordExcess (P : ℤ × ℤ → ℂ) (v : ℤ × ℤ) : ℝ := starSum (chordAngle P) v - 2 * π

theorem corner_latStar (v : ℤ × ℤ) : ∀ p ∈ latStar v, corner p.1 p.2 = v := by
  intro p hp
  simp only [latStar, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [upFace, downFace]

theorem starSum_eq (ang : LatFace → Fin 3 → ℝ) (v : ℤ × ℤ) :
    starSum ang v = ang (upFace v.1 v.2) 0 + ang (upFace (v.1 - 1) v.2) 1 +
      ang (upFace v.1 (v.2 - 1)) 2 + (ang (downFace (v.1 - 1) v.2) 0 +
      ang (downFace (v.1 - 1) (v.2 - 1)) 1 + ang (downFace v.1 (v.2 - 1)) 2) := by
  simp [starSum, latStar]
  ring

/-- For a translation-invariant angle function, every star collects the three angles of the up
face and of the down face at the origin. -/
theorem starSum_of_trans (ang : LatFace → Fin 3 → ℝ)
    (hang : ∀ F t j, ang (transFace F t) j = ang F j) (v : ℤ × ℤ) :
    starSum ang v = (ang (upFace 0 0) 0 + ang (upFace 0 0) 1 + ang (upFace 0 0) 2) +
      (ang (downFace 0 0) 0 + ang (downFace 0 0) 1 + ang (downFace 0 0) 2) := by
  have hu : ∀ p r j, ang (upFace p r) j = ang (upFace 0 0) j := fun p r j => by
    rw [upFace_eq_trans p r, hang]
  have hd : ∀ p r j, ang (downFace p r) j = ang (downFace 0 0) j := fun p r j => by
    rw [downFace_eq_trans p r, hang]
  rw [starSum_eq, hu v.1 v.2, hu (v.1 - 1) v.2, hu v.1 (v.2 - 1), hd (v.1 - 1) v.2,
    hd (v.1 - 1) (v.2 - 1), hd v.1 (v.2 - 1)]

/-! ## Scaling and translation -/

theorem TriStrict.smul {t a b c : ℝ} (ht : 0 < t) (h : TriStrict a b c) :
    TriStrict (t * a) (t * b) (t * c) := by
  obtain ⟨ha, hb, hc, h1, h2, h3⟩ := h
  refine ⟨mul_pos ht ha, mul_pos ht hb, mul_pos ht hc, ?_, ?_, ?_⟩ <;> nlinarith

theorem TriStrict.of_eq {a b c a' b' c' : ℝ} (h : TriStrict a b c) (ha : a = a') (hb : b = b')
    (hc : c = c') : TriStrict a' b' c' := by
  subst ha hb hc
  exact h

/-- Product-length angles of a row that is additive along `t` do not change under translation
by `t`. -/
theorem rowAngle_transFace_of_add (q : ℤ × ℤ → ℝ) (t : ℤ × ℤ) (hq : ∀ x, q (x + t) = q x + q t)
    (F : LatFace) (j : Fin 3) : rowAngle q (transFace F t) j = rowAngle q F j := by
  simp only [rowAngle, corner_transFace, hq]
  have e : ∀ x y : ℤ × ℤ, Real.exp (q x + q t + (q y + q t)) =
      Real.exp (2 * q t) * Real.exp (q x + q y) := by
    intro x y
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e, e, e, triAngle_smul (Real.exp_pos _)]

/-- Chord angles of a map that is multiplicative along `t` do not change under translation
by `t`. -/
theorem chordAngle_transFace_of_mul (P : ℤ × ℤ → ℂ) (t : ℤ × ℤ) (hP : ∀ x, P (x + t) = P x * P t)
    (hPt : P t ≠ 0) (F : LatFace) (j : Fin 3) :
    chordAngle P (transFace F t) j = chordAngle P F j := by
  simp only [chordAngle, corner_transFace, hP]
  have e : ∀ x y : ℤ × ℤ, ‖P x * P t - P y * P t‖ = ‖P t‖ * ‖P x - P y‖ := by
    intro x y
    rw [← sub_mul, norm_mul, mul_comm]
  rw [e, e, e, triAngle_smul (norm_pos_iff.2 hPt)]

/-- Chord angles equal product-length angles when every chord is `k` times the product length. -/
theorem chordAngle_eq_rowAngle_of_sides {ι : Type*} (P : ι → ℂ) (q : ι → ℝ) {k : ℝ} (hk : 0 < k)
    (f : ι × ι × ι) (h01 : ‖P f.1 - P f.2.1‖ = k * Real.exp (q f.1 + q f.2.1))
    (h12 : ‖P f.2.1 - P f.2.2‖ = k * Real.exp (q f.2.1 + q f.2.2))
    (h20 : ‖P f.2.2 - P f.1‖ = k * Real.exp (q f.2.2 + q f.1)) (j : Fin 3) :
    chordAngle P f j = rowAngle q f j := by
  fin_cases j
  · show triAngle ‖P f.2.1 - P f.2.2‖ ‖P f.2.2 - P f.1‖ ‖P f.1 - P f.2.1‖ =
      triAngle (Real.exp (q f.2.1 + q f.2.2)) (Real.exp (q f.2.2 + q f.1))
        (Real.exp (q f.1 + q f.2.1))
    rw [h01, h12, h20, triAngle_smul hk]
  · show triAngle ‖P f.2.2 - P f.1‖ ‖P f.1 - P f.2.1‖ ‖P f.2.1 - P f.2.2‖ =
      triAngle (Real.exp (q f.2.2 + q f.1)) (Real.exp (q f.1 + q f.2.1))
        (Real.exp (q f.2.1 + q f.2.2))
    rw [h01, h12, h20, triAngle_smul hk]
  · show triAngle ‖P f.1 - P f.2.1‖ ‖P f.2.1 - P f.2.2‖ ‖P f.2.2 - P f.1‖ =
      triAngle (Real.exp (q f.1 + q f.2.1)) (Real.exp (q f.2.1 + q f.2.2))
        (Real.exp (q f.2.2 + q f.1))
    rw [h01, h12, h20, triAngle_smul hk]

/-! ## The linear row and the exponential -/

/-- The linear row `q_P (m, n) = (m Re A + n Re B) / 2`. -/
def rowX (A B : ℂ) (v : ℤ × ℤ) : ℝ := (v.1 * A.re + v.2 * B.re) / 2

/-- The exponential `P (m, n) = exp (m A + n B)`. -/
def devX (A B : ℂ) (v : ℤ × ℤ) : ℂ := Complex.exp (v.1 * A + v.2 * B)

theorem rowX_eq_re (A B : ℂ) (v : ℤ × ℤ) : rowX A B v = ((v.1 : ℂ) * A + v.2 * B).re / 2 := by
  simp [rowX]

theorem rowX_add (A B : ℂ) (v w : ℤ × ℤ) : rowX A B (v + w) = rowX A B v + rowX A B w := by
  simp only [rowX, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

theorem devX_add (A B : ℂ) (v w : ℤ × ℤ) : devX A B (v + w) = devX A B v * devX A B w := by
  simp only [devX, Prod.fst_add, Prod.snd_add, Int.cast_add, ← Complex.exp_add]
  congr 1
  ring

theorem devX_ne_zero (A B : ℂ) (v : ℤ × ℤ) : devX A B v ≠ 0 := Complex.exp_ne_zero _

theorem norm_devX (A B : ℂ) (v : ℤ × ℤ) : ‖devX A B v‖ = Real.exp (2 * rowX A B v) := by
  rw [devX, Complex.norm_exp, rowX_eq_re]
  congr 1
  ring

theorem rowAngle_rowX_transFace (A B : ℂ) (F : LatFace) (t : ℤ × ℤ) (j : Fin 3) :
    rowAngle (rowX A B) (transFace F t) j = rowAngle (rowX A B) F j :=
  rowAngle_transFace_of_add _ t (fun x => rowX_add A B x t) F j

theorem chordAngle_devX_transFace (A B : ℂ) (F : LatFace) (t : ℤ × ℤ) (j : Fin 3) :
    chordAngle (devX A B) (transFace F t) j = chordAngle (devX A B) F j :=
  chordAngle_transFace_of_mul _ t (fun x => devX_add A B x t) (devX_ne_zero A B t) F j

/-! ## `sinhSq`, the modulus condition, the constants of Lemma P -/

/-- `|sinh w|²` in coordinates (`sinhSq_eq`). -/
def sinhSq (w : ℂ) : ℝ := Real.sinh w.re ^ 2 + Real.sin w.im ^ 2

/-- The modulus condition of Lemma P, `|sinh (A/2)| = |sinh (B/2)| = |sinh ((B − A)/2)|`, squared:
the edge directions `A`, `B`, `B − A` have the same chord factor `2 |sinh (·/2)|`, so every chord
side of `devX A B` is that factor times its product length (`norm_devX_sub`). -/
def ModulusEq (A B : ℂ) : Prop :=
  sinhSq (A / 2) = sinhSq (B / 2) ∧ sinhSq (B / 2) = sinhSq ((B - A) / 2)

/-- `ℓ = ‖c‖` for the lattice vector `c = mc + nc ω`. -/
def ellOf (mc nc : ℤ) : ℝ := ‖latPt mc nc‖

/-- `κ = 2π / ℓ`. -/
def kappaOf (mc nc : ℤ) : ℝ := 2 * π / ellOf mc nc

/-- The proof's `A_E = 2πiε / c` (and `B_E = ω A_E`). -/
def expE (mc nc : ℤ) (ε : ℝ) : ℂ := 2 * π * I * ε / latPt mc nc

/-- The real inner product of `g` and `z`. -/
def dotC (g z : ℂ) : ℝ := g.re * z.re + g.im * z.im

/-- The one-face net (the same net as `DiscreteTests.tri`). -/
abbrev triNet : Net := { V := 3, faces := [(0, 1, 2)] }

/-! ## Item 1: `sinhSq` and differences of exponentials -/

theorem sinh_re_im (w : ℂ) :
    Complex.sinh w = ((Real.sinh w.re * Real.cos w.im : ℝ) : ℂ) +
      ((Real.cosh w.re * Real.sin w.im : ℝ) : ℂ) * I := by
  conv_lhs => rw [← Complex.re_add_im w]
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
  push_cast
  ring

theorem sinhSq_eq (w : ℂ) : sinhSq w = ‖Complex.sinh w‖ ^ 2 := by
  rw [sinh_re_im, Complex.sq_norm, Complex.normSq_add_mul_I]
  unfold sinhSq
  have h1 := Real.cosh_sq w.re
  have h2 := Real.sin_sq_add_cos_sq w.im
  linear_combination (-(Real.sin w.im ^ 2)) * h1 + (-(Real.sinh w.re ^ 2)) * h2

theorem sinhSq_nonneg (w : ℂ) : 0 ≤ sinhSq w := by
  unfold sinhSq
  positivity

theorem sinhSq_neg (w : ℂ) : sinhSq (-w) = sinhSq w := by
  simp [sinhSq, Real.sinh_neg, Real.sin_neg]

theorem norm_exp_sub_exp_sq (X Y : ℂ) :
    ‖Complex.exp X - Complex.exp Y‖ ^ 2 = 4 * Real.exp (X.re + Y.re) * sinhSq ((X - Y) / 2) := by
  have h : Complex.exp X - Complex.exp Y =
      Complex.exp ((X + Y) / 2) * (2 * Complex.sinh ((X - Y) / 2)) := by
    rw [Complex.two_sinh, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> ring
  rw [h, norm_mul, norm_mul, Complex.norm_exp, mul_pow, mul_pow, ← sinhSq_eq]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2, ← Real.exp_nat_mul]
  have : ((X + Y) / 2).re * ((2 : ℕ) : ℝ) = X.re + Y.re := by
    simp [Complex.add_re]
  rw [mul_comm ((2 : ℕ) : ℝ), this]
  ring

/-! ## Item 2: lattice facts -/

theorem rowX_apply (A B : ℂ) (m n : ℤ) : rowX A B (m, n) = (m * A.re + n * B.re) / 2 := rfl

theorem devX_apply (A B : ℂ) (m n : ℤ) : devX A B (m, n) = Complex.exp (m * A + n * B) := rfl

/-! ## Item 3: flatness of the linear row -/

/-- The two shapes at the origin: up `(e^{a+b}, e^b, e^a)` and down `e^{a+b} (e^b, 1, e^a)`. -/
theorem latExcess_rowX_eq_zero (A B : ℂ)
    (hup : TriStrict (Real.exp (A.re / 2 + B.re / 2)) (Real.exp (B.re / 2)) (Real.exp (A.re / 2)))
    (hdown : TriStrict (Real.exp (B.re / 2)) 1 (Real.exp (A.re / 2))) (v : ℤ × ℤ) :
    latExcess (rowX A B) v = 0 := by
  rw [latExcess, starSum_of_trans _ (fun F t j => rowAngle_rowX_transFace A B F t j) v]
  have hu : rowAngle (rowX A B) (upFace 0 0) 0 + rowAngle (rowX A B) (upFace 0 0) 1 +
      rowAngle (rowX A B) (upFace 0 0) 2 = π := by
    apply rowAngle_sum
    refine hup.of_eq ?_ ?_ ?_ <;> congr 1 <;> simp only [upFace, rowX] <;> push_cast <;> ring
  have hd : rowAngle (rowX A B) (downFace 0 0) 0 + rowAngle (rowX A B) (downFace 0 0) 1 +
      rowAngle (rowX A B) (downFace 0 0) 2 = π := by
    apply rowAngle_sum
    refine (hdown.smul (Real.exp_pos (A.re / 2 + B.re / 2))).of_eq ?_ ?_ ?_ <;>
      (try rw [mul_one]) <;> (try rw [← Real.exp_add]) <;> congr 1 <;>
      simp only [downFace, rowX] <;> push_cast <;> ring
  linarith

theorem exp_mem_of_abs_le {a : ℝ} (ha : |a| ≤ 1 / 4) : 3 / 4 ≤ Real.exp a ∧ Real.exp a ≤ 4 / 3 := by
  have h1 := Real.add_one_le_exp a
  have h2 := Real.add_one_le_exp (-a)
  rw [abs_le] at ha
  have hpos := Real.exp_pos a
  have hm : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  constructor
  · linarith
  · nlinarith

/-- Both shapes are strict when `|a|, |b| ≤ 1/4`. -/
theorem triStrict_shapes {a b : ℝ} (ha : |a| ≤ 1 / 4) (hb : |b| ≤ 1 / 4) :
    TriStrict (Real.exp (a + b)) (Real.exp b) (Real.exp a) ∧
      TriStrict (Real.exp b) 1 (Real.exp a) := by
  obtain ⟨ha1, ha2⟩ := exp_mem_of_abs_le ha
  obtain ⟨hb1, hb2⟩ := exp_mem_of_abs_le hb
  rw [Real.exp_add]
  refine ⟨⟨by positivity, by positivity, by positivity, ?_, ?_, ?_⟩,
    ⟨by positivity, one_pos, by positivity, ?_, ?_, ?_⟩⟩ <;> nlinarith

theorem latExcess_rowX_eq_zero_of_abs_le (A B : ℂ) (hA : |A.re| ≤ 1 / 2) (hB : |B.re| ≤ 1 / 2)
    (v : ℤ × ℤ) : latExcess (rowX A B) v = 0 := by
  have ha : |A.re / 2| ≤ 1 / 4 := by rw [abs_div, abs_two]; linarith
  have hb : |B.re / 2| ≤ 1 / 4 := by rw [abs_div, abs_two]; linarith
  obtain ⟨hu, hd⟩ := triStrict_shapes ha hb
  exact latExcess_rowX_eq_zero A B hu hd v

/-! ## Item 4: periodicity -/

theorem rowX_add_period (A B : ℂ) {mc nc : ℤ} (h : ((mc : ℂ) * A + nc * B).re = 0)
    (v : ℤ × ℤ) : rowX A B (v + (mc, nc)) = rowX A B v := by
  rw [rowX_add, rowX_eq_re A B (mc, nc)]
  simp [h]

theorem devX_add_period (A B : ℂ) {mc nc : ℤ} (h : Complex.exp ((mc : ℂ) * A + nc * B) = 1)
    (v : ℤ × ℤ) : devX A B (v + (mc, nc)) = devX A B v := by
  rw [devX_add, devX_apply A B mc nc, h, mul_one]

theorem exp_eq_one_of_winding (A B : ℂ) {mc nc k : ℤ} (h : (mc : ℂ) * A + nc * B = 2 * π * I * k) :
    Complex.exp ((mc : ℂ) * A + nc * B) = 1 := by
  rw [h, Complex.exp_eq_one_iff]
  exact ⟨k, by ring⟩

/-! ## Item 5: edges and chord angles -/

/-- The chord of an edge: `‖P v − P w‖ = 2 √(sinhSq ((v − w)·(A, B)/2)) · exp (q_P v + q_P w)`. -/
theorem norm_devX_sub (A B : ℂ) (v w : ℤ × ℤ) :
    ‖devX A B v - devX A B w‖ =
      2 * √(sinhSq ((((v.1 - w.1 : ℤ) : ℂ) * A + ((v.2 - w.2 : ℤ) : ℂ) * B) / 2)) *
        Real.exp (rowX A B v + rowX A B w) := by
  have h := norm_exp_sub_exp_sq ((v.1 : ℂ) * A + v.2 * B) ((w.1 : ℂ) * A + w.2 * B)
  have hX : (v.1 : ℂ) * A + v.2 * B - ((w.1 : ℂ) * A + w.2 * B) =
      ((v.1 - w.1 : ℤ) : ℂ) * A + ((v.2 - w.2 : ℤ) : ℂ) * B := by
    push_cast
    ring
  have hR : ((v.1 : ℂ) * A + v.2 * B).re + ((w.1 : ℂ) * A + w.2 * B).re =
      2 * (rowX A B v + rowX A B w) := by
    rw [rowX_eq_re, rowX_eq_re]
    ring
  rw [hX, hR] at h
  have hS := sinhSq_nonneg ((((v.1 - w.1 : ℤ) : ℂ) * A + ((v.2 - w.2 : ℤ) : ℂ) * B) / 2)
  have he : Real.exp (2 * (rowX A B v + rowX A B w)) =
      Real.exp (rowX A B v + rowX A B w) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [he] at h
  have h2 : ‖devX A B v - devX A B w‖ ^ 2 =
      (2 * √(sinhSq ((((v.1 - w.1 : ℤ) : ℂ) * A + ((v.2 - w.2 : ℤ) : ℂ) * B) / 2)) *
        Real.exp (rowX A B v + rowX A B w)) ^ 2 := by
    rw [devX, devX, h, mul_pow, mul_pow, Real.sq_sqrt hS]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- The edge from `v` to `v + (1, 0)`. -/
theorem norm_devX_edge_one_zero (A B : ℂ) (v : ℤ × ℤ) :
    ‖devX A B (v + (1, 0)) - devX A B v‖ =
      2 * √(sinhSq (A / 2)) * Real.exp (rowX A B v + rowX A B (v + (1, 0))) := by
  rw [norm_devX_sub, add_comm (rowX A B v)]
  congr 4
  simp

/-- The edge from `v` to `v + (0, 1)`. -/
theorem norm_devX_edge_zero_one (A B : ℂ) (v : ℤ × ℤ) :
    ‖devX A B (v + (0, 1)) - devX A B v‖ =
      2 * √(sinhSq (B / 2)) * Real.exp (rowX A B v + rowX A B (v + (0, 1))) := by
  rw [norm_devX_sub, add_comm (rowX A B v)]
  congr 4
  simp

/-- The edge from `v + (1, 0)` to `v + (0, 1)`. -/
theorem norm_devX_edge_diag (A B : ℂ) (v : ℤ × ℤ) :
    ‖devX A B (v + (0, 1)) - devX A B (v + (1, 0))‖ =
      2 * √(sinhSq ((B - A) / 2)) * Real.exp (rowX A B (v + (1, 0)) + rowX A B (v + (0, 1))) := by
  rw [norm_devX_sub, add_comm (rowX A B (v + (1, 0)))]
  congr 4
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem sinhSq_eq_of_modulusEq {A B : ℂ} (hM : ModulusEq A B) {w : ℂ}
    (hw : w = A / 2 ∨ w = -(A / 2) ∨ w = B / 2 ∨ w = -(B / 2) ∨ w = (B - A) / 2 ∨
      w = -((B - A) / 2)) : sinhSq w = sinhSq (A / 2) := by
  obtain ⟨h1, h2⟩ := hM
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> (try rw [sinhSq_neg]) <;> linarith

/-- Under the modulus condition every lattice edge has chord `2 √(sinhSq (A/2))` times its
product length. -/
theorem norm_devX_sub_of_modulusEq {A B : ℂ} (hM : ModulusEq A B) (v w : ℤ × ℤ)
    (hvw : (v.1 - w.1, v.2 - w.2) = ((1 : ℤ), (0 : ℤ)) ∨ (v.1 - w.1, v.2 - w.2) = (-1, 0) ∨
      (v.1 - w.1, v.2 - w.2) = (0, 1) ∨ (v.1 - w.1, v.2 - w.2) = (0, -1) ∨
      (v.1 - w.1, v.2 - w.2) = (-1, 1) ∨ (v.1 - w.1, v.2 - w.2) = (1, -1)) :
    ‖devX A B v - devX A B w‖ = 2 * √(sinhSq (A / 2)) * Real.exp (rowX A B v + rowX A B w) := by
  rw [norm_devX_sub, sinhSq_eq_of_modulusEq hM]
  simp only [Prod.mk.injEq] at hvw
  rcases hvw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ?_
    rw [h1, h2]
    push_cast
    ring
  · refine Or.inr (Or.inl ?_)
    rw [h1, h2]
    push_cast
    ring
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [h1, h2]
    push_cast
    ring
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    rw [h1, h2]
    push_cast
    ring
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    rw [h1, h2]
    push_cast
    ring
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    rw [h1, h2]
    push_cast
    ring

/-- Item 5: under the modulus condition, with `sinhSq (A/2) > 0`, chord angles of the exponential
equal product-length angles of the linear row on every lattice face. -/
theorem chordAngle_devX_eq_rowAngle {A B : ℂ} (hM : ModulusEq A B) (hS : 0 < sinhSq (A / 2))
    {F : LatFace} (hF : IsLatFace F) (j : Fin 3) :
    chordAngle (devX A B) F j = rowAngle (rowX A B) F j := by
  have hk : 0 < 2 * √(sinhSq (A / 2)) := mul_pos two_pos (Real.sqrt_pos.2 hS)
  obtain ⟨p, r, rfl | rfl⟩ := hF
  · apply chordAngle_eq_rowAngle_of_sides _ _ hk <;> apply norm_devX_sub_of_modulusEq hM <;>
      simp [upFace]
  · apply chordAngle_eq_rowAngle_of_sides _ _ hk <;> apply norm_devX_sub_of_modulusEq hM <;>
      simp [downFace]

/-! ## Item 6: the slope of the linear row -/

/-- The slope `g` of the linear row: `rowX A B (m, n) = dotC g (latPt m n)`. -/
def slopeG (A B : ℂ) : ℂ := ⟨A.re / 2, (2 * B.re - A.re) / (2 * √3)⟩

theorem rowX_eq_dotC (A B : ℂ) (m n : ℤ) : rowX A B (m, n) = dotC (slopeG A B) (latPt m n) := by
  have h3 : √3 ≠ 0 := sqrt3_pos.ne'
  simp only [rowX_apply, dotC, slopeG, latPt_re, latPt_im]
  field_simp
  ring

theorem dotC_slopeG_eq_zero (A B : ℂ) {mc nc : ℤ} (h : ((mc : ℂ) * A + nc * B).re = 0) :
    dotC (slopeG A B) (latPt mc nc) = 0 := by
  rw [← rowX_eq_dotC, rowX_eq_re]
  simp [h]

theorem norm_slopeG_sub_le (A B A' B' : ℂ) :
    ‖slopeG A B - slopeG A' B'‖ ≤ ‖A - A'‖ + ‖B - B'‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have ha := Complex.abs_re_le_norm (A - A')
  have hb := Complex.abs_re_le_norm (B - B')
  simp only [Complex.sub_re] at ha hb
  have h3 : 1 ≤ √3 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have e1 : (slopeG A B - slopeG A' B').re = (A.re - A'.re) / 2 := by
    simp only [Complex.sub_re, slopeG]
    ring
  have e2 : (slopeG A B - slopeG A' B').im =
      (2 * (B.re - B'.re) - (A.re - A'.re)) / (2 * √3) := by
    simp only [Complex.sub_im, slopeG]
    ring
  rw [e1, e2, abs_div, abs_div, abs_two, abs_of_pos (by positivity : (0 : ℝ) < 2 * √3)]
  have h5 : |2 * (B.re - B'.re) - (A.re - A'.re)| ≤ 2 * |B.re - B'.re| + |A.re - A'.re| := by
    calc _ ≤ |2 * (B.re - B'.re)| + |A.re - A'.re| := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_two]
  have h4 : |2 * (B.re - B'.re) - (A.re - A'.re)| / (2 * √3) ≤
      |2 * (B.re - B'.re) - (A.re - A'.re)| / 2 :=
    div_le_div_of_nonneg_left (abs_nonneg _) two_pos (by linarith)
  linarith

theorem slopeG_omega_mul (AE : ℂ) : slopeG AE (ω * AE) = (starRingEnd ℂ) AE / 2 := by
  have h3 : √3 ≠ 0 := sqrt3_pos.ne'
  apply Complex.ext
  · simp [slopeG]
  · simp only [slopeG, Complex.mul_re, ω_re, ω_im, Complex.div_ofNat_im, Complex.conj_im]
    field_simp
    ring

theorem dotC_eq_re_conj_mul (g z : ℂ) : dotC g z = ((starRingEnd ℂ) g * z).re := by
  simp [dotC, Complex.mul_re]

theorem norm_expE {mc nc : ℤ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ‖expE mc nc ε‖ = kappaOf mc nc := by
  rw [expE, kappaOf, ellOf, norm_div]
  congr 1
  rcases hε with rfl | rfl <;> simp [abs_of_pos Real.pi_pos]

theorem norm_conj_expE_half {mc nc : ℤ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ‖(starRingEnd ℂ) (expE mc nc ε) / 2‖ = π / ellOf mc nc := by
  rw [norm_div, Complex.norm_conj, norm_expE hε, kappaOf]
  simp only [Complex.norm_ofNat]
  ring

theorem dotC_conj_expE_half {mc nc : ℤ} (hc : latPt mc nc ≠ 0) (ε : ℝ) :
    dotC ((starRingEnd ℂ) (expE mc nc ε) / 2) (latPt mc nc) = 0 := by
  rw [dotC_eq_re_conj_mul]
  have h : (starRingEnd ℂ) ((starRingEnd ℂ) (expE mc nc ε) / 2) * latPt mc nc =
      π * I * ε := by
    rw [map_div₀, Complex.conj_conj, map_ofNat, expE]
    field_simp
  rw [h]
  simp

/-! ## Item 10: exact flatness of chord stars -/

/-- Item 10: if the two chord shapes at the origin are strict, every chord star of the
exponential sums to `2π`. -/
theorem chordExcess_eq_zero (A B : ℂ)
    (hup : TriStrict ‖Complex.exp A - Complex.exp B‖ ‖Complex.exp B - 1‖ ‖1 - Complex.exp A‖)
    (hdown : TriStrict ‖Complex.exp (A + B) - Complex.exp B‖ ‖Complex.exp B - Complex.exp A‖
      ‖Complex.exp A - Complex.exp (A + B)‖) (v : ℤ × ℤ) : chordExcess (devX A B) v = 0 := by
  rw [chordExcess, starSum_of_trans _ (fun F t j => chordAngle_devX_transFace A B F t j) v]
  have hu : chordAngle (devX A B) (upFace 0 0) 0 + chordAngle (devX A B) (upFace 0 0) 1 +
      chordAngle (devX A B) (upFace 0 0) 2 = π := by
    apply chordAngle_sum
    refine hup.of_eq ?_ ?_ ?_ <;> simp [upFace, devX]
  have hd : chordAngle (devX A B) (downFace 0 0) 0 + chordAngle (devX A B) (downFace 0 0) 1 +
      chordAngle (devX A B) (downFace 0 0) 2 = π := by
    apply chordAngle_sum
    refine hdown.of_eq ?_ ?_ ?_ <;> simp [downFace, devX]
  linarith

/-! ## The one-face transfer to `triNet` -/

/-- A product-length angle is an angle of the one-face net with the corner values of the row. -/
theorem rowAngle_eq_triNet {ι : Type*} (q : ι → ℝ) (F : ι × ι × ι) (j : Fin 3) :
    rowAngle q F j = triNet.angle (fun i => q (corner F i)) (0, 1, 2) j := by
  fin_cases j <;> rfl

/-- The side opposite corner `i` of the chord triangle. -/
def chordSide {ι : Type*} (P : ι → ℂ) (f : ι × ι × ι) (i : Fin 3) : ℝ :=
  ‖P (corner f (i + 1)) - P (corner f (i + 2))‖

theorem chordAngle_eq_side {ι : Type*} (P : ι → ℂ) (f : ι × ι × ι) (j : Fin 3) :
    chordAngle P f j = triAngle (chordSide P f j) (chordSide P f (j + 1)) (chordSide P f (j + 2)) := by
  simp only [chordAngle, chordSide, fin3_add_one_add_one, fin3_add_one_add_two,
    fin3_add_two_add_one, fin3_add_two_add_two]

/-- The log-side row of a triangle with sides `s i` (opposite corner `i`). -/
def logRow (s : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (Real.log (s (i + 1)) + Real.log (s (i + 2)) - Real.log (s i)) / 2

theorem exp_logRow (s : Fin 3 → ℝ) (hs : ∀ i, 0 < s i) (i : Fin 3) :
    Real.exp (logRow s (i + 1) + logRow s (i + 2)) = s i := by
  have : logRow s (i + 1) + logRow s (i + 2) = Real.log (s i) := by
    simp only [logRow, fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one,
      fin3_add_two_add_two]
    ring
  rw [this, Real.exp_log (hs i)]

/-- A triangle angle with positive sides is an angle of the one-face net with the log-side row. -/
theorem triAngle_eq_triNet (s : Fin 3 → ℝ) (hs : ∀ i, 0 < s i) (j : Fin 3) :
    triAngle (s j) (s (j + 1)) (s (j + 2)) = triNet.angle (logRow s) (0, 1, 2) j := by
  have e0 : Real.exp (logRow s 1 + logRow s 2) = s 0 := exp_logRow s hs 0
  have e1 : Real.exp (logRow s 2 + logRow s 0) = s 1 := exp_logRow s hs 1
  have e2 : Real.exp (logRow s 0 + logRow s 1) = s 2 := exp_logRow s hs 2
  fin_cases j
  · show triAngle (s 0) (s 1) (s 2) = triAngle (Real.exp (logRow s 1 + logRow s 2))
      (Real.exp (logRow s 2 + logRow s 0)) (Real.exp (logRow s 0 + logRow s 1))
    rw [e0, e1, e2]
  · show triAngle (s 1) (s 2) (s 0) = triAngle (Real.exp (logRow s 2 + logRow s 0))
      (Real.exp (logRow s 0 + logRow s 1)) (Real.exp (logRow s 1 + logRow s 2))
    rw [e0, e1, e2]
  · show triAngle (s 2) (s 0) (s 1) = triAngle (Real.exp (logRow s 0 + logRow s 1))
      (Real.exp (logRow s 1 + logRow s 2)) (Real.exp (logRow s 2 + logRow s 0))
    rw [e0, e1, e2]

theorem chordAngle_eq_triNet {ι : Type*} (P : ι → ℂ) (f : ι × ι × ι)
    (hs : ∀ i, 0 < chordSide P f i) (j : Fin 3) :
    chordAngle P f j = triNet.angle (logRow (chordSide P f)) (0, 1, 2) j := by
  rw [chordAngle_eq_side, triAngle_eq_triNet _ hs]

end

end FixedSep
