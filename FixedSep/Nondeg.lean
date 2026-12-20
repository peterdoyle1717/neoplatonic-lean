import FixedSep.Assembly
import FixedSep.Discrete
import FixedSep.DualCocycle
import FixedSep.Lift

/-!
# Strictly convex realizations are nondegenerate

`StrictNondegTarget`, by the argument of litany line 9 (the BPS cotan form), with every vertex in turn as the star
vertex. Put the first-order motion `W` in the gauge `W h = 0`. Dividing by `a v = −⟨R h, R v⟩` puts the other vertices
in the Euclidean plane `(R h)^⊥ / R h` (`frame`), a triangle for each face off `h`, positively oriented by strict
convexity; `u v = −⟨R h, W v⟩ / a v` is the first-order change of `log a v`, and it vanishes at `h` and its neighbours.
On an edge the plane motion has `Re (δz / z) = −(u a + u b) / 2`; on a triangle the imaginary parts pair with `u` to
give the triangle's cotan form, area times `|∇u|²` (`face_energy`), nonnegative for every triangle, with no Delaunay
condition. The pairing sums to 0 over the faces (`sum_faces_eq_zero`), each edge being crossed both ways, so `u` is
constant on every face off `h`, hence 0 (`hub_rigid`). So first-order `⟨R a, R b⟩` is unchanged for all pairs, and four
independent vectors then give the Lorentz motion (`nondegenerate_of_strictlyConvex`).
-/

namespace FixedSep.Nondeg

open FixedSep Matrix Net FixedSep.Tests FixedSep.DualCocycle
open Complex
open scoped ComplexConjugate

variable {N : Net}

/-! ## The form -/

theorem mink_comm (x y : Fin 4 → ℝ) : mink x y = mink y x := by simp only [mink]; ring

theorem mink_smul_right (c : ℝ) (x y : Fin 4 → ℝ) : mink x (c • y) = c * mink x y := by
  simp only [mink, Pi.smul_apply, smul_eq_mul]; ring

theorem mink_sub_right (x y y' : Fin 4 → ℝ) : mink x (y - y') = mink x y - mink x y' := by
  simp only [mink, Pi.sub_apply]; ring

/-- The matrix of products of two families of rows. -/
theorem gram_mat (r r' : Fin 4 → Fin 4 → ℝ) : (Matrix.of fun i j => mink (r i) (r' j)) =
    Matrix.of r * Matrix.diagonal ![1, 1, 1, -1] * (Matrix.of r')ᵀ := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, mink]
  simp
  ring

/-- The Gram determinant of two quadruples. -/
theorem gram_det (a b c d a' b' c' d' : Fin 4 → ℝ) :
    det4 a b c d * det4 a' b' c' d' =
      -det4 ![mink a a', mink a b', mink a c', mink a d'] ![mink b a', mink b b', mink b c', mink b d']
        ![mink c a', mink c b', mink c c', mink c d'] ![mink d a', mink d b', mink d c', mink d d'] := by
  have hE : (Matrix.diagonal ![(1 : ℝ), 1, 1, -1]).det = -1 := by simp [Matrix.det_diagonal, Fin.prod_univ_four]
  have hM := gram_mat ![a, b, c, d] ![a', b', c', d']
  have hG : Matrix.of ![![mink a a', mink a b', mink a c', mink a d'], ![mink b a', mink b b', mink b c', mink b d'],
      ![mink c a', mink c b', mink c c', mink c d'], ![mink d a', mink d b', mink d c', mink d d']] =
      Matrix.of fun i j => mink (![a, b, c, d] i) (![a', b', c', d'] j) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  unfold det4
  rw [hG, hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hE]
  ring

/-- Four vectors orthogonal to a null vector `n`, `n` among them, are dependent. -/
theorem det4_eq_zero_of_perp {n w y y' : Fin 4 → ℝ} (h0 : mink n n = 0) (h1 : mink n w = 0)
    (h2 : mink n y = 0) (h3 : mink n y' = 0) : det4 n w y y' = 0 := by
  have h := gram_det n w y y' n w y y'
  rw [h0, h1, h2, h3] at h
  have h4 : det4 n w y y' * det4 n w y y' = 0 := by
    rw [h]
    simp [det4_eq]
  exact mul_self_eq_zero.1 h4

/-- Cramer's rule, read through `⟨p, ·⟩`. -/
theorem cramer (a b c d w p : Fin 4 → ℝ) :
    det4 a b c d * mink p w = det4 w b c d * mink p a + det4 a w c d * mink p b + det4 a b w d * mink p c +
      det4 a b c w * mink p d := by
  simp only [det4_eq, mink]
  ring

/-! ## The plane of a null vector -/

/-- Three null vectors with products `−1`: `n` and the two neighbours giving coordinates on `n^⊥ / n`. -/
structure IsFrame (n m m' : Fin 4 → ℝ) : Prop where
  nn : mink n n = 0
  mm : mink m m = 0
  mm' : mink m' m' = 0
  nm : mink n m = -1
  nm' : mink n m' = -1
  mmp : mink m m' = -1

/-- Coordinates on `n^⊥ / n`, a Euclidean plane with `|·|²` twice the form there. -/
noncomputable def frame (n m m' y : Fin 4 → ℝ) : ℂ := ⟨mink m' y - mink m y, -det4 n m m' y⟩

theorem frame_sub (n m m' y y' : Fin 4 → ℝ) : frame n m m' (y - y') = frame n m m' y - frame n m m' y' := by
  apply Complex.ext
  · simp only [frame, mink, Pi.sub_apply, Complex.sub_re]; ring
  · simp only [frame, det4_eq, Pi.sub_apply, Complex.sub_im]; ring

theorem tau_mul_tau {n m m' y y' : Fin 4 → ℝ} (hF : IsFrame n m m') (hy : mink n y = 0) (hy' : mink n y' = 0) :
    det4 n m m' y * det4 n m m' y' =
      2 * mink y y' - (mink m' y - mink m y) * (mink m' y' - mink m y') := by
  have h := gram_det n m m' y n m m' y'
  rw [mink_comm m n, mink_comm m' n, mink_comm m' m, mink_comm y n, mink_comm y m, mink_comm y m', hF.nn, hF.mm,
    hF.mm', hF.nm, hF.nm', hF.mmp, hy, hy'] at h
  rw [h]
  simp [det4_eq]
  ring

theorem frame_re {n m m' y y' : Fin 4 → ℝ} (hF : IsFrame n m m') (hy : mink n y = 0) (hy' : mink n y' = 0) :
    (frame n m m' y).re * (frame n m m' y').re + (frame n m m' y).im * (frame n m m' y').im = 2 * mink y y' := by
  have := tau_mul_tau hF hy hy'
  simp only [frame]
  linear_combination this

theorem frame_normSq {n m m' y : Fin 4 → ℝ} (hF : IsFrame n m m') (hy : mink n y = 0) :
    normSq (frame n m m' y) = 2 * mink y y := by
  rw [normSq_apply]
  exact frame_re hF hy hy

theorem frame_ne_zero {n m m' y : Fin 4 → ℝ} (hF : IsFrame n m m') (hy : mink n y = 0) (hne : mink y y ≠ 0) :
    frame n m m' y ≠ 0 := by
  intro h0
  have := frame_normSq hF hy
  rw [h0, map_zero] at this
  exact hne (by linarith)

theorem frame_div_re {n m m' y y' : Fin 4 → ℝ} (hF : IsFrame n m m') (hy : mink n y = 0) (hy' : mink n y' = 0)
    (hne : mink y y ≠ 0) : (frame n m m' y' / frame n m m' y).re = mink y y' / mink y y := by
  have h1 := frame_re hF hy hy'
  rw [Complex.div_re, frame_normSq hF hy]
  field_simp
  linear_combination h1

/-- The orientation of three points of the plane is the determinant with `n`. -/
theorem frame_im {n m m' A B C : Fin 4 → ℝ} (hF : IsFrame n m m') (hA : mink n A = -1) (hB : mink n B = -1)
    (hC : mink n C = -1) :
    (frame n m m' (B - A)).re * (frame n m m' (C - A)).im - (frame n m m' (B - A)).im * (frame n m m' (C - A)).re =
      2 * det4 A B C n := by
  have hy : mink n (B - A) = 0 := by rw [mink_sub_right, hA, hB]; ring
  have hy' : mink n (C - A) = 0 := by rw [mink_sub_right, hA, hC]; ring
  have c1 := cramer n m m' (C - A) (B - A) m'
  have c2 := cramer n m m' (C - A) (B - A) m
  have e1 : det4 n (m - A) (B - A) (C - A) = 0 :=
    det4_eq_zero_of_perp hF.nn (by rw [mink_sub_right, hF.nm, hA]; ring) hy hy'
  have e2 : det4 n (m' - A) (B - A) (C - A) = 0 :=
    det4_eq_zero_of_perp hF.nn (by rw [mink_sub_right, hF.nm', hA]; ring) hy hy'
  have e3 : det4 n (m - A) (B - A) (C - A) = det4 n m (B - A) (C - A) - det4 A B C n * -1 := by
    simp only [det4_eq, Pi.sub_apply]; ring
  have e4 : det4 n (m' - A) (B - A) (C - A) = det4 n m' (B - A) (C - A) - det4 A B C n * -1 := by
    simp only [det4_eq, Pi.sub_apply]; ring
  have e5 : det4 n (B - A) m' (C - A) = -det4 n m' (B - A) (C - A) := by
    simp only [det4_eq]; ring
  rw [mink_comm m' n, hF.nm', mink_comm m' m, hF.mmp, hF.mm'] at c1
  rw [mink_comm m n, hF.nm, hF.mm, hF.mmp] at c2
  simp only [frame]
  rw [e5] at c1 c2
  linear_combination c2 - c1 - e1 - e2 + e3 + e4

/-! ## One triangle -/

/-- The cotan form: for a triangle with edges `p`, `q`, and first-order rates `w` of its edges with real parts
`−(u + u') / 2`, the imaginary parts pair with `u` to `|∇u|²` times the area, up to a constant. -/
theorem face_energy (p q wab wac wbc : ℂ) (ua ub uc : ℝ)
    (hab : wab.re = -(ua + ub) / 2) (hac : wac.re = -(ua + uc) / 2) (hbc : wbc.re = -(ub + uc) / 2)
    (h : wac * q - wab * p = wbc * (q - p)) :
    (p.re * q.im - p.im * q.re) * ((ub - ua) * wab.im + (uc - ub) * wbc.im + (ua - uc) * wac.im) =
      (((ub - ua) * q.re - (uc - ua) * p.re) ^ 2 + ((ub - ua) * q.im - (uc - ua) * p.im) ^ 2) / 2 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, hab, hac, hbc] at h1 h2
  linear_combination (-(ub - ua) * q.re + (uc - ua) * p.re) * h1 + (-(ub - ua) * q.im + (uc - ua) * p.im) * h2

/-! ## The hub -/

theorem mink_nonpos {x y : Fin 4 → ℝ} (hx : mink x x = 0) (hy : mink y y = 0) (hx3 : 0 < x 3) (hy3 : 0 < y 3) :
    mink x y ≤ 0 := by
  simp only [mink] at hx hy ⊢
  have hs : (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2 ≤ (x 3 * y 3) ^ 2 := by
    have e : (x 3 * y 3) ^ 2 - (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2 =
        (x 0 * y 1 - x 1 * y 0) ^ 2 + (x 0 * y 2 - x 2 * y 0) ^ 2 + (x 1 * y 2 - x 2 * y 1) ^ 2 := by
      linear_combination (-(y 0 * y 0 + y 1 * y 1 + y 2 * y 2)) * hx - (x 3 * x 3) * hy
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0), sq_nonneg (x 1 * y 2 - x 2 * y 1)]
  have := (abs_le_of_sq_le_sq' hs (by positivity)).2
  linarith

/-- `−⟨R h, R v⟩`. -/
noncomputable def aV (R : IdealRealization N) (h v : Fin N.V) : ℝ := -mink (R.vec h) (R.vec v)

/-- The first-order change of `log (aV R h v)`. -/
noncomputable def uV (R : IdealRealization N) (W : Fin N.V → Fin 4 → ℝ) (h v : Fin N.V) : ℝ :=
  -mink (R.vec h) (W v) / aV R h v

/-- The vertex `v` in the affine plane `⟨R h, ·⟩ = −1`. -/
noncomputable def xV (R : IdealRealization N) (h v : Fin N.V) : Fin 4 → ℝ := (aV R h v)⁻¹ • R.vec v

/-- Its first-order motion. -/
noncomputable def xW (R : IdealRealization N) (W : Fin N.V → Fin 4 → ℝ) (h v : Fin N.V) : Fin 4 → ℝ :=
  (aV R h v)⁻¹ • (W v - uV R W h v • R.vec v)

/-- The first-order rate of the edge from `a` to `b` in the plane. -/
noncomputable def wV (R : IdealRealization N) (W : Fin N.V → Fin 4 → ℝ) (h : Fin N.V) (m m' : Fin 4 → ℝ)
    (a b : Fin N.V) : ℂ :=
  (frame (R.vec h) m m' (xW R W h b) - frame (R.vec h) m m' (xW R W h a)) /
    (frame (R.vec h) m m' (xV R h b) - frame (R.vec h) m m' (xV R h a))

theorem wV_comm (R : IdealRealization N) (W : Fin N.V → Fin 4 → ℝ) (h : Fin N.V) (m m' : Fin 4 → ℝ) (a b : Fin N.V) :
    wV R W h m m' b a = wV R W h m m' a b := by
  unfold wV
  rw [← neg_sub (frame (R.vec h) m m' (xW R W h b)), ← neg_sub (frame (R.vec h) m m' (xV R h b)), neg_div_neg_eq]

theorem aV_pos (hN : N.ClosedOriented) {R : IdealRealization N} (hS : StrictlyConvex R) {h v : Fin N.V} (hv : v ≠ h) :
    0 < aV R h v := by
  have h1 := mink_nonpos (R.null h) (R.null v) (R.future h) (R.future v)
  have h2 := (convexRealization_of_strictlyConvex hN hS).1 h v (Ne.symm hv)
  unfold aV
  have := lt_of_le_of_ne h1 h2
  linarith

theorem mink_xV {R : IdealRealization N} {h v : Fin N.V} (ha : aV R h v ≠ 0) : mink (R.vec h) (xV R h v) = -1 := by
  unfold xV
  rw [mink_smul_right]
  have : mink (R.vec h) (R.vec v) = -aV R h v := by unfold aV; ring
  rw [this]
  field_simp

theorem mink_xW {R : IdealRealization N} {W : Fin N.V → Fin 4 → ℝ} {h v : Fin N.V} (ha : aV R h v ≠ 0) :
    mink (R.vec h) (xW R W h v) = 0 := by
  unfold xW uV
  rw [mink_smul_right, mink_sub_right, mink_smul_right]
  have : mink (R.vec h) (R.vec v) = -aV R h v := by unfold aV; ring
  rw [this]
  field_simp
  ring

/-- The two products on an edge. -/
theorem edge_forms {ya yb wa wb : Fin 4 → ℝ} (i j ua ub : ℝ) (haa : mink ya ya = 0) (hbb : mink yb yb = 0)
    (hab : mink ya yb = -1) (haw : mink ya wa = 0) (hbw : mink yb wb = 0) (hD : mink ya wb + mink wa yb = 0) :
    mink (j • yb - i • ya) (j • yb - i • ya) = 2 * (i * j) ∧
      mink (j • yb - i • ya) (j • (wb - ub • yb) - i • (wa - ua • ya)) = -(ua + ub) * (i * j) := by
  simp only [mink, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
  constructor
  · linear_combination j ^ 2 * hbb - 2 * i * j * hab + i ^ 2 * haa
  · linear_combination j ^ 2 * hbw - j ^ 2 * ub * hbb - i * j * hD + i * j * (ua + ub) * hab + i ^ 2 * haw
      - i ^ 2 * ua * haa

section Edge

variable {R : IdealRealization N} {W : Fin N.V → Fin 4 → ℝ} {h : Fin N.V} {m m' : Fin 4 → ℝ}

/-- On an edge off the hub: the edge is not 0 in the plane, and its rate has real part `−(u a + u b) / 2`. -/
theorem wV_edge (hF : IsFrame (R.vec h) m m') (hW : W ∈ DecoratedKernel R) {a b : Fin N.V} (hab : N.graph.Adj a b)
    (ha : 0 < aV R h a) (hb : 0 < aV R h b) :
    frame (R.vec h) m m' (xV R h b) - frame (R.vec h) m m' (xV R h a) ≠ 0 ∧
      (wV R W h m m' a b).re = -(uV R W h a + uV R W h b) / 2 := by
  have hy : mink (R.vec h) (xV R h b - xV R h a) = 0 := by
    rw [mink_sub_right, mink_xV ha.ne', mink_xV hb.ne']; ring
  have hy' : mink (R.vec h) (xW R W h b - xW R W h a) = 0 := by
    rw [mink_sub_right, mink_xW ha.ne', mink_xW hb.ne']; ring
  obtain ⟨h1, h2⟩ := edge_forms (aV R h a)⁻¹ (aV R h b)⁻¹ (uV R W h a) (uV R W h b) (R.null a) (R.null b)
    (R.equilateral a b hab) (hW.1 a) (hW.1 b) (hW.2 a b hab)
  have h1' : mink (xV R h b - xV R h a) (xV R h b - xV R h a) = 2 * ((aV R h a)⁻¹ * (aV R h b)⁻¹) := h1
  have h2' : mink (xV R h b - xV R h a) (xW R W h b - xW R W h a) =
      -(uV R W h a + uV R W h b) * ((aV R h a)⁻¹ * (aV R h b)⁻¹) := h2
  have hij : (aV R h a)⁻¹ * (aV R h b)⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero ha.ne') (inv_ne_zero hb.ne')
  have hne : mink (xV R h b - xV R h a) (xV R h b - xV R h a) ≠ 0 := by
    rw [h1']; exact mul_ne_zero two_ne_zero hij
  refine ⟨?_, ?_⟩
  · rw [← frame_sub]; exact frame_ne_zero hF hy hne
  · unfold wV
    rw [← frame_sub, ← frame_sub, frame_div_re hF hy hy' hne, h1', h2']
    field_simp

/-- The pairing of `u` with the rates around a face off the hub, times the face's positive area, is a sum of squares. -/
theorem face_form (hN : N.ClosedOriented) (hS : StrictlyConvex R) (hF : IsFrame (R.vec h) m m')
    (hW : W ∈ DecoratedKernel R) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hoff : OffFace f h)
    (hab : N.graph.Adj f.1 f.2.1) (hbc : N.graph.Adj f.2.1 f.2.2) (hca : N.graph.Adj f.2.2 f.1) :
    ∃ P : ℝ, 0 < P ∧ ∃ p q : ℂ, p.re * q.im - p.im * q.re = P ∧
      P * ((uV R W h f.2.1 - uV R W h f.1) * (wV R W h m m' f.1 f.2.1).im +
          (uV R W h f.2.2 - uV R W h f.2.1) * (wV R W h m m' f.2.1 f.2.2).im +
          (uV R W h f.1 - uV R W h f.2.2) * (wV R W h m m' f.2.2 f.1).im) =
        (((uV R W h f.2.1 - uV R W h f.1) * q.re - (uV R W h f.2.2 - uV R W h f.1) * p.re) ^ 2 +
          ((uV R W h f.2.1 - uV R W h f.1) * q.im - (uV R W h f.2.2 - uV R W h f.1) * p.im) ^ 2) / 2 := by
  obtain ⟨o1, o2, o3⟩ := hoff
  have ha := aV_pos hN hS (Ne.symm o1)
  have hb := aV_pos hN hS (Ne.symm o2)
  have hc := aV_pos hN hS (Ne.symm o3)
  obtain ⟨n1, r1⟩ := wV_edge (W := W) hF hW hab ha hb
  obtain ⟨n2, r2⟩ := wV_edge (W := W) hF hW hbc hb hc
  obtain ⟨n3, r3⟩ := wV_edge (W := W) hF hW hca.symm ha hc
  have hdet : 0 < det4 (xV R h f.1) (xV R h f.2.1) (xV R h f.2.2) (R.vec h) := by
    have e : det4 (xV R h f.1) (xV R h f.2.1) (xV R h f.2.2) (R.vec h) =
        (aV R h f.1)⁻¹ * (aV R h f.2.1)⁻¹ * (aV R h f.2.2)⁻¹ * faceDet R f h := by
      simp only [xV, faceDet, det4_eq, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    have := hS f hf h ⟨o1, o2, o3⟩
    positivity
  have him := frame_im hF (mink_xV ha.ne') (mink_xV hb.ne') (mink_xV hc.ne')
  refine ⟨_, by linarith [hdet], frame (R.vec h) m m' (xV R h f.2.1 - xV R h f.1),
    frame (R.vec h) m m' (xV R h f.2.2 - xV R h f.1), him, ?_⟩
  rw [← him, wV_comm R W h m m' f.1 f.2.2]
  refine face_energy _ _ _ _ _ _ _ _ r1 r3 r2 ?_
  rw [frame_sub, frame_sub]
  unfold wV
  rw [div_mul_cancel₀ _ n3, div_mul_cancel₀ _ n1]
  have : frame (R.vec h) m m' (xV R h f.2.2) - frame (R.vec h) m m' (xV R h f.1) -
      (frame (R.vec h) m m' (xV R h f.2.1) - frame (R.vec h) m m' (xV R h f.1)) =
      frame (R.vec h) m m' (xV R h f.2.2) - frame (R.vec h) m m' (xV R h f.2.1) := by ring
  rw [this, div_mul_cancel₀ _ n2]
  ring

end Edge

/-! ## Every vertex as the hub -/

theorem adj_of_dedge (hN : N.ClosedOriented) {x y : Fin N.V} (h : (x, y) ∈ N.dedges) : N.graph.Adj x y :=
  (graph_adj_iff_adjB N x y).2 ⟨fst_ne_snd_of_mem_dedges hN h, (adjB_of_dedge h).1⟩

theorem face_adj (hN : N.ClosedOriented) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    N.graph.Adj f.1 f.2.1 ∧ N.graph.Adj f.2.1 f.2.2 ∧ N.graph.Adj f.2.2 f.1 := by
  refine ⟨adj_of_dedge hN ?_, adj_of_dedge hN ?_, adj_of_dedge hN ?_⟩ <;>
    exact List.mem_flatMap.2 ⟨f, hf, by simp⟩

theorem exists_frame (hN : N.ClosedOriented) (R : IdealRealization N) (h : Fin N.V) :
    ∃ g g', N.graph.Adj h g ∧ IsFrame (R.vec h) (R.vec g) (R.vec g') := by
  obtain ⟨f, hf, hv⟩ := exists_face_of_closedOriented hN h
  obtain ⟨a1, a2, a3⟩ := face_adj hN hf
  have key : ∀ {a b c : Fin N.V}, N.graph.Adj a b → N.graph.Adj b c → N.graph.Adj c a →
      IsFrame (R.vec a) (R.vec b) (R.vec c) := fun hab hbc hca =>
    ⟨R.null _, R.null _, R.null _, R.equilateral _ _ hab, R.equilateral _ _ hca.symm, R.equilateral _ _ hbc⟩
  rcases hv with e | e | e <;> rw [e]
  · exact ⟨_, _, a1, key a1 a2 a3⟩
  · exact ⟨_, _, a2, key a2 a3 a1⟩
  · exact ⟨_, _, a3, key a3 a1 a2⟩

/-- In the gauge `W h = 0`: the first-order change of every `⟨R h, R v⟩` vanishes. -/
theorem hub_gauged (hN : N.ClosedOriented) (hC : N.connectedB = true) {R : IdealRealization N} (hS : StrictlyConvex R)
    {W : Fin N.V → Fin 4 → ℝ} (hW : W ∈ DecoratedKernel R) {h : Fin N.V} (hh : W h = 0) (v : Fin N.V) :
    mink (R.vec h) (W v) = 0 := by
  obtain ⟨g, g', -, hF⟩ := exists_frame hN R h
  have h00 : ∀ y, mink y (0 : Fin 4 → ℝ) = 0 := fun y => by simp [mink]
  have u0 : uV R W h h = 0 := by simp [uV, hh, h00]
  have u1 : ∀ y, N.graph.Adj h y → uV R W h y = 0 := by
    intro y hy
    have := hW.2 h y hy
    rw [hh, mink_comm 0, h00, add_zero] at this
    simp [uV, this]
  have hcorner : ∀ f ∈ N.faces, ¬OffFace f h →
      uV R W h f.1 = 0 ∧ uV R W h f.2.1 = 0 ∧ uV R W h f.2.2 = 0 := by
    intro f hf hn
    obtain ⟨a1, a2, a3⟩ := face_adj hN hf
    have hn' : h = f.1 ∨ h = f.2.1 ∨ h = f.2.2 := by
      unfold OffFace at hn
      tauto
    rcases hn' with e | e | e
    · exact ⟨e ▸ u0, u1 _ (e ▸ a1), u1 _ (e ▸ a3.symm)⟩
    · exact ⟨u1 _ (e ▸ a1.symm), e ▸ u0, u1 _ (e ▸ a2)⟩
    · exact ⟨u1 _ (e ▸ a3), u1 _ (e ▸ a2.symm), e ▸ u0⟩
  let c : Fin N.V → Fin N.V → ℝ := fun x y =>
    (uV R W h y - uV R W h x) * (wV R W h (R.vec g) (R.vec g') x y).im
  have hanti : ∀ x y, (x, y) ∈ N.dedges → c y x = -c x y := by
    intro x y _
    show (uV R W h x - uV R W h y) * (wV R W h (R.vec g) (R.vec g') y x).im =
      -((uV R W h y - uV R W h x) * (wV R W h (R.vec g) (R.vec g') x y).im)
    rw [wV_comm]
    ring
  have hsum := sum_faces_eq_zero hN c hanti
  have hG : ∀ f ∈ N.faces, 0 ≤ c f.1 f.2.1 + c f.2.1 f.2.2 + c f.2.2 f.1 := by
    intro f hf
    obtain ⟨a1, a2, a3⟩ := face_adj hN hf
    by_cases off : OffFace f h
    · obtain ⟨P, hP, p, q, -, e⟩ := face_form (W := W) hN hS hF hW hf off a1 a2 a3
      have : 0 ≤ P * (c f.1 f.2.1 + c f.2.1 f.2.2 + c f.2.2 f.1) := by
        show 0 ≤ P * ((uV R W h f.2.1 - uV R W h f.1) * (wV R W h (R.vec g) (R.vec g') f.1 f.2.1).im +
          (uV R W h f.2.2 - uV R W h f.2.1) * (wV R W h (R.vec g) (R.vec g') f.2.1 f.2.2).im +
          (uV R W h f.1 - uV R W h f.2.2) * (wV R W h (R.vec g) (R.vec g') f.2.2 f.1).im)
        rw [e]
        positivity
      exact (mul_nonneg_iff_of_pos_left hP).1 this
    · obtain ⟨z1, z2, z3⟩ := hcorner f hf off
      show 0 ≤ (uV R W h f.2.1 - uV R W h f.1) * (wV R W h (R.vec g) (R.vec g') f.1 f.2.1).im +
        (uV R W h f.2.2 - uV R W h f.2.1) * (wV R W h (R.vec g) (R.vec g') f.2.1 f.2.2).im +
        (uV R W h f.1 - uV R W h f.2.2) * (wV R W h (R.vec g) (R.vec g') f.2.2 f.1).im
      simp [z1, z2, z3]
  have hG0 : ∀ f ∈ N.faces, c f.1 f.2.1 + c f.2.1 f.2.2 + c f.2.2 f.1 = 0 := by
    intro f hf
    refine le_antisymm ?_ (hG f hf)
    rw [← hsum]
    refine List.single_le_sum ?_ _ (List.mem_map_of_mem hf)
    intro x hx
    obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hx
    exact hG f' hf'
  have hconst : ∀ f ∈ N.faces, OffFace f h → uV R W h f.2.1 = uV R W h f.1 ∧ uV R W h f.2.2 = uV R W h f.1 := by
    intro f hf off
    obtain ⟨a1, a2, a3⟩ := face_adj hN hf
    obtain ⟨P, hP, p, q, hPd, e⟩ := face_form (W := W) hN hS hF hW hf off a1 a2 a3
    have e0 : P * (c f.1 f.2.1 + c f.2.1 f.2.2 + c f.2.2 f.1) = _ := e
    rw [hG0 f hf, mul_zero] at e0
    set x := uV R W h f.2.1 - uV R W h f.1 with hx
    set y := uV R W h f.2.2 - uV R W h f.1 with hy
    have hA : x * q.re - y * p.re = 0 := by nlinarith [sq_nonneg (x * q.re - y * p.re), sq_nonneg (x * q.im - y * p.im)]
    have hB : x * q.im - y * p.im = 0 := by nlinarith [sq_nonneg (x * q.re - y * p.re), sq_nonneg (x * q.im - y * p.im)]
    have hx0 : x = 0 := by
      have : P * x = 0 := by rw [← hPd]; linear_combination p.re * hB - p.im * hA
      exact (mul_eq_zero.1 this).resolve_left hP.ne'
    have hy0 : y = 0 := by
      have : P * y = 0 := by rw [← hPd]; linear_combination q.re * hB - q.im * hA
      exact (mul_eq_zero.1 this).resolve_left hP.ne'
    exact ⟨sub_eq_zero.1 hx0, sub_eq_zero.1 hy0⟩
  have hs : (Finset.univ.filter fun x => uV R W h x ≠ 0) = ∅ := by
    by_contra hne
    rw [← Ne, ← Finset.nonempty_iff_ne_empty] at hne
    have hu := eq_univ_of_adj_closed hC hne (fun u w hu huw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      obtain ⟨f, hf, j, k, rfl, rfl⟩ := exists_face_of_adjB huw
      by_cases off : OffFace f h
      · obtain ⟨e1, e2⟩ := hconst f hf off
        have key : ∀ i, uV R W h (N.faceVertex f i) = uV R W h f.1 := by
          intro i
          fin_cases i <;> simp [Net.faceVertex, e1, e2]
        rwa [key k, ← key j]
      · obtain ⟨z1, z2, z3⟩ := hcorner f hf off
        have key : ∀ i, uV R W h (N.faceVertex f i) = 0 := by
          intro i
          fin_cases i <;> simp [Net.faceVertex, z1, z2, z3]
        exact absurd (key j) hu)
    have hmem : h ∈ Finset.univ.filter fun x => uV R W h x ≠ 0 := by
      rw [hu]
      exact Finset.mem_univ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem u0
  by_cases hv : v = h
  · rw [hv, hh, h00]
  · have hu : uV R W h v = 0 := by
      by_contra hne
      have : v ∈ Finset.univ.filter fun x => uV R W h x ≠ 0 := by simp [hne]
      rw [hs] at this
      simp at this
    have ha := (aV_pos hN hS hv).ne'
    unfold uV at hu
    have := (div_eq_zero_iff.1 hu).resolve_right ha
    linarith

/-- Every `⟨R h, R v⟩` is unchanged to first order. -/
theorem hub_rigid (hN : N.ClosedOriented) (hC : N.connectedB = true) {R : IdealRealization N} (hS : StrictlyConvex R)
    {W : Fin N.V → Fin 4 → ℝ} (hW : W ∈ DecoratedKernel R) (h v : Fin N.V) :
    mink (R.vec h) (W v) + mink (W h) (R.vec v) = 0 := by
  obtain ⟨g, -, hg, -⟩ := exists_frame hN R h
  have hhh := hW.1 h
  have hgh := R.equilateral h g hg
  let W₁ : Fin N.V → Fin 4 → ℝ := fun x => W x - (mink (W h) (R.vec x) • R.vec g - mink (R.vec g) (R.vec x) • W h)
  have hW₁ : W₁ ∈ DecoratedKernel R := by
    refine ⟨fun x => ?_, fun a b hab => ?_⟩
    · have := hW.1 x
      simp only [W₁, mink, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linear_combination this
    · have := hW.2 a b hab
      simp only [W₁, mink, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linear_combination this
  have hh : W₁ h = 0 := by
    funext i
    simp only [mink] at hhh hgh
    simp only [W₁, mink, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination (-(R.vec g i)) * hhh + (W h i) * hgh
  have := hub_gauged hN hC hS hW₁ hh v
  simp only [W₁, mink, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this hhh hgh ⊢
  linear_combination this + (W h 0 * R.vec v 0 + W h 1 * R.vec v 1 + W h 2 * R.vec v 2 - W h 3 * R.vec v 3) * hgh
    + (R.vec g 0 * R.vec v 0 + R.vec g 1 * R.vec v 1 + R.vec g 2 * R.vec v 2 - R.vec g 3 * R.vec v 3) * (-hhh)

/-! ## From products to a Lorentz motion -/

theorem mink_mulVec_left (E : Matrix (Fin 4) (Fin 4) ℝ) (α y : Fin 4 → ℝ) :
    mink (Eᵀ *ᵥ α) y = ∑ i, α i * mink (E i) y := by
  simp only [mink, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply]
  ring

theorem mink_sub_left (x x' y : Fin 4 → ℝ) : mink (x - x') y = mink x y - mink x' y := by
  simp only [mink, Pi.sub_apply]; ring

/-- Motions of four independent vectors with unchanged products extend to a Lorentz motion, and any vector whose
products with those four are unchanged moves by it. -/
theorem exists_lorentz_of_basis (B C : Matrix (Fin 4) (Fin 4) ℝ) (hB : B.det ≠ 0)
    (hBC : ∀ i j, mink (B i) (C j) + mink (C i) (B j) = 0) :
    ∃ X : Matrix (Fin 4) (Fin 4) ℝ, IsLorentzInfinitesimal X ∧
      ∀ y w, (∀ j, mink y (C j) + mink w (B j) = 0) → w = X *ᵥ y := by
  have hu : IsUnit Bᵀ.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.2 hB
  have hX : ∀ α, (Cᵀ * (Bᵀ)⁻¹) *ᵥ (Bᵀ *ᵥ α) = Cᵀ *ᵥ α := fun α => by
    rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have hsurj : ∀ y, ∃ α, y = Bᵀ *ᵥ α := fun y =>
    ⟨(Bᵀ)⁻¹ *ᵥ y, by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]⟩
  refine ⟨Cᵀ * (Bᵀ)⁻¹, fun y y' => ?_, fun y w hw => ?_⟩
  · obtain ⟨α, rfl⟩ := hsurj y
    obtain ⟨β, rfl⟩ := hsurj y'
    rw [hX, hX, mink_mulVec_left, mink_mulVec_left, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← mul_add]
    have : mink (C i) (Bᵀ *ᵥ β) + mink (B i) (Cᵀ *ᵥ β) = 0 := by
      rw [mink_comm (C i), mink_comm (B i), mink_mulVec_left, mink_mulVec_left, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← mul_add, hBC j i, mul_zero]
    rw [this, mul_zero]
  · obtain ⟨α, rfl⟩ := hsurj y
    rw [hX]
    have hE : ∀ j, mink (w - Cᵀ *ᵥ α) (B j) = 0 := by
      intro j
      have h1 := hw j
      rw [mink_mulVec_left] at h1
      rw [mink_sub_left, mink_mulVec_left]
      have h2 : ∑ i, α i * mink (C i) (B j) = -∑ i, α i * mink (B i) (C j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hBC i j
        linear_combination α i * this
      rw [h2]
      linarith
    have hall : ∀ y, mink (w - Cᵀ *ᵥ α) y = 0 := by
      intro y
      obtain ⟨β, rfl⟩ := hsurj y
      rw [mink_comm, mink_mulVec_left]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [mink_comm, hE, mul_zero]
    have e0 := hall (Pi.single 0 1)
    have e1 := hall (Pi.single 1 1)
    have e2 := hall (Pi.single 2 1)
    have e3 := hall (Pi.single 3 1)
    simp [mink] at e0 e1 e2 e3
    funext k
    fin_cases k <;> simp <;> linarith

/-- **Strictly convex realizations are nondegenerate.** -/
theorem nondegenerate_of_strictlyConvex (hN : N.ClosedOriented) (hC : N.connectedB = true) {R : IdealRealization N}
    (hS : StrictlyConvex R) : Nondegenerate R := by
  intro W hW
  have hD := fun a b => hub_rigid hN hC hS hW a b
  obtain ⟨f, hf, -⟩ := exists_face_of_closedOriented hN ⟨0, by have := four_le_of_closedOriented hN; omega⟩
  obtain ⟨x, hx⟩ := exists_offFace_of_closedOriented hN f
  let idx : Fin 4 → Fin N.V := ![f.1, f.2.1, f.2.2, x]
  have hdet : (Matrix.of fun i => R.vec (idx i)).det ≠ 0 := by
    have e : (Matrix.of fun i => R.vec (idx i)).det = faceDet R f x := by
      unfold faceDet det4
      congr 1
      ext i j
      fin_cases i <;> rfl
    rw [e]
    exact (hS f hf x hx).ne'
  obtain ⟨X, hX, hXv⟩ := exists_lorentz_of_basis (Matrix.of fun i => R.vec (idx i)) (Matrix.of fun i => W (idx i)) hdet
    (fun i j => hD (idx i) (idx j))
  exact ⟨X, hX, fun v => hXv (R.vec v) (W v) fun j => hD v (idx j)⟩

/-- `StrictNondegTarget`. -/
theorem strictNondeg : StrictNondegTarget := fun _ hP _ hS =>
  nondegenerate_of_strictlyConvex hP.1 (isPrimeSixNet_parts hP).2.1 hS

/-- Existence with nondegeneracy, unconditionally: separated nets have a strictly convex realization, and it is
nondegenerate. -/
theorem separatedExistenceFlatNondeg :
    ∃ s₀ : ℝ, ∀ N : Net, N.IsPrimeSixNet → N.FlatConeSeparated s₀ →
      ∃ R : IdealRealization N, StrictlyConvex R ∧ Nondegenerate R := by
  obtain ⟨s₀, h⟩ := FixedSep.Lift.separatedExistenceFlat
  refine ⟨s₀, fun N hP hs => ?_⟩
  obtain ⟨R, hR⟩ := h N hP hs
  exact ⟨R, hR, strictNondeg N hP R hR⟩

/-- The full fixed-separation target now rests on two inputs: uniqueness of strictly convex realizations (Rivin,
accepted, Peter 2026-10-28) and weak-to-strict convexity (off the existence path). -/
theorem fixedSeparationFlatNondeg_of_uniqueness (hW : conjecture_weakToStrict) (hU : conjecture_strictUniqueness) :
    conjecture_fixedSeparationFlatNondeg :=
  fixedSeparationFlatNondeg_of_parts FixedSep.Lift.separatedExistenceFlat hW hU strictNondeg

end FixedSep.Nondeg
