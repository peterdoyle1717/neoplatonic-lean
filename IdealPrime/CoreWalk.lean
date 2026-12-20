import IdealPrime.CoreDescent

/-!
# The variational core, packet C6: the walk and global support

G1 spec `notes/g1-specs/2026-11-06-idealprime-core-c6.md` with its verdict. Each face `f` carries the binary
quadratic form `faceQ u f` (`lagr`) taking the weight `wt = e^{−u}` (`0` at `vinf`) at its three corners. The walk
toward a vector `W` runs in each face's own chart: from `f`, cross the side with `W` beyond it (`Beyond`) and carry
`W` by `deck (opp s)`. The top length `topLen` rises strictly and takes finitely many values, so the walk ends at a
corner parallel to `W` (`walk_induction`). Off faces of a strict triangulation have positive definite forms
(`faceQ_pos`, `faceQ_posdef` over `ℝ²`); under `Adm` and `LD` every off face is convex across its sides (`convex`), and
the form decreases along the walk (`faceQ_step`). A `vinf` face has the form `det(P,·)²/r²` (`faceQ_inf`). Hence
global support (`supported`): every face's form dominates the weights of all primitive vectors. At equality with a
`vinf` point the walk ends at a spoke (`spoke_of_eq`, from a starting face `f₀`).
-/

set_option linter.unusedSectionVars false

namespace IdealPrime.Core

open IdealPrime Real Finset Matrix

/-- `W` lies across the line `XY` from a third corner. -/
def Beyond (X Y W : Z2) : Prop := 0 < det2 X W * det2 Y W

/-- A binary quadratic form. -/
noncomputable def qf (a b c : ℝ) (Z : Z2) : ℝ := a * (Z 0 : ℝ) ^ 2 + b * (Z 0 : ℝ) * (Z 1 : ℝ) + c * (Z 1 : ℝ) ^ 2

/-- The form taking the values `w_k` at `X_k` (Lagrange interpolation). -/
noncomputable def lagr (X₀ X₁ X₂ : Z2) (w₀ w₁ w₂ : ℝ) (Z : Z2) : ℝ :=
  w₀ * ((det2 X₁ Z : ℝ) * det2 X₂ Z) / ((det2 X₁ X₀ : ℝ) * det2 X₂ X₀) +
  w₁ * ((det2 X₂ Z : ℝ) * det2 X₀ Z) / ((det2 X₂ X₁ : ℝ) * det2 X₀ X₁) +
  w₂ * ((det2 X₀ Z : ℝ) * det2 X₁ Z) / ((det2 X₀ X₂ : ℝ) * det2 X₁ X₂)

theorem det2_R (X Y : Z2) : (det2 X Y : ℝ) = (X 0 : ℝ) * Y 1 - (X 1 : ℝ) * Y 0 := by
  simp only [det2]; push_cast; ring

/-- The Lagrange form is a quadratic form. -/
theorem lagr_qf (X₀ X₁ X₂ : Z2) (w₀ w₁ w₂ : ℝ) : ∃ a b c : ℝ, ∀ Z, lagr X₀ X₁ X₂ w₀ w₁ w₂ Z = qf a b c Z := by
  set k₀ := w₀ / ((det2 X₁ X₀ : ℝ) * det2 X₂ X₀)
  set k₁ := w₁ / ((det2 X₂ X₁ : ℝ) * det2 X₀ X₁)
  set k₂ := w₂ / ((det2 X₀ X₂ : ℝ) * det2 X₁ X₂)
  refine ⟨k₀ * ((X₁ 1 : ℝ) * X₂ 1) + k₁ * ((X₂ 1 : ℝ) * X₀ 1) + k₂ * ((X₀ 1 : ℝ) * X₁ 1),
    -(k₀ * ((X₁ 0 : ℝ) * X₂ 1 + (X₁ 1 : ℝ) * X₂ 0) + k₁ * ((X₂ 0 : ℝ) * X₀ 1 + (X₂ 1 : ℝ) * X₀ 0) +
      k₂ * ((X₀ 0 : ℝ) * X₁ 1 + (X₀ 1 : ℝ) * X₁ 0)),
    k₀ * ((X₁ 0 : ℝ) * X₂ 0) + k₁ * ((X₂ 0 : ℝ) * X₀ 0) + k₂ * ((X₀ 0 : ℝ) * X₁ 0), fun Z => ?_⟩
  simp only [lagr, qf, k₀, k₁, k₂, div_eq_mul_inv]
  simp only [det2_R]
  ring

/-- Lagrange interpolation: a quadratic form is the Lagrange form of its values. -/
theorem qf_interp (a b c : ℝ) {X₀ X₁ X₂ : Z2} (h01 : det2 X₀ X₁ ≠ 0) (h12 : det2 X₁ X₂ ≠ 0)
    (h20 : det2 X₂ X₀ ≠ 0) (Z : Z2) :
    qf a b c Z = lagr X₀ X₁ X₂ (qf a b c X₀) (qf a b c X₁) (qf a b c X₂) Z := by
  have e01 : (det2 X₀ X₁ : ℝ) ≠ 0 := by exact_mod_cast h01
  have e12 : (det2 X₁ X₂ : ℝ) ≠ 0 := by exact_mod_cast h12
  have e20 : (det2 X₂ X₀ : ℝ) ≠ 0 := by exact_mod_cast h20
  have e10 : (det2 X₁ X₀ : ℝ) ≠ 0 := by rw [det2_comm]; push_cast; exact neg_ne_zero.2 e01
  have e21 : (det2 X₂ X₁ : ℝ) ≠ 0 := by rw [det2_comm]; push_cast; exact neg_ne_zero.2 e12
  have e02 : (det2 X₀ X₂ : ℝ) ≠ 0 := by rw [det2_comm]; push_cast; exact neg_ne_zero.2 e20
  unfold lagr
  field_simp
  simp only [qf, det2_R]
  ring

theorem lagr_X0 {X₀ X₁ X₂ : Z2} (w₀ w₁ w₂ : ℝ) (h1 : det2 X₁ X₀ ≠ 0) (h2 : det2 X₂ X₀ ≠ 0) :
    lagr X₀ X₁ X₂ w₀ w₁ w₂ X₀ = w₀ := by
  have e1 : (det2 X₁ X₀ : ℝ) ≠ 0 := by exact_mod_cast h1
  have e2 : (det2 X₂ X₀ : ℝ) ≠ 0 := by exact_mod_cast h2
  have z : det2 X₀ X₀ = 0 := by simp [det2]; ring
  simp only [lagr, z, Int.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
  field_simp

theorem lagr_rot (X₀ X₁ X₂ : Z2) (w₀ w₁ w₂ : ℝ) (Z : Z2) :
    lagr X₀ X₁ X₂ w₀ w₁ w₂ Z = lagr X₁ X₂ X₀ w₁ w₂ w₀ Z := by
  unfold lagr; ring

theorem lagr_neg0 (X₀ X₁ X₂ : Z2) (w₀ w₁ w₂ : ℝ) (Z : Z2) :
    lagr (-X₀) X₁ X₂ w₀ w₁ w₂ Z = lagr X₀ X₁ X₂ w₀ w₁ w₂ Z := by
  unfold lagr; simp only [det2_neg_left, det2_neg_right]; push_cast; ring

theorem lagr_negZ (X₀ X₁ X₂ : Z2) (w₀ w₁ w₂ : ℝ) (Z : Z2) :
    lagr X₀ X₁ X₂ w₀ w₁ w₂ (-Z) = lagr X₀ X₁ X₂ w₀ w₁ w₂ Z := by
  unfold lagr; simp only [det2_neg_right]; push_cast; ring

theorem lagr_deck {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (X₀ X₁ X₂ : Z2) (w₀ w₁ w₂ : ℝ) (Z : Z2) :
    lagr (g *ᵥ X₀) (g *ᵥ X₁) (g *ᵥ X₂) w₀ w₁ w₂ (g *ᵥ Z) = lagr X₀ X₁ X₂ w₀ w₁ w₂ Z := by
  simp only [lagr, det2_deck hg]

theorem qf_sub (a b c a' b' c' : ℝ) (Z : Z2) : qf a b c Z - qf a' b' c' Z = qf (a - a') (b - b') (c - c') Z := by
  unfold qf; ring

/-- **The pencil**: two forms agreeing at independent `X, Y` differ by a multiple of `det(X,·) det(Y,·)`. -/
theorem pencil {X Y V : Z2} (hXY : det2 X Y ≠ 0) (hXV : det2 X V ≠ 0) (hYV : det2 Y V ≠ 0)
    {φ φ' : Z2 → ℝ} (hφ : ∃ a b c, ∀ Z, φ Z = qf a b c Z) (hφ' : ∃ a b c, ∀ Z, φ' Z = qf a b c Z)
    (hX : φ X = φ' X) (hY : φ Y = φ' Y) (Z : Z2) :
    φ Z - φ' Z = (φ V - φ' V) * ((det2 X Z : ℝ) * det2 Y Z) / ((det2 X V : ℝ) * det2 Y V) := by
  obtain ⟨a, b, c, h⟩ := hφ
  obtain ⟨a', b', c', h'⟩ := hφ'
  have hV : det2 V X ≠ 0 := by rw [det2_comm]; exact neg_ne_zero.2 hXV
  have hi := qf_interp (a - a') (b - b') (c - c') hXY hYV hV Z
  simp only [← qf_sub, ← h, ← h', hX, hY, sub_self] at hi
  rw [hi]; unfold lagr
  have e1 : (det2 X V : ℝ) ≠ 0 := by exact_mod_cast hXV
  have e2 : (det2 Y V : ℝ) ≠ 0 := by exact_mod_cast hYV
  rw [det2_comm V X, det2_comm V Y]; push_cast
  field_simp
  ring

/-- **The convexity identity**: for the quadrilateral `X, Y, C | Y, −X, D` with `ε`-decorations, the form of
`(X, Y, C)` at `D` exceeds `D`'s weight by `(K − e² L)` times a positive factor. -/
theorem convex_alg {X Y C D : Z2} (h1 : 0 < det2 X Y) (h2 : 0 < det2 Y C) (h3 : 0 < det2 C X)
    {eX eY eC eD : ℝ} (pX : 0 < eX) (pY : 0 < eY) (pC : 0 < eC) (pD : 0 < eD) :
    lagr X Y C (eX ^ 2)⁻¹ (eY ^ 2)⁻¹ (eC ^ 2)⁻¹ D - (eD ^ 2)⁻¹ =
      (((det2 Y C * eY * eC) * (det2 (-X) D * eX * eD) + (det2 C X * eC * eX) * (det2 D Y * eD * eY)) *
        ((det2 Y C * eY * eC) * (det2 D Y * eD * eY) + (det2 C X * eC * eX) * (det2 (-X) D * eX * eD)) -
        (det2 X Y * eX * eY) ^ 2 * ((det2 Y C * eY * eC) * (det2 C X * eC * eX) +
          (det2 (-X) D * eX * eD) * (det2 D Y * eD * eY))) * det2 X Y /
      ((det2 X Y * eX * eY) ^ 3 * eC ^ 2 * eD ^ 2 * det2 Y C * det2 C X) := by
  have d1 : (det2 X Y : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  have d2 : (det2 Y C : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
  have d3 : (det2 C X : ℝ) ≠ 0 := by exact_mod_cast h3.ne'
  have d4 : (det2 Y X : ℝ) ≠ 0 := by rw [det2_comm]; push_cast; exact neg_ne_zero.2 d1
  have d5 : (det2 C Y : ℝ) ≠ 0 := by rw [det2_comm]; push_cast; exact neg_ne_zero.2 d2
  have d6 : (det2 X C : ℝ) ≠ 0 := by rw [det2_comm]; push_cast; exact neg_ne_zero.2 d3
  unfold lagr
  simp only [det2_neg_left]; push_cast
  field_simp
  simp only [det2_R]
  ring

theorem eq_zero_of_det2 {X₀ X₁ Z : Z2} (h : det2 X₀ X₁ ≠ 0) (h0 : det2 X₀ Z = 0) (h1 : det2 X₁ Z = 0) :
    Z = 0 := by
  have e0 : det2 X₀ X₁ * Z 0 = 0 := by
    have : det2 X₀ X₁ * Z 0 = -(X₀ 0 * det2 X₁ Z) + X₁ 0 * det2 X₀ Z := by simp only [det2]; ring
    rw [this, h0, h1]; ring
  have e1 : det2 X₀ X₁ * Z 1 = 0 := by
    have : det2 X₀ X₁ * Z 1 = -(X₀ 1 * det2 X₁ Z) + X₁ 1 * det2 X₀ Z := by simp only [det2]; ring
    rw [this, h0, h1]; ring
  funext k; fin_cases k
  · exact (mul_eq_zero.1 e0).resolve_left h
  · exact (mul_eq_zero.1 e1).resolve_left h

/-- **Positive definiteness**: the form of a strict triangle is positive away from `0`. -/
theorem lagr_pos {X₀ X₁ X₂ : Z2} (h1 : 0 < det2 X₀ X₁) (h2 : 0 < det2 X₁ X₂) (h3 : 0 < det2 X₂ X₀)
    {e₀ e₁ e₂ : ℝ} (p₀ : 0 < e₀) (p₁ : 0 < e₁) (p₂ : 0 < e₂)
    (ht : Tri3 (det2 X₀ X₁ * e₀ * e₁) (det2 X₁ X₂ * e₁ * e₂) (det2 X₂ X₀ * e₂ * e₀)) {Z : Z2} (hZ : Z ≠ 0) :
    0 < lagr X₀ X₁ X₂ (e₀ ^ 2)⁻¹ (e₁ ^ 2)⁻¹ (e₂ ^ 2)⁻¹ Z := by
  have d1 : (0 : ℝ) < det2 X₀ X₁ := by exact_mod_cast h1
  have d2 : (0 : ℝ) < det2 X₁ X₂ := by exact_mod_cast h2
  have d3 : (0 : ℝ) < det2 X₂ X₀ := by exact_mod_cast h3
  set a := (det2 X₀ X₁ : ℝ); set b := (det2 X₁ X₂ : ℝ); set c := (det2 X₂ X₀ : ℝ)
  set s := (det2 X₀ Z : ℝ); set t := (det2 X₁ Z : ℝ)
  set w₀ := (e₀ ^ 2)⁻¹; set w₁ := (e₁ ^ 2)⁻¹; set w₂ := (e₂ ^ 2)⁻¹
  set B := w₀ * b ^ 2 + w₁ * c ^ 2 - w₂ * a ^ 2
  have hid : lagr X₀ X₁ X₂ w₀ w₁ w₂ Z * (a ^ 2 * b * c) = w₁ * b * c * s ^ 2 + B * s * t + w₀ * b * c * t ^ 2 := by
    have d4 : (det2 X₁ X₀ : ℝ) ≠ 0 := by rw [det2_comm]; push_cast; linarith
    have d5 : (det2 X₂ X₁ : ℝ) ≠ 0 := by rw [det2_comm]; push_cast; linarith
    have d6 : (det2 X₀ X₂ : ℝ) ≠ 0 := by rw [det2_comm]; push_cast; linarith
    unfold lagr
    simp only [B, a, b, c, s, t]
    field_simp
    simp only [det2_R]
    ring
  have hdisc : 4 * (w₁ * b * c) * (w₀ * b * c) - B ^ 2 =
      heron (a * e₀ * e₁) (b * e₁ * e₂) (c * e₂ * e₀) / (e₀ * e₁ * e₂) ^ 4 := by
    simp only [B, w₀, w₁, w₂, heron]
    field_simp
    ring
  have hh := ht.heron_pos
  have hD : 0 < 4 * (w₁ * b * c) * (w₀ * b * c) - B ^ 2 := by rw [hdisc]; positivity
  have hA : 0 < w₁ * b * c := by positivity
  have hst : s ≠ 0 ∨ t ≠ 0 := by
    by_contra hc; push Not at hc
    apply hZ
    apply eq_zero_of_det2 h1.ne'
    · have h := hc.1; simp only [s] at h; exact_mod_cast h
    · have h := hc.2; simp only [t] at h; exact_mod_cast h
  have hQ : 0 < w₁ * b * c * s ^ 2 + B * s * t + w₀ * b * c * t ^ 2 := by
    have e4 : 4 * (w₁ * b * c) * (w₁ * b * c * s ^ 2 + B * s * t + w₀ * b * c * t ^ 2) =
        (2 * (w₁ * b * c) * s + B * t) ^ 2 + (4 * (w₁ * b * c) * (w₀ * b * c) - B ^ 2) * t ^ 2 := by ring
    rcases hst with hs | ht'
    · by_cases ht0 : t = 0
      · rw [ht0]; simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        exact mul_pos hA (lt_of_le_of_ne (sq_nonneg s) (Ne.symm (pow_ne_zero 2 hs)))
      · have : 0 < (4 * (w₁ * b * c) * (w₀ * b * c) - B ^ 2) * t ^ 2 := mul_pos hD (by positivity)
        nlinarith [sq_nonneg (2 * (w₁ * b * c) * s + B * t)]
    · have : 0 < (4 * (w₁ * b * c) * (w₀ * b * c) - B ^ 2) * t ^ 2 := mul_pos hD (by positivity)
      nlinarith [sq_nonneg (2 * (w₁ * b * c) * s + B * t)]
  have hpos : 0 < a ^ 2 * b * c := by positivity
  have := hid ▸ hQ
  exact pos_of_mul_pos_left (by rw [hid]; exact hQ) hpos.le

/-- The form in the coordinates `s = det(X₀,Z)`, `t = det(X₁,Z)`. -/
theorem lagr_st {X₀ X₁ X₂ : Z2} (h1 : det2 X₀ X₁ ≠ 0) (h2 : det2 X₁ X₂ ≠ 0) (h3 : det2 X₂ X₀ ≠ 0)
    (w₀ w₁ w₂ : ℝ) (Z : Z2) :
    lagr X₀ X₁ X₂ w₀ w₁ w₂ Z * ((det2 X₀ X₁ : ℝ) ^ 2 * det2 X₁ X₂ * det2 X₂ X₀) =
      w₁ * det2 X₁ X₂ * det2 X₂ X₀ * (det2 X₀ Z : ℝ) ^ 2 +
      (w₀ * (det2 X₁ X₂ : ℝ) ^ 2 + w₁ * (det2 X₂ X₀ : ℝ) ^ 2 - w₂ * (det2 X₀ X₁ : ℝ) ^ 2) * det2 X₀ Z * det2 X₁ Z +
      w₀ * det2 X₁ X₂ * det2 X₂ X₀ * (det2 X₁ Z : ℝ) ^ 2 := by
  have d1 : (det2 X₀ X₁ : ℝ) ≠ 0 := by exact_mod_cast h1
  have d2 : (det2 X₁ X₂ : ℝ) ≠ 0 := by exact_mod_cast h2
  have d3 : (det2 X₂ X₀ : ℝ) ≠ 0 := by exact_mod_cast h3
  have d4 : (det2 X₁ X₀ : ℝ) ≠ 0 := by rw [det2_comm]; push_cast; exact neg_ne_zero.2 d1
  have d5 : (det2 X₂ X₁ : ℝ) ≠ 0 := by rw [det2_comm]; push_cast; exact neg_ne_zero.2 d2
  have d6 : (det2 X₀ X₂ : ℝ) ≠ 0 := by rw [det2_comm]; push_cast; exact neg_ne_zero.2 d3
  unfold lagr
  field_simp
  simp only [det2_R]
  ring

/-- The discriminant of a strict triangle's form, in the `s, t` coordinates, is Heron's quantity. -/
theorem lagr_disc {a b c e₀ e₁ e₂ : ℝ} (p₀ : 0 < e₀) (p₁ : 0 < e₁) (p₂ : 0 < e₂)
    (ht : Tri3 (a * e₀ * e₁) (b * e₁ * e₂) (c * e₂ * e₀)) :
    ((e₀ ^ 2)⁻¹ * b ^ 2 + (e₁ ^ 2)⁻¹ * c ^ 2 - (e₂ ^ 2)⁻¹ * a ^ 2) ^ 2 <
      4 * ((e₁ ^ 2)⁻¹ * b * c) * ((e₀ ^ 2)⁻¹ * b * c) := by
  have hdisc : 4 * ((e₁ ^ 2)⁻¹ * b * c) * ((e₀ ^ 2)⁻¹ * b * c) -
      ((e₀ ^ 2)⁻¹ * b ^ 2 + (e₁ ^ 2)⁻¹ * c ^ 2 - (e₂ ^ 2)⁻¹ * a ^ 2) ^ 2 =
      heron (a * e₀ * e₁) (b * e₁ * e₂) (c * e₂ * e₀) / (e₀ * e₁ * e₂) ^ 4 := by
    simp only [heron]
    field_simp
    ring
  have hh := ht.heron_pos
  have : 0 < heron (a * e₀ * e₁) (b * e₁ * e₂) (c * e₂ * e₀) / (e₀ * e₁ * e₂) ^ 4 := by positivity
  linarith

/-- **Positive definiteness over `ℝ²`**: the form of a strict triangle is `qf a b c` with `0 < a`, `0 < c`,
`b² < 4ac`. -/
theorem lagr_posdef {X₀ X₁ X₂ : Z2} (h1 : 0 < det2 X₀ X₁) (h2 : 0 < det2 X₁ X₂) (h3 : 0 < det2 X₂ X₀)
    {e₀ e₁ e₂ : ℝ} (p₀ : 0 < e₀) (p₁ : 0 < e₁) (p₂ : 0 < e₂)
    (ht : Tri3 (det2 X₀ X₁ * e₀ * e₁) (det2 X₁ X₂ * e₁ * e₂) (det2 X₂ X₀ * e₂ * e₀)) :
    ∃ a b c : ℝ, (∀ Z, lagr X₀ X₁ X₂ (e₀ ^ 2)⁻¹ (e₁ ^ 2)⁻¹ (e₂ ^ 2)⁻¹ Z = qf a b c Z) ∧ 0 < a ∧ 0 < c ∧
      b ^ 2 < 4 * a * c := by
  obtain ⟨a, b, c, hq⟩ := lagr_qf X₀ X₁ X₂ (e₀ ^ 2)⁻¹ (e₁ ^ 2)⁻¹ (e₂ ^ 2)⁻¹
  have d1 : (0 : ℝ) < det2 X₀ X₁ := by exact_mod_cast h1
  have d2 : (0 : ℝ) < det2 X₁ X₂ := by exact_mod_cast h2
  have d3 : (0 : ℝ) < det2 X₂ X₀ := by exact_mod_cast h3
  have hD := lagr_disc (a := (det2 X₀ X₁ : ℝ)) (b := (det2 X₁ X₂ : ℝ)) (c := (det2 X₂ X₀ : ℝ)) p₀ p₁ p₂ ht
  have hst := lagr_st h1.ne' h2.ne' h3.ne' (e₀ ^ 2)⁻¹ (e₁ ^ 2)⁻¹ (e₂ ^ 2)⁻¹
  set A := (e₁ ^ 2)⁻¹ * (det2 X₁ X₂ : ℝ) * det2 X₂ X₀
  set C := (e₀ ^ 2)⁻¹ * (det2 X₁ X₂ : ℝ) * det2 X₂ X₀
  set B := (e₀ ^ 2)⁻¹ * (det2 X₁ X₂ : ℝ) ^ 2 + (e₁ ^ 2)⁻¹ * (det2 X₂ X₀ : ℝ) ^ 2 - (e₂ ^ 2)⁻¹ * (det2 X₀ X₁ : ℝ) ^ 2
  set k := (det2 X₀ X₁ : ℝ) ^ 2 * det2 X₁ X₂ * det2 X₂ X₀
  have hk : 0 < k := by positivity
  have hA : 0 < A := by positivity
  have hC : 0 < C := by positivity
  have hD' : B ^ 2 < 4 * A * C := by simp only [A, B, C] at hD ⊢; linarith
  have ev : ∀ Z : Z2, qf a b c Z * k = A * (det2 X₀ Z : ℝ) ^ 2 + B * det2 X₀ Z * det2 X₁ Z + C * (det2 X₁ Z : ℝ) ^ 2 :=
    fun Z => by rw [← hq Z]; exact hst Z
  have e10 := ev ![1, 0]; have e01 := ev ![0, 1]; have e11 := ev ![1, 1]
  simp only [qf, det2_R, Matrix.cons_val_zero, Matrix.cons_val_one] at e10 e01 e11
  push_cast at e10 e01 e11
  have hd : (det2 X₀ X₁ : ℝ) = (X₀ 0 : ℝ) * X₁ 1 - (X₀ 1 : ℝ) * X₁ 0 := det2_R _ _
  -- the three coefficients times k
  have ka : a * k = A * (X₀ 1 : ℝ) ^ 2 + B * (X₀ 1 : ℝ) * X₁ 1 + C * (X₁ 1 : ℝ) ^ 2 := by linear_combination e10
  have kc : c * k = A * (X₀ 0 : ℝ) ^ 2 + B * (X₀ 0 : ℝ) * X₁ 0 + C * (X₁ 0 : ℝ) ^ 2 := by linear_combination e01
  have kb : b * k = -(2 * A * (X₀ 0 : ℝ) * X₀ 1 + B * ((X₀ 0 : ℝ) * X₁ 1 + (X₀ 1 : ℝ) * X₁ 0) +
      2 * C * (X₁ 0 : ℝ) * X₁ 1) := by linear_combination e11 - e10 - e01
  have hdet : (det2 X₀ X₁ : ℝ) ≠ 0 := d1.ne'
  have key : (4 * a * c - b ^ 2) * k ^ 2 = (4 * A * C - B ^ 2) * (det2 X₀ X₁ : ℝ) ^ 2 := by
    have : (4 * a * c - b ^ 2) * k ^ 2 = 4 * (a * k) * (c * k) - (b * k) ^ 2 := by ring
    rw [this, ka, kb, kc, hd]; ring
  have pa : 0 < a := by
    have := lagr_pos h1 h2 h3 p₀ p₁ p₂ ht (Z := ![1, 0]) (fun h => by simpa using congrFun h 0)
    rw [hq] at this; simpa [qf] using this
  have pc : 0 < c := by
    have := lagr_pos h1 h2 h3 p₀ p₁ p₂ ht (Z := ![0, 1]) (fun h => by simpa using congrFun h 1)
    rw [hq] at this; simpa [qf] using this
  refine ⟨a, b, c, hq, pa, pc, ?_⟩
  have : 0 < (4 * a * c - b ^ 2) * k ^ 2 := by rw [key]; have := sq_pos_of_pos d1; nlinarith
  have := (pos_of_mul_pos_left this (sq_nonneg k)); linarith

/-- The signed length of side `XY` seen from `W`. -/
noncomputable def topLen (X Y W : Z2) : ℝ := (det2 X Y : ℝ) / ((det2 W X : ℝ) * det2 W Y)

theorem beyond_deck {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (X Y W : Z2) :
    Beyond (g *ᵥ X) (g *ᵥ Y) (g *ᵥ W) ↔ Beyond X Y W := by
  simp only [Beyond, det2_deck hg]

theorem topLen_deck {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (X Y W : Z2) :
    topLen (g *ᵥ X) (g *ᵥ Y) (g *ᵥ W) = topLen X Y W := by
  simp only [topLen, det2_deck hg]

theorem topLen_pos {X Y W : Z2} (hB : Beyond X Y W) (h : 0 < det2 X Y) : 0 < topLen X Y W := by
  unfold topLen
  have h' : (0 : ℝ) < det2 X Y := by exact_mod_cast h
  have hB' : (0 : ℝ) < (det2 W X : ℝ) * det2 W Y := by
    have : (0 : ℝ) < (det2 X W : ℝ) * det2 Y W := by exact_mod_cast hB
    have cX : (det2 X W : ℝ) = -det2 W X := by rw [det2_comm]; push_cast; ring
    have cY : (det2 Y W : ℝ) = -det2 W Y := by rw [det2_comm]; push_cast; ring
    rw [cX, cY] at this; linarith
  positivity

/-- Three nonzero numbers: some cyclically adjacent pair has positive product. -/
theorem top_alg {a₀ a₁ a₂ : ℤ} (h₀ : a₀ ≠ 0) (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) :
    0 < a₀ * a₁ ∨ 0 < a₁ * a₂ ∨ 0 < a₂ * a₀ := by
  by_contra hc
  simp only [not_or, not_lt] at hc
  obtain ⟨c₀, c₁, c₂⟩ := hc
  have p₀ : a₀ * a₁ < 0 := lt_of_le_of_ne c₀ (mul_ne_zero h₀ h₁)
  have p₁ : a₁ * a₂ < 0 := lt_of_le_of_ne c₁ (mul_ne_zero h₁ h₂)
  have p₂ : a₂ * a₀ < 0 := lt_of_le_of_ne c₂ (mul_ne_zero h₂ h₀)
  have : 0 < (a₀ * a₁) * (a₁ * a₂) := mul_pos_of_neg_of_neg p₀ p₁
  have hsq : 0 < a₁ * a₁ := mul_self_pos.2 h₁
  have : 0 < (a₂ * a₀) * (a₁ * a₁) := by nlinarith
  nlinarith

theorem grow_alg {P Q R a b c : ℝ} (coc : P * c = R * a + Q * b) (hQ : Q < 0) (hR : 0 < R) (hab : 0 < a * b) :
    (a * c < 0 → P / (a * b) < Q / (a * c)) ∧ (0 < b * c → P / (a * b) < R / (b * c)) := by
  have ha : a ≠ 0 := fun h => by rw [h] at hab; simp at hab
  have hb : b ≠ 0 := fun h => by rw [h] at hab; simp at hab
  have e : ∀ hc : c ≠ 0, P / (a * b) = R / (b * c) + Q / (a * c) := fun hc => by
    rw [div_add_div _ _ (mul_ne_zero hb hc) (mul_ne_zero ha hc), div_eq_div_iff (mul_ne_zero ha hb)
      (mul_ne_zero (mul_ne_zero hb hc) (mul_ne_zero ha hc))]
    linear_combination (a * b * c) * coc
  refine ⟨fun hac => ?_, fun hbc => ?_⟩
  · have hc : c ≠ 0 := fun h => by rw [h] at hac; simp at hac
    have hbc : b * c < 0 := by
      have : (a * b) * (a * c) < 0 := mul_neg_of_pos_of_neg hab hac
      have ha2 : 0 < a * a := mul_self_pos.2 ha
      nlinarith
    rw [e hc]; have := div_neg_of_pos_of_neg hR hbc; linarith
  · have hc : c ≠ 0 := fun h => by rw [h] at hbc; simp at hbc
    have hac : 0 < a * c := by
      have : 0 < (a * b) * (b * c) := mul_pos hab hbc
      have hb2 : 0 < b * b := mul_self_pos.2 hb
      nlinarith
    rw [e hc]; have := div_neg_of_neg_of_pos hQ hac; linarith

/-- The growth of the top length across a side (the quad `X, Y, C | Y, −X, D`, `W` beyond `XY`). -/
theorem topLen_alg {X Y D W : Z2} (k2 : 0 < det2 (-X) D) (k3 : 0 < det2 D Y) (hB : Beyond X Y W) :
    (Beyond (-X) D (-W) → topLen X Y W < topLen (-X) D (-W)) ∧
    (Beyond D Y (-W) → topLen X Y W < topLen D Y (-W)) ∧ ¬ Beyond Y (-X) (-W) := by
  have coc : (det2 X Y : ℝ) * det2 W D = det2 D Y * det2 W X + det2 X D * det2 W Y := by
    simp only [det2_R]; ring
  have q : (det2 X D : ℝ) < 0 := by
    rw [det2_neg_left] at k2; have : det2 X D < 0 := by linarith
    exact_mod_cast this
  have r : (0 : ℝ) < det2 D Y := by exact_mod_cast k3
  have cX : (det2 X W : ℝ) = -det2 W X := by rw [det2_comm]; push_cast; ring
  have cY : (det2 Y W : ℝ) = -det2 W Y := by rw [det2_comm]; push_cast; ring
  have cD : (det2 D W : ℝ) = -det2 W D := by rw [det2_comm]; push_cast; ring
  have bR : ∀ P Q V : Z2, Beyond P Q V ↔ (0 : ℝ) < (det2 P V : ℝ) * det2 Q V := fun P Q V => by
    unfold Beyond; constructor <;> intro h <;> exact_mod_cast h
  have hab : (0 : ℝ) < (det2 W X : ℝ) * det2 W Y := by
    have := (bR _ _ _).1 hB; rw [cX, cY] at this; linarith
  obtain ⟨g1, g2⟩ := grow_alg coc q r hab
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' := (bR _ _ _).1 h
    simp only [det2_neg_left, det2_neg_right, neg_neg, Int.cast_neg, cD, cX] at h'
    have := g1 (by linarith)
    unfold topLen; simp only [det2_neg_left, det2_neg_right, neg_neg, Int.cast_neg]
    convert this using 1; field_simp
  · have h' := (bR _ _ _).1 h
    simp only [det2_neg_right, neg_neg, Int.cast_neg, cD, cY] at h'
    have := g2 (by linarith)
    unfold topLen; simp only [det2_neg_left, Int.cast_neg]
    convert this using 1; ring
  · have h' := (bR _ _ _).1 h
    simp only [det2_neg_left, det2_neg_right, neg_neg, Int.cast_neg, cX, cY] at h'
    linarith

/-- Two quadratic forms agreeing at three pairwise independent points are equal. -/
theorem qf_eq_of_three {φ φ' : Z2 → ℝ} (hφ : ∃ a b c, ∀ Z, φ Z = qf a b c Z) (hφ' : ∃ a b c, ∀ Z, φ' Z = qf a b c Z)
    {X₀ X₁ X₂ : Z2} (h01 : det2 X₀ X₁ ≠ 0) (h12 : det2 X₁ X₂ ≠ 0) (h20 : det2 X₂ X₀ ≠ 0)
    (e₀ : φ X₀ = φ' X₀) (e₁ : φ X₁ = φ' X₁) (e₂ : φ X₂ = φ' X₂) (Z : Z2) : φ Z = φ' Z := by
  obtain ⟨a, b, c, h⟩ := hφ
  obtain ⟨a', b', c', h'⟩ := hφ'
  rw [h, h', qf_interp a b c h01 h12 h20, qf_interp a' b' c' h01 h12 h20]
  rw [← h, ← h', ← h, ← h', ← h, ← h', e₀, e₁, e₂]

theorem sq_qf (P : Z2) (r : ℝ) : ∃ a b c, ∀ Z, (det2 P Z : ℝ) ^ 2 / r ^ 2 = qf a b c Z :=
  ⟨(P 1 : ℝ) ^ 2 / r ^ 2, -2 * (P 0 : ℝ) * P 1 / r ^ 2, (P 0 : ℝ) ^ 2 / r ^ 2, fun Z => by
    simp only [qf, det2_R]; ring⟩

/-- The weight of a label: `0` at `vinf`, `e^{−u}` elsewhere. -/
noncomputable def wt {V : ℕ} (vinf : Fin V) (u : Fin V → ℝ) (v : Fin V) : ℝ := if v = vinf then 0 else exp (-u v)

theorem wt_nonneg {V : ℕ} (vinf : Fin V) (u : Fin V → ℝ) (v : Fin V) : 0 ≤ wt vinf u v := by
  unfold wt; split_ifs <;> positivity

/-- Every pair (`vinf` point, other point) has lambda length at least `r`. -/
def PairMin {V : ℕ} (lab : Z2 → Fin V) (vinf : Fin V) (u : Fin V → ℝ) (r : ℝ) : Prop :=
  ∀ P Z : Z2, Primitive P → Primitive Z → lab P = vinf → lab Z ≠ vinf → r ≤ |(det2 P Z : ℝ)| * exp (u (lab Z) / 2)

namespace ITri

variable {N : Net} {lab : Z2 → Fin N.V} {vinf : Fin N.V} (T : ITri N lab vinf)

/-- The form of face `f` in its own chart: the weights of its corners at its lifts. -/
noncomputable def faceQ (u : Fin N.V → ℝ) (f : Fin N.faces.length) (Z : Z2) : ℝ :=
  lagr (T.lift f 0) (T.lift f 1) (T.lift f 2) (wt vinf u (T.vert (f, 0))) (wt vinf u (T.vert (f, 1)))
    (wt vinf u (T.vert (f, 2))) Z

theorem faceQ_rot (u : Fin N.V → ℝ) (f : Fin N.faces.length) (i : Fin 3) (Z : Z2) :
    T.faceQ u f Z = lagr (T.lift f i) (T.lift f (i + 1)) (T.lift f (i + 2)) (wt vinf u (T.vert (f, i)))
      (wt vinf u (T.vert (f, i + 1))) (wt vinf u (T.vert (f, i + 2))) Z := by
  unfold faceQ
  fin_cases i
  · rfl
  · exact lagr_rot _ _ _ _ _ _ _
  · exact (lagr_rot _ _ _ _ _ _ _).trans (lagr_rot _ _ _ _ _ _ _)

theorem len_eps (u : Fin N.V → ℝ) (y : Side N.faces.length) :
    T.len u y = det2 (T.st y) (T.en y) * exp (u (lab (T.st y)) / 2) * exp (u (lab (T.en y)) / 2) := by
  unfold len
  have h : (0 : ℝ) < det2 (T.st y) (T.en y) := by exact_mod_cast T.ccw y.1 y.2
  rw [abs_of_pos h, mul_assoc, ← exp_add]; congr 2; ring

theorem wt_eps (u : Fin N.V → ℝ) {v : Fin N.V} (hv : v ≠ vinf) : wt vinf u v = (exp (u v / 2) ^ 2)⁻¹ := by
  unfold wt; rw [if_neg hv, ← exp_nat_mul, ← exp_neg]; congr 1; push_cast; ring

/-- The neighbour across `s` in the chart of `s.1`: `(Y, −X, D)` is counterclockwise. -/
theorem quad_dets' (s : Side N.faces.length) :
    0 < det2 (-T.lift s.1 s.2) (T.fD s) ∧ 0 < det2 (T.fD s) (T.lift s.1 (s.2 + 1)) := by
  have hγ := T.deck_det s
  constructor
  · rw [fD, ← T.deck_snd s, det2_deck hγ]; have := T.ccw (T.opp s).1 ((T.opp s).2 + 1)
    rwa [fin3_add11] at this
  · rw [fD, ← T.deck_fst s, det2_deck hγ]; have := T.ccw (T.opp s).1 ((T.opp s).2 + 2)
    rwa [fin3_add21] at this

theorem fD_lab' (s : Side N.faces.length) : lab (T.fD s) = T.vert ((T.opp s).1, (T.opp s).2 + 2) :=
  (T.deck_isDeck s).2 _ (T.prim _ _)

/-- The two faces at `s` as C2's triangles, for any `s` (self-glued allowed). -/
theorem old_quad' {u : Fin N.V → ℝ} {s : Side N.faces.length} (hSf : T.Strict u s.1)
    (hSg : T.Strict u (T.opp s).1) :
    Tri3 (T.len u (s.1, s.2 + 1)) (T.len u (s.1, s.2 + 2)) (T.len u s) ∧
    Tri3 (T.len u ((T.opp s).1, (T.opp s).2 + 1)) (T.len u ((T.opp s).1, (T.opp s).2 + 2)) (T.len u s) ∧
    T.ang u (s.1, s.2 + 2) + T.ang u ((T.opp s).1, (T.opp s).2 + 2) =
      angOpp (T.len u s) (T.len u (s.1, s.2 + 1)) (T.len u (s.1, s.2 + 2)) +
      angOpp (T.len u s) (T.len u ((T.opp s).1, (T.opp s).2 + 1)) (T.len u ((T.opp s).1, (T.opp s).2 + 2)) := by
  have t1 := T.tri3_rot hSf s.2
  have t2 := T.tri3_rot hSg (T.opp s).2
  simp only [Prod.mk.eta, T.len_opp'] at t1 t2
  refine ⟨t1.rot, t2.rot, ?_⟩
  rw [T.ang_rot', T.ang_rot']; simp only [Prod.mk.eta, T.len_opp']

/-- **Convexity at an off–off side** from the Delaunay condition (self-glued sides included). -/
theorem convex_off {u : Fin N.V → ℝ} {s : Side N.faces.length} (hSf : T.Strict u s.1)
    (hSg : T.Strict u (T.opp s).1) (hf : T.IsOff s.1) (hg : T.IsOff (T.opp s).1)
    (hLD : T.ang u (s.1, s.2 + 2) + T.ang u ((T.opp s).1, (T.opp s).2 + 2) ≤ π) :
    wt vinf u (T.vert ((T.opp s).1, (T.opp s).2 + 2)) ≤ T.faceQ u s.1 (T.fD s) := by
  obtain ⟨t1, t2, ha⟩ := T.old_quad' hSf hSg
  rw [ha, tilt_le_iff t1 t2] at hLD
  set X := T.lift s.1 s.2
  set Y := T.lift s.1 (s.2 + 1)
  set C := T.lift s.1 (s.2 + 2)
  set D := T.fD s
  have h1 : 0 < det2 X Y := T.ccw s.1 s.2
  have h2 : 0 < det2 Y C := by have := T.ccw s.1 (s.2 + 1); rwa [fin3_add11] at this
  have h3 : 0 < det2 C X := by have := T.ccw s.1 (s.2 + 2); rwa [fin3_add21] at this
  obtain ⟨k2, k3⟩ := T.quad_dets' s
  set eX := exp (u (lab X) / 2)
  set eY := exp (u (lab Y) / 2)
  set eC := exp (u (lab C) / 2)
  set eD := exp (u (lab D) / 2)
  -- the five lengths
  have le : T.len u s = det2 X Y * eX * eY := by rw [T.len_eps]; rfl
  have lp : T.len u (s.1, s.2 + 1) = det2 Y C * eY * eC := by
    rw [T.len_eps]; simp only [st, en, fin3_add11]; rfl
  have lq : T.len u (s.1, s.2 + 2) = det2 C X * eC * eX := by
    rw [T.len_eps]; simp only [st, en, fin3_add21]; rfl
  have hγ := T.deck_det s
  have lr : T.len u ((T.opp s).1, (T.opp s).2 + 1) = det2 (-X) D * eX * eD := by
    rw [T.len_eps]; simp only [st, en, fin3_add11]
    have a1 : lab (T.lift (T.opp s).1 ((T.opp s).2 + 1)) = lab X := T.lab_opp_en' s
    have a2 : lab (T.lift (T.opp s).1 ((T.opp s).2 + 2)) = lab D := (T.fD_lab' s).symm
    have a3 : det2 (-X) D = det2 (T.lift (T.opp s).1 ((T.opp s).2 + 1)) (T.lift (T.opp s).1 ((T.opp s).2 + 2)) := by
      simp only [X, D, fD]; rw [← T.deck_snd s, det2_deck hγ]
    rw [a1, a2, a3]
  have ls : T.len u ((T.opp s).1, (T.opp s).2 + 2) = det2 D Y * eD * eY := by
    rw [T.len_eps]; simp only [st, en, fin3_add21]
    have a1 : lab (T.lift (T.opp s).1 (T.opp s).2) = lab Y := T.lab_opp_st s
    have a2 : lab (T.lift (T.opp s).1 ((T.opp s).2 + 2)) = lab D := (T.fD_lab' s).symm
    have a3 : det2 D Y = det2 (T.lift (T.opp s).1 ((T.opp s).2 + 2)) (T.lift (T.opp s).1 (T.opp s).2) := by
      simp only [Y, D, fD]; rw [← T.deck_fst s, det2_deck hγ]
    rw [a1, a2, a3]
  rw [le, lp, lq, lr, ls] at hLD
  have key := convex_alg h1 h2 h3 (exp_pos (u (lab X) / 2)) (exp_pos (u (lab Y) / 2))
    (exp_pos (u (lab C) / 2)) (exp_pos (u (lab D) / 2)) (D := D)
  have wX : wt vinf u (T.vert (s.1, s.2)) = (eX ^ 2)⁻¹ := wt_eps u (hf _)
  have wY : wt vinf u (T.vert (s.1, s.2 + 1)) = (eY ^ 2)⁻¹ := wt_eps u (hf _)
  have wC : wt vinf u (T.vert (s.1, s.2 + 2)) = (eC ^ 2)⁻¹ := wt_eps u (hf _)
  have wD : wt vinf u (T.vert ((T.opp s).1, (T.opp s).2 + 2)) = (eD ^ 2)⁻¹ := by
    rw [← T.fD_lab' s]; exact wt_eps u (by rw [T.fD_lab' s]; exact hg _)
  rw [T.faceQ_rot u s.1 s.2, wX, wY, wC, wD]
  have hd1 : (0 : ℝ) < det2 X Y := by exact_mod_cast h1
  have hd2 : (0 : ℝ) < det2 Y C := by exact_mod_cast h2
  have hd3 : (0 : ℝ) < det2 C X := by exact_mod_cast h3
  have : 0 ≤ lagr X Y C (eX ^ 2)⁻¹ (eY ^ 2)⁻¹ (eC ^ 2)⁻¹ D - (eD ^ 2)⁻¹ := by
    rw [key]
    apply div_nonneg
    · exact mul_nonneg (by linarith) hd1.le
    · positivity
  linarith

theorem faceQ_off (u : Fin N.V → ℝ) {f : Fin N.faces.length} (hf : T.IsOff f) (Z : Z2) :
    T.faceQ u f Z = lagr (T.lift f 0) (T.lift f 1) (T.lift f 2) (exp (u (T.vert (f, 0)) / 2) ^ 2)⁻¹
      (exp (u (T.vert (f, 1)) / 2) ^ 2)⁻¹ (exp (u (T.vert (f, 2)) / 2) ^ 2)⁻¹ Z := by
  unfold faceQ; rw [wt_eps u (hf 0), wt_eps u (hf 1), wt_eps u (hf 2)]

theorem tri3_eps {u : Fin N.V → ℝ} {f : Fin N.faces.length} (hS : T.Strict u f) :
    Tri3 (det2 (T.lift f 0) (T.lift f 1) * exp (u (T.vert (f, 0)) / 2) * exp (u (T.vert (f, 1)) / 2))
      (det2 (T.lift f 1) (T.lift f 2) * exp (u (T.vert (f, 1)) / 2) * exp (u (T.vert (f, 2)) / 2))
      (det2 (T.lift f 2) (T.lift f 0) * exp (u (T.vert (f, 2)) / 2) * exp (u (T.vert (f, 0)) / 2)) := by
  have := T.tri3_rot hS 0
  simp only [len_eps, st, en] at this
  exact this

/-- **Positive definiteness** of a strict off face's form, on `Z2`. -/
theorem faceQ_pos {u : Fin N.V → ℝ} {f : Fin N.faces.length} (hf : T.IsOff f) (hS : T.Strict u f) {Z : Z2}
    (hZ : Z ≠ 0) : 0 < T.faceQ u f Z := by
  rw [T.faceQ_off u hf]
  exact lagr_pos (T.ccw f 0) (T.ccw f 1) (T.ccw f 2) (exp_pos _) (exp_pos _) (exp_pos _) (T.tri3_eps hS) hZ

/-- **Positive definiteness over `ℝ²`** of a strict off face's form. -/
theorem faceQ_posdef {u : Fin N.V → ℝ} {f : Fin N.faces.length} (hf : T.IsOff f) (hS : T.Strict u f) :
    ∃ a b c : ℝ, (∀ Z, T.faceQ u f Z = qf a b c Z) ∧ 0 < a ∧ 0 < c ∧ b ^ 2 < 4 * a * c := by
  obtain ⟨a, b, c, h, h'⟩ := lagr_posdef (T.ccw f 0) (T.ccw f 1) (T.ccw f 2) (exp_pos _) (exp_pos _) (exp_pos _)
    (T.tri3_eps hS)
  exact ⟨a, b, c, fun Z => by rw [T.faceQ_off u hf]; exact h Z, h'⟩

theorem faceQ_qf (u : Fin N.V → ℝ) (f : Fin N.faces.length) : ∃ a b c, ∀ Z, T.faceQ u f Z = qf a b c Z :=
  lagr_qf _ _ _ _ _ _

theorem faceQ_zero (u : Fin N.V → ℝ) (f : Fin N.faces.length) : T.faceQ u f 0 = 0 := by
  unfold faceQ lagr; simp [det2]

theorem faceQ_nonneg {u : Fin N.V → ℝ} {f : Fin N.faces.length} (hf : T.IsOff f) (hS : T.Strict u f) (Z : Z2) :
    0 ≤ T.faceQ u f Z := by
  by_cases hZ : Z = 0
  · rw [hZ, faceQ_zero]
  · exact (T.faceQ_pos hf hS hZ).le

theorem ccw2 (f : Fin N.faces.length) (i : Fin 3) : 0 < det2 (T.lift f (i + 1)) (T.lift f (i + 2)) := by
  have := T.ccw f (i + 1); rwa [fin3_add11] at this

theorem ccw3 (f : Fin N.faces.length) (i : Fin 3) : 0 < det2 (T.lift f (i + 2)) (T.lift f i) := by
  have := T.ccw f (i + 2); rwa [fin3_add21] at this

/-- The form takes the weight at each corner. -/
theorem faceQ_corner (u : Fin N.V → ℝ) (f : Fin N.faces.length) (i : Fin 3) :
    T.faceQ u f (T.lift f i) = wt vinf u (T.vert (f, i)) := by
  rw [T.faceQ_rot u f i]
  apply lagr_X0
  · rw [det2_comm]; exact neg_ne_zero.2 (T.ccw f i).ne'
  · exact (T.ccw3 f i).ne'

/-- The labels of the shared side, read from the neighbour. -/
theorem vert_opp0 (s : Side N.faces.length) : T.vert (T.opp s) = T.vert (s.1, s.2 + 1) := T.lab_opp_st s

theorem vert_opp1 (s : Side N.faces.length) : T.vert ((T.opp s).1, (T.opp s).2 + 1) = T.vert s := T.lab_opp_en' s

/-- A `vinf` neighbour of an off face has its `vinf` corner opposite the shared side. -/
theorem inf_corner {s : Side N.faces.length} (hf : T.IsOff s.1) (hg : ¬ T.IsOff (T.opp s).1) :
    T.vert ((T.opp s).1, (T.opp s).2 + 2) = vinf := by
  simp only [IsOff, not_forall, not_not] at hg
  obtain ⟨i, hi⟩ := hg
  rcases fin3_cases (T.opp s).2 i with h | h | h
  · rw [h, Prod.mk.eta, T.vert_opp0] at hi; exact absurd hi (hf _)
  · rw [h, T.vert_opp1] at hi; exact absurd hi (hf _)
  · rwa [h] at hi

theorem convex_inf {u : Fin N.V → ℝ} {s : Side N.faces.length} (hf : T.IsOff s.1) (hS : T.Strict u s.1)
    (hg : ¬ T.IsOff (T.opp s).1) :
    wt vinf u (T.vert ((T.opp s).1, (T.opp s).2 + 2)) ≤ T.faceQ u s.1 (T.fD s) := by
  rw [T.inf_corner hf hg, wt, if_pos rfl]
  exact T.faceQ_nonneg hf hS _

/-- **Convexity** at every side of an off face, under `Adm` and `LD`. -/
theorem convex {u : Fin N.V → ℝ} {r : ℝ} (hA : T.Adm u r) (hLD : T.LD u) {s : Side N.faces.length}
    (hf : T.IsOff s.1) : wt vinf u (T.vert ((T.opp s).1, (T.opp s).2 + 2)) ≤ T.faceQ u s.1 (T.fD s) := by
  by_cases hg : T.IsOff (T.opp s).1
  · exact T.convex_off (hA.1 _ hf) (hA.1 _ hg) hf hg (hLD s hf hg)
  · exact T.convex_inf hf (hA.1 _ hf) hg

/-- The neighbour's form, read in the chart of `s.1`. -/
theorem faceQ_opp (u : Fin N.V → ℝ) (s : Side N.faces.length) (W : Z2) :
    T.faceQ u (T.opp s).1 (T.deck (T.opp s) *ᵥ W) =
      lagr (T.lift s.1 (s.2 + 1)) (-T.lift s.1 s.2) (T.fD s) (wt vinf u (T.vert (s.1, s.2 + 1)))
        (wt vinf u (T.vert s)) (wt vinf u (T.vert ((T.opp s).1, (T.opp s).2 + 2))) W := by
  rw [T.faceQ_rot u _ (T.opp s).2, ← lagr_deck (T.deck_det s), T.deck_mulVec_opp, lagr_negZ, T.deck_fst,
    T.deck_snd, Prod.mk.eta, T.vert_opp0, T.vert_opp1]
  rfl

/-- **The step**: across a side with `W` beyond it, the neighbour's form is at most the face's. -/
theorem faceQ_step {u : Fin N.V → ℝ} {s : Side N.faces.length}
    (hconv : wt vinf u (T.vert ((T.opp s).1, (T.opp s).2 + 2)) ≤ T.faceQ u s.1 (T.fD s)) {W : Z2}
    (hB : Beyond (T.lift s.1 s.2) (T.lift s.1 (s.2 + 1)) W) :
    T.faceQ u (T.opp s).1 (T.deck (T.opp s) *ᵥ W) ≤ T.faceQ u s.1 W := by
  rw [T.faceQ_opp]
  set X := T.lift s.1 s.2
  set Y := T.lift s.1 (s.2 + 1)
  set D := T.fD s
  set w₀ := wt vinf u (T.vert (s.1, s.2 + 1))
  set w₁ := wt vinf u (T.vert s)
  set w₂ := wt vinf u (T.vert ((T.opp s).1, (T.opp s).2 + 2))
  obtain ⟨k2, k3⟩ := T.quad_dets' s
  have h1 : 0 < det2 X Y := T.ccw s.1 s.2
  have hXD : det2 X D < 0 := by have := k2; rw [det2_neg_left] at this; linarith
  have hYD : det2 Y D < 0 := by rw [det2_comm]; linarith
  have vY : lagr Y (-X) D w₀ w₁ w₂ Y = w₀ := by
    apply lagr_X0
    · rw [det2_neg_left]; exact neg_ne_zero.2 h1.ne'
    · exact k3.ne'
  have vX : lagr Y (-X) D w₀ w₁ w₂ X = w₁ := by
    rw [lagr_rot, ← lagr_negZ]
    apply lagr_X0
    · rw [det2_comm]; exact neg_ne_zero.2 k2.ne'
    · rw [det2_neg_right, det2_comm, neg_neg]; exact h1.ne'
  have fY : T.faceQ u s.1 Y = w₀ := T.faceQ_corner u s.1 (s.2 + 1)
  have fX : T.faceQ u s.1 X = w₁ := T.faceQ_corner u s.1 s.2
  have vD : lagr Y (-X) D w₀ w₁ w₂ D = w₂ := by
    rw [lagr_rot, lagr_rot]
    apply lagr_X0
    · exact hYD.ne
    · exact k2.ne'
  have hp := pencil (φ := T.faceQ u s.1) (φ' := lagr Y (-X) D w₀ w₁ w₂) h1.ne' hXD.ne hYD.ne
    (T.faceQ_qf u s.1) (lagr_qf _ _ _ _ _ _) (by rw [fX, vX]) (by rw [fY, vY]) W
  rw [vD] at hp
  have hB' : (0 : ℝ) < (det2 X W : ℝ) * det2 Y W := by exact_mod_cast hB
  have hXD' : (det2 X D : ℝ) < 0 := by exact_mod_cast hXD
  have hYD' : (det2 Y D : ℝ) < 0 := by exact_mod_cast hYD
  have : 0 ≤ (T.faceQ u s.1 D - w₂) * ((det2 X W : ℝ) * det2 Y W) / ((det2 X D : ℝ) * det2 Y D) := by
    apply div_nonneg
    · exact mul_nonneg (by linarith) hB'.le
    · nlinarith
  linarith

/-! ## The walk -/

/-- **A top side exists** when no corner is parallel to `W`. -/
theorem top_exists {f : Fin N.faces.length} {W : Z2} (h : ∀ k, det2 W (T.lift f k) ≠ 0) :
    ∃ i, Beyond (T.lift f i) (T.lift f (i + 1)) W := by
  have h' : ∀ k, det2 (T.lift f k) W ≠ 0 := fun k => by rw [det2_comm]; exact neg_ne_zero.2 (h k)
  rcases top_alg (h' 0) (h' 1) (h' 2) with c | c | c
  · exact ⟨0, c⟩
  · exact ⟨1, c⟩
  · exact ⟨2, c⟩

/-- **The top length grows** along the walk; the neighbour's top side is not the shared one. -/
theorem topLen_lt {s : Side N.faces.length} {W : Z2} (hB : Beyond (T.lift s.1 s.2) (T.lift s.1 (s.2 + 1)) W)
    {j : Fin 3} (hB' : Beyond (T.lift (T.opp s).1 j) (T.lift (T.opp s).1 (j + 1)) (T.deck (T.opp s) *ᵥ W)) :
    topLen (T.lift s.1 s.2) (T.lift s.1 (s.2 + 1)) W <
      topLen (T.lift (T.opp s).1 j) (T.lift (T.opp s).1 (j + 1)) (T.deck (T.opp s) *ᵥ W) := by
  have hγ := T.deck_det s
  rw [← beyond_deck hγ, T.deck_mulVec_opp] at hB'
  rw [← topLen_deck hγ (T.lift (T.opp s).1 j), T.deck_mulVec_opp]
  obtain ⟨k2, k3⟩ := T.quad_dets' s
  obtain ⟨g1, g2, g3⟩ := topLen_alg k2 k3 hB
  rcases fin3_cases (T.opp s).2 j with rfl | rfl | rfl
  · rw [T.deck_fst, T.deck_snd] at hB'; exact absurd hB' g3
  · rw [fin3_add11, T.deck_snd] at hB' ⊢; exact g1 hB'
  · rw [fin3_add21, T.deck_fst] at hB' ⊢; exact g2 hB'

/-- **Walk induction**: a property that holds at faces with a corner parallel to `W`, and passes back across
every top side, holds everywhere. Termination: the top length rises strictly and takes only finitely many values
`k / (a b)` above its starting value. -/
theorem walk_induction (Φ : Fin N.faces.length → Z2 → Prop)
    (hterm : ∀ f W k, det2 W (T.lift f k) = 0 → Φ f W)
    (hstep : ∀ f W i, (∀ k, det2 W (T.lift f k) ≠ 0) → Beyond (T.lift f i) (T.lift f (i + 1)) W →
      Φ (T.opp (f, i)).1 (T.deck (T.opp (f, i)) *ᵥ W) → Φ f W) (f : Fin N.faces.length) (W : Z2) : Φ f W := by
  classical
  by_cases h0 : ∃ k, det2 W (T.lift f k) = 0
  · obtain ⟨k, hk⟩ := h0; exact hterm f W k hk
  simp only [not_exists] at h0
  obtain ⟨i₀, hi₀⟩ := T.top_exists h0
  set ℓ₀ := topLen (T.lift f i₀) (T.lift f (i₀ + 1)) W
  have hℓ₀ : 0 < ℓ₀ := topLen_pos hi₀ (T.ccw f i₀)
  set K := univ.sup fun y : Side N.faces.length => (det2 (T.st y) (T.en y)).toNat
  set H := ⌊(K : ℝ) / ℓ₀⌋₊
  let val : Fin (K + 1) × Fin (H + 1) × Fin (H + 1) → ℝ := fun t => (t.1 : ℝ) / ((t.2.1 : ℝ) * (t.2.2 : ℝ))
  have htrip : ∀ g V j, Beyond (T.lift g j) (T.lift g (j + 1)) V →
      ℓ₀ ≤ topLen (T.lift g j) (T.lift g (j + 1)) V → ∃ t, val t = topLen (T.lift g j) (T.lift g (j + 1)) V := by
    intro g V j hB hℓ
    set X := T.lift g j
    set Y := T.lift g (j + 1)
    have hk : ((det2 X Y).toNat : ℝ) = det2 X Y := by
      have := T.toNat_det (g, j); simp only [st, en] at this
      rw [this, abs_of_pos]; exact_mod_cast T.ccw g j
    have hkK : (det2 X Y).toNat ≤ K :=
      Finset.le_sup (f := fun y : Side N.faces.length => (det2 (T.st y) (T.en y)).toNat) (mem_univ (g, j))
    have hpos : 0 < det2 V X * det2 V Y := by
      have e : det2 V X * det2 V Y = det2 X V * det2 Y V := by simp only [det2]; ring
      rw [e]; exact hB
    have hab : ((det2 V X).natAbs : ℝ) * (det2 V Y).natAbs = (det2 V X : ℝ) * det2 V Y := by
      have hp : (0 : ℝ) < (det2 V X : ℝ) * det2 V Y := by exact_mod_cast hpos
      rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, ← abs_mul, abs_of_pos hp]
    have ha1 : (1 : ℝ) ≤ (det2 V X).natAbs := by
      have : 0 < (det2 V X).natAbs := Int.natAbs_pos.2 (left_ne_zero_of_mul hpos.ne')
      exact_mod_cast this
    have hb1 : (1 : ℝ) ≤ (det2 V Y).natAbs := by
      have : 0 < (det2 V Y).natAbs := Int.natAbs_pos.2 (right_ne_zero_of_mul hpos.ne')
      exact_mod_cast this
    have hle : ((det2 V X).natAbs : ℝ) * (det2 V Y).natAbs ≤ K / ℓ₀ := by
      rw [le_div_iff₀ hℓ₀]
      have h1 : ℓ₀ * (((det2 V X).natAbs : ℝ) * (det2 V Y).natAbs) ≤ (det2 X Y : ℝ) := by
        have hp : (0 : ℝ) < ((det2 V X).natAbs : ℝ) * (det2 V Y).natAbs := by positivity
        unfold topLen at hℓ; rw [← hab, le_div_iff₀ hp] at hℓ; linarith
      have h2 : (det2 X Y : ℝ) ≤ K := by rw [← hk]; exact_mod_cast hkK
      nlinarith
    have haH : (det2 V X).natAbs ≤ H := Nat.le_floor (by nlinarith)
    have hbH : (det2 V Y).natAbs ≤ H := Nat.le_floor (by nlinarith)
    refine ⟨(⟨(det2 X Y).toNat, by omega⟩, ⟨(det2 V X).natAbs, by omega⟩, ⟨(det2 V Y).natAbs, by omega⟩), ?_⟩
    simp only [val, topLen]
    rw [hk, hab]
  suffices key : ∀ n, ∀ g V j, (∀ k, det2 V (T.lift g k) ≠ 0) → Beyond (T.lift g j) (T.lift g (j + 1)) V →
      ℓ₀ ≤ topLen (T.lift g j) (T.lift g (j + 1)) V →
      #(univ.filter fun t => topLen (T.lift g j) (T.lift g (j + 1)) V < val t) = n → Φ g V from
    key _ f W i₀ h0 hi₀ le_rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g V j hnt hB hℓ hn
  apply hstep g V j hnt hB
  by_cases ht : ∃ k, det2 (T.deck (T.opp (g, j)) *ᵥ V) (T.lift (T.opp (g, j)).1 k) = 0
  · obtain ⟨k, hk⟩ := ht; exact hterm _ _ k hk
  simp only [not_exists] at ht
  obtain ⟨j', hj'⟩ := T.top_exists ht
  have hlt := T.topLen_lt (s := (g, j)) hB hj'
  obtain ⟨t, htv⟩ := htrip _ _ j' hj' (by linarith)
  refine ih _ ?_ _ _ j' ht hj' (by linarith) rfl
  rw [← hn]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨t, by simp only [Finset.mem_filter, mem_univ, true_and]; rw [htv]; exact hlt, by simp [htv]⟩
  · intro τ; simp only [Finset.mem_filter, mem_univ, true_and]; intro h; linarith

/-! ## Support -/

/-- Global support: every face's form dominates the weights of all primitive vectors in its chart. -/
def Supported (u : Fin N.V → ℝ) : Prop := ∀ f W, Primitive W → wt vinf u (lab W) ≤ T.faceQ u f W

include T in
/-- Labels are even (given any side, `−1` is a product of decks). -/
theorem lab_neg (s : Side N.faces.length) {W : Z2} (hW : Primitive W) : lab (-W) = lab W := by
  have h := (T.deck_isDeck s).mul (T.deck_isDeck (T.opp s))
  rw [T.deck_mul_opp] at h
  have := h.2 W hW
  rwa [Matrix.neg_mulVec, Matrix.one_mulVec] at this

theorem faceQ_neg (u : Fin N.V → ℝ) (f : Fin N.faces.length) (Z : Z2) : T.faceQ u f (-Z) = T.faceQ u f Z :=
  lagr_negZ _ _ _ _ _ _ _

/-- **The form of a `vinf` face** is `det(P,·)² / r²`, `P` its `vinf` corner. -/
theorem faceQ_inf {u : Fin N.V → ℝ} {r : ℝ} (hu0 : u vinf = 0) (hA : T.Adm u r)
    {f : Fin N.faces.length} {k : Fin 3} (hk : T.vert (f, k) = vinf) (Z : Z2) :
    T.faceQ u f Z = (det2 (T.lift f k) Z : ℝ) ^ 2 / r ^ 2 := by
  set P := T.lift f k
  set Y := T.lift f (k + 1)
  set C := T.lift f (k + 2)
  have hY : T.vert (f, k + 1) ≠ vinf := fun h => fin3_ne_add1 k (T.oneInf f _ _ hk h)
  have hC : T.vert (f, k + 2) ≠ vinf := fun h => fin3_ne_add2 k (T.oneInf f _ _ hk h)
  have hP : lab P = vinf := hk
  have sp2 : T.IsSpoke (f, k + 2) := ⟨hC, by simp only [fin3_add21]; exact hk⟩
  have sp0 : T.IsSpoke (T.opp (f, k)) := ⟨by rw [T.vert_opp0]; exact hY, by rw [T.vert_opp1]; exact hk⟩
  have l2 : T.len u (f, k + 2) = r := hA.2 _ sp2
  have l0 : T.len u (f, k) = r := by rw [← T.len_opp']; exact hA.2 _ sp0
  set eY := exp (u (lab Y) / 2)
  set eC := exp (u (lab C) / 2)
  have r0 : r = det2 P Y * eY := by
    rw [← l0]; have := T.len_eps u (f, k); simp only [st, en] at this; rw [this]
    change _ * exp (u (lab P) / 2) * _ = _; rw [hP, hu0]; simp; rfl
  have r2 : r = det2 C P * eC := by
    rw [← l2]; have := T.len_eps u (f, k + 2); simp only [st, en, fin3_add21] at this; rw [this]
    change _ * _ * exp (u (lab P) / 2) = _; rw [hP, hu0]; simp; rfl
  have hPY : (0 : ℝ) < det2 P Y := by exact_mod_cast T.ccw f k
  have hCP : (0 : ℝ) < det2 C P := by exact_mod_cast T.ccw3 f k
  have wY : wt vinf u (T.vert (f, k + 1)) = (det2 P Y : ℝ) ^ 2 / r ^ 2 := by
    rw [wt_eps u hY, r0]; change (eY ^ 2)⁻¹ = _; field_simp
  have wC : wt vinf u (T.vert (f, k + 2)) = (det2 P C : ℝ) ^ 2 / r ^ 2 := by
    rw [wt_eps u hC, r2]; change (eC ^ 2)⁻¹ = _
    have : (det2 P C : ℝ) ^ 2 = (det2 C P : ℝ) ^ 2 := by rw [det2_comm]; push_cast; ring
    rw [this]; field_simp
  refine qf_eq_of_three (T.faceQ_qf u f) (sq_qf P r) (T.ccw f k).ne' (T.ccw2 f k).ne' (T.ccw3 f k).ne' ?_ ?_ ?_ Z
  · rw [T.faceQ_corner, hk, wt, if_pos rfl, show det2 P P = 0 by simp only [det2]; ring]; simp
  · rw [T.faceQ_corner, wY]
  · rw [T.faceQ_corner, wC]

/-- A `vinf` face is supported, by `PairMin`. -/
theorem supp_inf {u : Fin N.V → ℝ} {r : ℝ} (hu0 : u vinf = 0) (hr : 0 < r) (hA : T.Adm u r)
    (hmin : PairMin lab vinf u r) {f : Fin N.faces.length} {k : Fin 3} (hk : T.vert (f, k) = vinf) {W : Z2}
    (hW : Primitive W) : wt vinf u (lab W) ≤ T.faceQ u f W := by
  rw [T.faceQ_inf hu0 hA hk]
  by_cases hv : lab W = vinf
  · rw [wt, if_pos hv]; positivity
  have hm := hmin _ W (T.prim f k) hW hk hv
  rw [wt_eps u hv, le_div_iff₀ (by positivity)]
  set e := exp (u (lab W) / 2)
  have he : 0 < e := exp_pos _
  have h2 : r ^ 2 ≤ (det2 (T.lift f k) W : ℝ) ^ 2 * e ^ 2 := by
    have := pow_le_pow_left₀ hr.le hm 2; rw [mul_pow, sq_abs] at this; exact this
  have : (e ^ 2)⁻¹ * r ^ 2 ≤ (e ^ 2)⁻¹ * ((det2 (T.lift f k) W : ℝ) ^ 2 * e ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  rwa [mul_comm ((det2 (T.lift f k) W : ℝ) ^ 2), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at this

/-- **Global support** (W2). -/
theorem supported {u : Fin N.V → ℝ} {r : ℝ} (hu0 : u vinf = 0) (hr : 0 < r) (hA : T.Adm u r) (hLD : T.LD u)
    (hmin : PairMin lab vinf u r) : T.Supported u := by
  intro f W
  refine T.walk_induction (fun f W => Primitive W → wt vinf u (lab W) ≤ T.faceQ u f W) ?_ ?_ f W
  · intro f W k hk hW
    rcases Primitive.peq_of_det2_eq_zero hW (T.prim f k) hk with h | h
    · rw [h, T.faceQ_corner]; exact le_rfl
    · rw [h, T.faceQ_neg, T.faceQ_corner, T.lab_neg (f, k) (T.prim f k)]; exact le_rfl
  · intro f W i _ hB ih hW
    by_cases hf : T.IsOff f
    · have hδ := T.deck_isDeck (T.opp (f, i))
      have h1 := ih (hW.mulVec hδ.1)
      rw [hδ.2 W hW] at h1
      exact h1.trans (T.faceQ_step (T.convex hA hLD (s := (f, i)) hf) hB)
    · simp only [IsOff, not_forall, not_not] at hf
      obtain ⟨k, hk⟩ := hf
      exact T.supp_inf hu0 hr hA hmin hk hW

/-! ## Spokes at equality -/

theorem deck_opp_mul (s : Side N.faces.length) : T.deck (T.opp s) * T.deck s = -1 := by
  have := T.deck_mul_opp (T.opp s); rwa [T.opp_opp] at this

/-- The neighbour's corners, in its own chart, from the face's. -/
theorem lift_opp_snd (s : Side N.faces.length) :
    T.lift (T.opp s).1 ((T.opp s).2 + 1) = T.deck (T.opp s) *ᵥ T.lift s.1 s.2 := by
  have h := congrArg (T.deck (T.opp s) *ᵥ ·) (T.deck_snd s)
  simp only [Matrix.mulVec_mulVec, T.deck_opp_mul, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg] at h
  exact neg_inj.1 h

theorem lift_opp_fst (s : Side N.faces.length) :
    T.lift (T.opp s).1 (T.opp s).2 = -(T.deck (T.opp s) *ᵥ T.lift s.1 (s.2 + 1)) := by
  have h := congrArg (T.deck (T.opp s) *ᵥ ·) (T.deck_fst s)
  simp only [Matrix.mulVec_mulVec, T.deck_opp_mul, Matrix.neg_mulVec, Matrix.one_mulVec] at h
  rw [← h, neg_neg]

/-- The pencil across a side: the face's form minus the neighbour's, read in the face's chart. -/
theorem step_pencil (u : Fin N.V → ℝ) (s : Side N.faces.length) {V : Z2}
    (hXV : det2 (T.lift s.1 s.2) V ≠ 0) (hYV : det2 (T.lift s.1 (s.2 + 1)) V ≠ 0) (W : Z2) :
    T.faceQ u s.1 W - T.faceQ u (T.opp s).1 (T.deck (T.opp s) *ᵥ W) =
      (T.faceQ u s.1 V - T.faceQ u (T.opp s).1 (T.deck (T.opp s) *ᵥ V)) *
        ((det2 (T.lift s.1 s.2) W : ℝ) * det2 (T.lift s.1 (s.2 + 1)) W) /
        ((det2 (T.lift s.1 s.2) V : ℝ) * det2 (T.lift s.1 (s.2 + 1)) V) := by
  simp only [T.faceQ_opp]
  set X := T.lift s.1 s.2
  set Y := T.lift s.1 (s.2 + 1)
  set D := T.fD s
  obtain ⟨k2, k3⟩ := T.quad_dets' s
  have h1 : 0 < det2 X Y := T.ccw s.1 s.2
  have hYD : det2 Y D < 0 := by rw [det2_comm]; linarith
  refine pencil h1.ne' hXV hYV (T.faceQ_qf u s.1) (lagr_qf _ _ _ _ _ _) ?_ ?_ W
  · rw [T.faceQ_corner, lagr_rot, ← lagr_negZ, lagr_X0]
    · rw [det2_comm]; exact neg_ne_zero.2 k2.ne'
    · rw [det2_neg_right, det2_comm, neg_neg]; exact h1.ne'
  · rw [T.faceQ_corner, lagr_X0]
    · rw [det2_neg_left]; exact neg_ne_zero.2 h1.ne'
    · exact k3.ne'

/-- The `vinf` corner of a neighbour across a side with both ends off `vinf`. -/
theorem inf_corner' {s : Side N.faces.length} (h0 : T.vert s ≠ vinf) (h1 : T.vert (s.1, s.2 + 1) ≠ vinf)
    (hg : ¬ T.IsOff (T.opp s).1) : T.vert ((T.opp s).1, (T.opp s).2 + 2) = vinf := by
  simp only [IsOff, not_forall, not_not] at hg
  obtain ⟨i, hi⟩ := hg
  rcases fin3_cases (T.opp s).2 i with h | h | h
  · rw [h, Prod.mk.eta, T.vert_opp0] at hi; exact absurd hi h1
  · rw [h, T.vert_opp1] at hi; exact absurd hi h0
  · rwa [h] at hi

/-- **The strict step** across the `E°` side of a `vinf` face. -/
theorem step_strict {u : Fin N.V → ℝ} {r : ℝ} (hu0 : u vinf = 0) (hr : 0 < r) (hA : T.Adm u r)
    {f : Fin N.faces.length} {k : Fin 3} (hk : T.vert (f, k) = vinf) {W : Z2}
    (hB : Beyond (T.lift f (k + 1)) (T.lift f (k + 1 + 1)) W) :
    T.faceQ u (T.opp (f, k + 1)).1 (T.deck (T.opp (f, k + 1)) *ᵥ W) < T.faceQ u f W := by
  set s : Side N.faces.length := (f, k + 1)
  set P := T.lift f k
  set Y := T.lift f (k + 1)
  set C := T.lift f (k + 1 + 1)
  have hPY : 0 < det2 P Y := T.ccw f k
  have hCP : 0 < det2 C P := by have := T.ccw3 f k; rwa [← fin3_add11] at this
  have hYP : det2 Y P < 0 := by rw [det2_comm]; linarith
  have hp := T.step_pencil u s (V := P) hYP.ne hCP.ne' W
  have hP0 : T.faceQ u f P = 0 := by rw [T.faceQ_corner, hk, wt, if_pos rfl]
  have hδ := T.deck_isDeck (T.opp s)
  have hPp : Primitive P := T.prim f k
  have hδP : T.deck (T.opp s) *ᵥ P ≠ 0 := fun h => by
    have := (hPp.mulVec hδ.1); rw [h] at this; simp [Primitive] at this
  have hY : T.vert s ≠ vinf := fun h => fin3_ne_add1 k (T.oneInf f _ _ hk h)
  have hC : T.vert (s.1, s.2 + 1) ≠ vinf := fun h => by
    simp only [s, fin3_add11] at h; exact fin3_ne_add2 k (T.oneInf f _ _ hk h)
  have hQP : 0 < T.faceQ u (T.opp s).1 (T.deck (T.opp s) *ᵥ P) := by
    by_cases hg : T.IsOff (T.opp s).1
    · exact T.faceQ_pos hg (hA.1 _ hg) hδP
    · have hm := T.inf_corner' hY hC hg
      rw [T.faceQ_inf hu0 hA hm]
      have hγ := T.deck_det s
      have e : det2 (T.lift (T.opp s).1 ((T.opp s).2 + 2)) (T.deck (T.opp s) *ᵥ P) = -det2 (T.fD s) P := by
        rw [← det2_deck hγ, T.deck_mulVec_opp, det2_neg_right]; rfl
      rw [e]
      have hD0 : det2 (T.fD s) P ≠ 0 := by
        intro h0
        obtain ⟨k2, k3⟩ := T.quad_dets' s
        have hDp : Primitive (T.fD s) := (T.prim _ _).mulVec hγ
        have hBD : 0 < det2 Y (T.fD s) * det2 C (T.fD s) := by
          have a1 : det2 Y (T.fD s) < 0 := by have := k2; rw [det2_neg_left] at this; linarith
          have a2 : det2 C (T.fD s) < 0 := by rw [det2_comm]; have := k3; simp only [s, fin3_add11] at this ⊢; linarith
          exact mul_pos_of_neg_of_neg a1 a2
        rcases Primitive.peq_of_det2_eq_zero hDp hPp h0 with h | h
        · rw [h] at hBD; nlinarith
        · rw [h, det2_neg_right, det2_neg_right] at hBD; nlinarith
      have : ((-det2 (T.fD s) P : ℤ) : ℝ) ≠ 0 := by push_cast; exact neg_ne_zero.2 (by exact_mod_cast hD0)
      exact div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 this))) (by positivity)
  rw [hP0] at hp
  have hB' : (0 : ℝ) < (det2 Y W : ℝ) * det2 C W := by exact_mod_cast hB
  have hYP' : (det2 Y P : ℝ) < 0 := by exact_mod_cast hYP
  have hCP' : (0 : ℝ) < det2 C P := by exact_mod_cast hCP
  have : 0 < (0 - T.faceQ u (T.opp s).1 (T.deck (T.opp s) *ᵥ P)) * ((det2 Y W : ℝ) * det2 C W) /
      ((det2 Y P : ℝ) * det2 C P) := by
    apply div_pos_of_neg_of_neg
    · nlinarith
    · nlinarith
  linarith

/-- Every vector is carried by a product of decks onto a line through a corner. -/
theorem find_corner (f : Fin N.faces.length) (W : Z2) :
    ∃ (g : Matrix (Fin 2) (Fin 2) ℤ) (f' : Fin N.faces.length) (k : Fin 3),
      IsDeck lab g ∧ det2 (g *ᵥ W) (T.lift f' k) = 0 :=
  T.walk_induction (fun _ W => ∃ (g : Matrix (Fin 2) (Fin 2) ℤ) (f' : Fin N.faces.length) (k : Fin 3),
      IsDeck lab g ∧ det2 (g *ᵥ W) (T.lift f' k) = 0)
    (fun f _ k hk => ⟨1, f, k, IsDeck.one lab, by rw [Matrix.one_mulVec]; exact hk⟩)
    (fun f _ i _ _ ⟨g, f', k, hg, h⟩ => ⟨g * T.deck (T.opp (f, i)), f', k, hg.mul (T.deck_isDeck _), by
      rw [← Matrix.mulVec_mulVec]; exact h⟩) f W

/-- The walk from a `vinf` face toward a point at distance exactly `r` ends at a spoke. -/
theorem spoke_walk {u : Fin N.V → ℝ} {r : ℝ} (hu0 : u vinf = 0) (hr : 0 < r) (hA : T.Adm u r) (hLD : T.LD u)
    (hmin : PairMin lab vinf u r) (f : Fin N.faces.length) (W : Z2) :
    ∀ k, T.vert (f, k) = vinf → Primitive W → lab W ≠ vinf →
      |(det2 (T.lift f k) W : ℝ)| * exp (u (lab W) / 2) = r → ∃ s, T.IsSpoke s ∧ T.vert s = lab W := by
  refine T.walk_induction (fun f W => ∀ k, T.vert (f, k) = vinf → Primitive W → lab W ≠ vinf →
      |(det2 (T.lift f k) W : ℝ)| * exp (u (lab W) / 2) = r → ∃ s, T.IsSpoke s ∧ T.vert s = lab W) ?_ ?_ f W
  · intro f W j hj k hk hW hWv _
    have hlab : lab W = T.vert (f, j) := by
      rcases Primitive.peq_of_det2_eq_zero hW (T.prim f j) hj with h | h
      · rw [h]; rfl
      · rw [h, T.lab_neg (f, j) (T.prim f j)]; rfl
    rcases fin3_cases k j with rfl | rfl | rfl
    · exact absurd (hlab.trans hk) hWv
    · exact ⟨T.opp (f, k), ⟨by rw [T.vert_opp0, ← hlab]; exact hWv, by rw [T.vert_opp1]; exact hk⟩,
        by rw [T.vert_opp0, hlab]⟩
    · exact ⟨(f, k + 2), ⟨by rw [← hlab]; exact hWv, by simp only [fin3_add21]; exact hk⟩, hlab.symm⟩
  · intro f W i _ hB ih k hk hW hWv heq
    have hδ := T.deck_isDeck (T.opp (f, i))
    have hδW : lab (T.deck (T.opp (f, i)) *ᵥ W) = lab W := hδ.2 W hW
    rcases fin3_cases k i with h | rfl | rfl
    · subst i
      have := ih ((T.opp (f, k)).2 + 1) (by rw [T.vert_opp1]; exact hk) (hW.mulVec hδ.1) (by rw [hδW]; exact hWv)
        (by rw [T.lift_opp_snd, det2_deck hδ.1, hδW]; exact heq)
      rwa [hδW] at this
    · exfalso
      have h1 := T.step_strict hu0 hr hA hk hB
      have h2 := T.supported hu0 hr hA hLD hmin (T.opp (f, k + 1)).1 _ (hW.mulVec hδ.1)
      rw [hδW] at h2
      have hd : (det2 (T.lift f k) W : ℝ) ≠ 0 := fun h => by rw [h] at heq; simp at heq; linarith
      have h3 : T.faceQ u f W = wt vinf u (lab W) := by
        rw [T.faceQ_inf hu0 hA hk, wt_eps u hWv, ← heq, mul_pow, sq_abs]
        field_simp
      linarith
    · have hv : T.vert ((T.opp (f, k + 2)).1, (T.opp (f, k + 2)).2) = vinf := by
        rw [Prod.mk.eta, T.vert_opp0]; simp only [fin3_add21]; exact hk
      have := ih (T.opp (f, k + 2)).2 hv (hW.mulVec hδ.1) (by rw [hδW]; exact hWv)
        (by rw [T.lift_opp_fst, det2_neg_left, det2_deck hδ.1, hδW]; simp only [fin3_add21]; push_cast
            rw [abs_neg]; exact heq)
      rwa [hδW] at this

/-- **Spokes at equality** (W3): a pair (`vinf` point, other point) at lambda length exactly `r` names the far end
of a spoke. -/
theorem spoke_of_eq {u : Fin N.V → ℝ} {r : ℝ} (hu0 : u vinf = 0) (hr : 0 < r) (hA : T.Adm u r) (hLD : T.LD u)
    (hmin : PairMin lab vinf u r) (f₀ : Fin N.faces.length) {P Z : Z2} (hP : Primitive P) (hZ : Primitive Z)
    (hPv : lab P = vinf) (hZv : lab Z ≠ vinf) (heq : |(det2 P Z : ℝ)| * exp (u (lab Z) / 2) = r) :
    ∃ s, T.IsSpoke s ∧ T.vert s = lab Z := by
  obtain ⟨g, f', k, hg, hk⟩ := T.find_corner f₀ P
  have hlabZ : lab (g *ᵥ Z) = lab Z := hg.2 Z hZ
  have hpe := Primitive.peq_of_det2_eq_zero (hP.mulVec hg.1) (T.prim f' k) hk
  have hkv : T.vert (f', k) = vinf := by
    change lab (T.lift f' k) = vinf
    rcases hpe with h | h
    · rw [← h, hg.2 P hP, hPv]
    · rw [← T.lab_neg (f', k) (T.prim f' k), ← h, hg.2 P hP, hPv]
  have hdet : |(det2 (T.lift f' k) (g *ᵥ Z) : ℝ)| = |(det2 P Z : ℝ)| := by
    rcases hpe with h | h
    · rw [← h, det2_deck hg.1]
    · rw [show T.lift f' k = -(g *ᵥ P) by rw [h, neg_neg], det2_neg_left, det2_deck hg.1]; push_cast
      rw [abs_neg]
  have := T.spoke_walk hu0 hr hA hLD hmin f' (g *ᵥ Z) k hkv (hZ.mulVec hg.1) (by rw [hlabZ]; exact hZv)
    (by rw [hdet, hlabZ]; exact heq)
  rwa [hlabZ] at this

end ITri

end IdealPrime.Core
