import Mathlib
import Lob.Net

/-!
# The discrete conformal packet: angles, the cotangent Laplacian, the energy

Blueprint nodes D1, D2, D5 (G1 spec `notes/g1-specs/2026-10-17-fixedsep-discrete.md`, revised
after the G1 audit). For any finite list of triangles (`N : Net`; only `N.V`, `N.faces`,
`N.faceVertex`, `N.adjB` are used) and rows `q : Fin N.V → ℝ`:

* edge `ab` of a face has the product length `exp (q a + q b)`; `angle q f j` is the angle at
  corner `j` (law of cosines), opposite the edge from corner `j + 1` to corner `j + 2`;
* `angleExcess q v` is the angle sum at `v` minus `2π` (the proof's `F`);
* `lap q φ` is `A φ` for `A = −DF(q)` (cotangent weights): `hasDerivAt_angleExcess`;
* `energy q φ = ∑ v, lap q φ v * φ v` (`lap_pairing`) is a sum of local energies, each bounding
  the squared differences of `φ` on its face by `energyFormT / τ²` under a sine margin `τ`
  (`sq_sub_le_energyFormT`, the proof's (35));
* triangle balance (the proof's (1)): `dualLe_angleExcess_of_balance`.

Angles are unsigned; the orientation of faces is not used, checked or changed.
-/

namespace FixedSep

open Real

noncomputable section

/-! ## Triangles -/

/-- The angle opposite side `a` in a triangle with sides `a, b, c` (law of cosines). -/
def triAngle (a b c : ℝ) : ℝ := Real.arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c))

/-- Heron's quantity `K = 4 · area = √((a+b+c)(−a+b+c)(a−b+c)(a+b−c))`. -/
def heronK (a b c : ℝ) : ℝ := √((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c))

/-- The cotangent of `triAngle a b c`, algebraically (`cot_triAngle`). -/
def triCot (a b c : ℝ) : ℝ := (b ^ 2 + c ^ 2 - a ^ 2) / heronK a b c

/-- Positive sides with the three strict triangle inequalities. -/
def TriStrict (a b c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a < b + c ∧ b < c + a ∧ c < a + b

theorem TriStrict.rot {a b c : ℝ} (h : TriStrict a b c) : TriStrict b c a := by
  obtain ⟨ha, hb, hc, h1, h2, h3⟩ := h
  exact ⟨hb, hc, ha, h2, h3, h1⟩

theorem heron_prod_pos {a b c : ℝ} (h : TriStrict a b c) :
    0 < (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
  obtain ⟨ha, hb, hc, h1, h2, h3⟩ := h
  have : 0 < -a + b + c := by linarith
  have : 0 < a - b + c := by linarith
  have : 0 < a + b - c := by linarith
  positivity

theorem heronK_pos {a b c : ℝ} (h : TriStrict a b c) : 0 < heronK a b c :=
  Real.sqrt_pos.2 (heron_prod_pos h)

theorem heronK_sq {a b c : ℝ} (h : TriStrict a b c) :
    heronK a b c ^ 2 = 2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - a ^ 4 - b ^ 4
      - c ^ 4 := by
  rw [heronK, Real.sq_sqrt (heron_prod_pos h).le]
  ring

theorem heronK_rot (a b c : ℝ) : heronK b c a = heronK a b c := by
  unfold heronK
  congr 1
  ring

/-- The law-of-cosines quotient lies strictly between `−1` and `1`. -/
theorem triX_bounds {a b c : ℝ} (h : TriStrict a b c) :
    -1 < (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) ∧ (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) < 1 := by
  obtain ⟨ha, hb, hc, h1, h2, h3⟩ := h
  have hbc : 0 < 2 * b * c := by positivity
  constructor
  · rw [lt_div_iff₀ hbc]
    nlinarith
  · rw [div_lt_iff₀ hbc]
    nlinarith

theorem one_sub_triX_sq {a b c : ℝ} (h : TriStrict a b c) :
    1 - ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)) ^ 2 = (heronK a b c / (2 * b * c)) ^ 2 := by
  obtain ⟨ha, hb, hc, -⟩ := id h
  rw [div_pow, div_pow, heronK_sq h]
  field_simp
  ring

theorem cos_triAngle {a b c : ℝ} (h : TriStrict a b c) :
    Real.cos (triAngle a b c) = (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) :=
  Real.cos_arccos (triX_bounds h).1.le (triX_bounds h).2.le

theorem sin_triAngle {a b c : ℝ} (h : TriStrict a b c) :
    Real.sin (triAngle a b c) = heronK a b c / (2 * b * c) := by
  obtain ⟨ha, hb, hc, -⟩ := id h
  rw [triAngle, Real.sin_arccos, one_sub_triX_sq h,
    Real.sqrt_sq (div_nonneg (heronK_pos h).le (by positivity))]

theorem sin_triAngle_pos {a b c : ℝ} (h : TriStrict a b c) : 0 < Real.sin (triAngle a b c) := by
  obtain ⟨ha, hb, hc, -⟩ := id h
  rw [sin_triAngle h]
  exact div_pos (heronK_pos h) (by positivity)

theorem cot_triAngle {a b c : ℝ} (h : TriStrict a b c) :
    Real.cot (triAngle a b c) = triCot a b c := by
  obtain ⟨ha, hb, hc, -⟩ := id h
  have hK := heronK_pos h
  rw [Real.cot_eq_cos_div_sin, cos_triAngle h, sin_triAngle h, triCot]
  field_simp

theorem triAngle_nonneg (a b c : ℝ) : 0 ≤ triAngle a b c := Real.arccos_nonneg _

theorem triAngle_le_pi (a b c : ℝ) : triAngle a b c ≤ π := Real.arccos_le_pi _

/-- Positive sine forces the strict triangle inequalities. -/
theorem triStrict_of_sin_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : 0 < Real.sin (triAngle a b c)) : TriStrict a b c := by
  rw [triAngle, Real.sin_arccos, Real.sqrt_pos, sub_pos, sq_lt_one_iff_abs_lt_one,
    abs_lt] at hs
  obtain ⟨hlo, hhi⟩ := hs
  have hbc : 0 < 2 * b * c := by positivity
  rw [lt_div_iff₀ hbc] at hlo
  rw [div_lt_iff₀ hbc] at hhi
  refine ⟨ha, hb, hc, ?_, ?_, ?_⟩ <;> nlinarith

/-- The three angles of a strict triangle sum to `π`. -/
theorem triAngle_add_add {a b c : ℝ} (h : TriStrict a b c) :
    triAngle a b c + triAngle b c a + triAngle c a b = π := by
  have h' := h.rot
  have h'' := h'.rot
  obtain ⟨ha, hb, hc, -⟩ := id h
  have hK := heronK_pos h
  have hK' : heronK b c a = heronK a b c := heronK_rot a b c
  have hK2 := heronK_sq h
  -- cos (α + β) = − cos γ and sin (α + β) > 0
  have hcos : Real.cos (triAngle a b c + triAngle b c a) = -Real.cos (triAngle c a b) := by
    rw [Real.cos_add, cos_triAngle h, cos_triAngle h', cos_triAngle h'', sin_triAngle h,
      sin_triAngle h', hK']
    field_simp
    linear_combination (-1) * hK2
  have hsin : 0 < Real.sin (triAngle a b c + triAngle b c a) := by
    rw [Real.sin_add, cos_triAngle h, cos_triAngle h', sin_triAngle h, sin_triAngle h', hK']
    have : heronK a b c / (2 * b * c) * ((c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a)) +
        (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) * (heronK a b c / (2 * c * a)) =
        heronK a b c / (2 * a * b) := by
      field_simp
      ring
    rw [this]
    positivity
  have hlt : triAngle a b c + triAngle b c a < π := by
    by_contra hge
    push Not at hge
    have h0 : 0 ≤ triAngle a b c + triAngle b c a - π := by linarith
    have h1 : triAngle a b c + triAngle b c a - π ≤ π := by
      linarith [triAngle_le_pi a b c, triAngle_le_pi b c a]
    have := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
    rw [Real.sin_sub_pi] at this
    linarith
  have hsum : triAngle a b c + triAngle b c a = π - triAngle c a b := by
    have e1 := Real.arccos_cos (add_nonneg (triAngle_nonneg a b c) (triAngle_nonneg b c a))
      hlt.le
    rw [hcos, Real.arccos_neg, triAngle, Real.arccos_cos (Real.arccos_nonneg _)
      (Real.arccos_le_pi _)] at e1
    rw [← e1, triAngle]
  linarith

theorem triAngle_smul {t : ℝ} (ht : 0 < t) (a b c : ℝ) :
    triAngle (t * a) (t * b) (t * c) = triAngle a b c := by
  unfold triAngle
  congr 1
  have : (t * b) ^ 2 + (t * c) ^ 2 - (t * a) ^ 2 = t ^ 2 * (b ^ 2 + c ^ 2 - a ^ 2) := by ring
  rw [this, show 2 * (t * b) * (t * c) = t ^ 2 * (2 * b * c) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')]

end

end FixedSep

/-! ## Face angles, the angle excess, the Laplacian and the energy -/

namespace Net

noncomputable section

open Real

variable (N : Net)

/-- The side opposite corner `j` of face `f` for the row `q`: `exp (q y + q z)` for the
corners `y = j + 1`, `z = j + 2`. -/
def side (q : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) : ℝ :=
  Real.exp (q (N.faceVertex f (j + 1)) + q (N.faceVertex f (j + 2)))

/-- The angle at corner `j` of face `f` for the product lengths `exp (q a + q b)`: opposite the
edge from corner `j + 1` to corner `j + 2`. -/
def angle (q : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) : ℝ :=
  FixedSep.triAngle (Real.exp (q (N.faceVertex f (j + 1)) + q (N.faceVertex f (j + 2))))
    (Real.exp (q (N.faceVertex f (j + 2)) + q (N.faceVertex f j)))
    (Real.exp (q (N.faceVertex f j) + q (N.faceVertex f (j + 1))))

/-- The angle sum at `v` minus `2π` (the proof's `F`). -/
def angleExcess (q : Fin N.V → ℝ) (v : Fin N.V) : ℝ :=
  (N.faces.map fun f => ∑ j, if N.faceVertex f j = v then N.angle q f j else 0).sum - 2 * π

/-- The derivative of `angle · f j` along `φ` (`hasDerivAt_angle`). -/
def angleD (q φ : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) : ℝ :=
  Real.cot (N.angle q f (j + 2)) * (φ (N.faceVertex f (j + 1)) - φ (N.faceVertex f j)) +
    Real.cot (N.angle q f (j + 1)) * (φ (N.faceVertex f (j + 2)) - φ (N.faceVertex f j))

/-- `A φ` for `A = −DF(q)`, the cotangent Laplacian. -/
def lap (q φ : Fin N.V → ℝ) (v : Fin N.V) : ℝ :=
  -(N.faces.map fun f => ∑ j, if N.faceVertex f j = v then N.angleD q φ f j else 0).sum

/-- The local energy form of face `f`: each edge weighted by the cotangent of the opposite
angle. -/
def energyFormT (q φ ψ : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) : ℝ :=
  ∑ j, Real.cot (N.angle q f j) * (φ (N.faceVertex f (j + 1)) - φ (N.faceVertex f (j + 2))) *
    (ψ (N.faceVertex f (j + 1)) - ψ (N.faceVertex f (j + 2)))

/-- The energy form `φᵀ A ψ` (`lap_pairing`). -/
def energyForm (q φ ψ : Fin N.V → ℝ) : ℝ := (N.faces.map (N.energyFormT q φ ψ)).sum

/-- The energy `D(φ) = φᵀ A φ` at the reference row `q`. -/
def energy (q φ : Fin N.V → ℝ) : ℝ := N.energyForm q φ φ

/-- Rows vanishing off the free vertices. -/
def FreeRow (free : Finset (Fin N.V)) (φ : Fin N.V → ℝ) : Prop := ∀ v, v ∉ free → φ v = 0

/-- `‖x‖_{D*} ≤ M`: the dual bound over free rows, stated as a bound. -/
def DualLe (free : Finset (Fin N.V)) (q x : Fin N.V → ℝ) (M : ℝ) : Prop :=
  ∀ φ, N.FreeRow free φ → ∑ v, x v * φ v ≤ M * √(N.energy q φ)

/-- Every angle of every face has sine at least `τ`. -/
def SineMargin (q : Fin N.V → ℝ) (τ : ℝ) : Prop :=
  ∀ f ∈ N.faces, ∀ j, τ ≤ Real.sin (N.angle q f j)

/-- Every free vertex is joined by an edge path to a vertex that is not free. -/
def PinnedConnected (free : Finset (Fin N.V)) : Prop :=
  ∀ v ∈ free, ∃ p, p ∉ free ∧ Relation.ReflTransGen (fun a b => N.adjB a b = true) v p

/-- `R(φ) = F(q + φ) − F(q) + A φ`. -/
def remainder (q φ : Fin N.V → ℝ) (v : Fin N.V) : ℝ :=
  N.angleExcess (q + φ) v - N.angleExcess q v + N.lap q φ v

end

end Net

namespace FixedSep

open Real Net

variable {N : Net}

theorem fin3_add_one_add_one (j : Fin 3) : j + 1 + 1 = j + 2 := by revert j; decide
theorem fin3_add_one_add_two (j : Fin 3) : j + 1 + 2 = j := by revert j; decide
theorem fin3_add_two_add_one (j : Fin 3) : j + 2 + 1 = j := by revert j; decide
theorem fin3_add_two_add_two (j : Fin 3) : j + 2 + 2 = j + 1 := by revert j; decide

/-- A sum over the three corners, starting at any corner. -/
theorem sum_fin3_rot (g : Fin 3 → ℝ) (j : Fin 3) : ∑ k, g k = g j + g (j + 1) + g (j + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases j
  · rfl
  · simp only [Fin.mk_one, Fin.isValue]
    rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    ring

theorem side_pos (q : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    0 < N.side q f j := Real.exp_pos _

theorem angle_eq_side (q : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    N.angle q f j = triAngle (N.side q f j) (N.side q f (j + 1)) (N.side q f (j + 2)) := by
  simp only [Net.angle, Net.side, fin3_add_one_add_one, fin3_add_one_add_two,
    fin3_add_two_add_one, fin3_add_two_add_two]

theorem TriStrict.rot_iff {a b c : ℝ} : TriStrict a b c ↔ TriStrict b c a :=
  ⟨TriStrict.rot, fun h => h.rot.rot⟩

/-- Strictness of a face does not depend on the starting corner. -/
theorem triStrict_side_iff (q : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    TriStrict (N.side q f j) (N.side q f (j + 1)) (N.side q f (j + 2)) ↔
      TriStrict (N.side q f 0) (N.side q f 1) (N.side q f 2) := by
  fin_cases j
  · rfl
  · show TriStrict (N.side q f 1) (N.side q f 2) (N.side q f 0) ↔ _
    exact TriStrict.rot_iff.symm
  · show TriStrict (N.side q f 2) (N.side q f 0) (N.side q f 1) ↔ _
    exact TriStrict.rot_iff

/-- Strictness from one corner (D1 item 2): a positive sine at one corner of a face gives the
strict triangle inequalities, hence positive sines at all corners. -/
theorem sin_angle_pos_iff (q : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    0 < Real.sin (N.angle q f j) ↔ TriStrict (N.side q f 0) (N.side q f 1) (N.side q f 2) := by
  rw [angle_eq_side, ← triStrict_side_iff q f j]
  exact ⟨triStrict_of_sin_pos (side_pos q f j) (side_pos q f _) (side_pos q f _),
    sin_triAngle_pos⟩

theorem sin_angle_pos_of_pos {q : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V} {j : Fin 3}
    (h : 0 < Real.sin (N.angle q f j)) (k : Fin 3) : 0 < Real.sin (N.angle q f k) :=
  (sin_angle_pos_iff q f k).2 ((sin_angle_pos_iff q f j).1 h)

/-- The angles of a face with one positive sine sum to `π` (D1 item 3). -/
theorem angle_sum {q : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (h : 0 < Real.sin (N.angle q f 0)) : ∑ j, N.angle q f j = π := by
  have hs := (sin_angle_pos_iff q f 0).1 h
  rw [Fin.sum_univ_three, angle_eq_side, angle_eq_side, angle_eq_side]
  rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
  exact triAngle_add_add hs


/-! ## The derivative of an angle (D1 items 4–6) -/

/-- The derivative of `triAngle` along sides with logarithmic derivatives `p, r, w`. -/
theorem hasDerivAt_triAngle {a b c : ℝ → ℝ} {p r w s : ℝ} (hs : TriStrict (a s) (b s) (c s))
    (ha : HasDerivAt a (a s * p) s) (hb : HasDerivAt b (b s * r) s)
    (hc : HasDerivAt c (c s * w) s) :
    HasDerivAt (fun t => triAngle (a t) (b t) (c t))
      (triCot (c s) (a s) (b s) * (p - r) + triCot (b s) (c s) (a s) * (p - w)) s := by
  obtain ⟨ha0, hb0, hc0, -⟩ := id hs
  have hden : 2 * b s * c s ≠ 0 := by positivity
  have hX := (((hb.pow 2).add (hc.pow 2)).sub (ha.pow 2)).div ((hb.const_mul 2).mul hc) hden
  have hA := (Real.hasDerivAt_arccos (triX_bounds hs).1.ne' (triX_bounds hs).2.ne).comp s hX
  refine hA.congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, pow_one,
    Nat.cast_ofNat]
  have hK := heronK_pos hs
  have hK1 : heronK (c s) (a s) (b s) = heronK (a s) (b s) (c s) := by
    rw [heronK_rot, heronK_rot]
  have hK2 : heronK (b s) (c s) (a s) = heronK (a s) (b s) (c s) := heronK_rot _ _ _
  rw [one_sub_triX_sq hs, Real.sqrt_sq (div_nonneg hK.le (by positivity)), triCot, triCot, hK1,
    hK2]
  field_simp
  ring

theorem hasDerivAt_side (q φ : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3)
    (s : ℝ) :
    HasDerivAt (fun t => N.side (q + t • φ) f j)
      (N.side (q + s • φ) f j * (φ (N.faceVertex f (j + 1)) + φ (N.faceVertex f (j + 2)))) s := by
  unfold Net.side
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (((hasDerivAt_mul_const (φ (N.faceVertex f (j + 1)))).const_add
    (q (N.faceVertex f (j + 1)))).add ((hasDerivAt_mul_const (φ (N.faceVertex f (j + 2)))).const_add
    (q (N.faceVertex f (j + 2))))).exp

/-- D1 item 4: the derivative of an angle along a row. -/
theorem hasDerivAt_angle {q φ : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V} {s : ℝ}
    (j : Fin 3) (h : 0 < Real.sin (N.angle (q + s • φ) f 0)) :
    HasDerivAt (fun t => N.angle (q + t • φ) f j) (N.angleD (q + s • φ) φ f j) s := by
  have hs := (triStrict_side_iff (q + s • φ) f j).2 ((sin_angle_pos_iff _ f 0).1 h)
  have hd := hasDerivAt_triAngle hs (hasDerivAt_side q φ f j s) (hasDerivAt_side q φ f (j + 1) s)
    (hasDerivAt_side q φ f (j + 2) s)
  simp only [fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one,
    fin3_add_two_add_two] at hd
  have e : (fun t : ℝ => N.angle (q + t • φ) f j) =
      fun t : ℝ => triAngle (N.side (q + t • φ) f j) (N.side (q + t • φ) f (j + 1))
        (N.side (q + t • φ) f (j + 2)) := funext fun t => angle_eq_side _ f j
  rw [e]
  refine hd.congr_deriv ?_
  have h2 : N.angle (q + s • φ) f (j + 2) = triAngle (N.side (q + s • φ) f (j + 2))
      (N.side (q + s • φ) f j) (N.side (q + s • φ) f (j + 1)) := by
    rw [angle_eq_side, fin3_add_two_add_one, fin3_add_two_add_two]
  have h1 : N.angle (q + s • φ) f (j + 1) = triAngle (N.side (q + s • φ) f (j + 1))
      (N.side (q + s • φ) f (j + 2)) (N.side (q + s • φ) f j) := by
    rw [angle_eq_side, fin3_add_one_add_one, fin3_add_one_add_two]
  rw [Net.angleD, h2, h1, cot_triAngle hs.rot.rot, cot_triAngle hs.rot]
  ring

/-- D1 item 5: the derivatives of the three angles of a face sum to zero. -/
theorem angleD_sum (q φ : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) :
    ∑ j, N.angleD q φ f j = 0 := by
  simp only [Fin.sum_univ_three, Net.angleD]
  rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
  ring

/-- Derivative of a list sum of functions. -/
theorem hasDerivAt_list_sum {ι : Type*} (l : List ι) {g : ι → ℝ → ℝ} {g' : ι → ℝ} {s : ℝ}
    (h : ∀ i ∈ l, HasDerivAt (g i) (g' i) s) :
    HasDerivAt (fun t => (l.map fun i => g i t).sum) (l.map g').sum s := by
  induction l with
  | nil => simpa using hasDerivAt_const s (0 : ℝ)
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

/-- D1 item 6: `F` has derivative `−A` along any row, where every face is strict. -/
theorem hasDerivAt_angleExcess {q φ : Fin N.V → ℝ} {s : ℝ}
    (h : ∀ f ∈ N.faces, 0 < Real.sin (N.angle (q + s • φ) f 0)) (v : Fin N.V) :
    HasDerivAt (fun t => N.angleExcess (q + t • φ) v) (-N.lap (q + s • φ) φ v) s := by
  unfold Net.angleExcess Net.lap
  rw [neg_neg]
  refine (hasDerivAt_list_sum N.faces (g := fun f (t : ℝ) =>
    ∑ j, if N.faceVertex f j = v then N.angle (q + t • φ) f j else 0) fun f hf => ?_).sub_const _
  refine HasDerivAt.fun_sum fun j _ => ?_
  split_ifs
  · exact hasDerivAt_angle j (h f hf)
  · exact hasDerivAt_const s 0


/-! ## List sums -/

section ListSum

variable {ι : Type*}

theorem lsum_add (l : List ι) (g h : ι → ℝ) :
    (l.map fun i => g i + h i).sum = (l.map g).sum + (l.map h).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem lsum_sub (l : List ι) (g h : ι → ℝ) :
    (l.map fun i => g i - h i).sum = (l.map g).sum - (l.map h).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem lsum_neg (l : List ι) (g : ι → ℝ) : (l.map fun i => -g i).sum = -(l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem lsum_mul_left (l : List ι) (c : ℝ) (g : ι → ℝ) :
    (l.map fun i => c * g i).sum = c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem lsum_mul_right (l : List ι) (c : ℝ) (g : ι → ℝ) :
    (l.map fun i => g i * c).sum = (l.map g).sum * c := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem lsum_congr {l : List ι} {g h : ι → ℝ} (e : ∀ i ∈ l, g i = h i) :
    (l.map g).sum = (l.map h).sum := by
  rw [List.map_congr_left e]

theorem lsum_le_lsum {l : List ι} {g h : ι → ℝ} (e : ∀ i ∈ l, g i ≤ h i) :
    (l.map g).sum ≤ (l.map h).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (e i List.mem_cons_self) (ih fun j hj => e j (List.mem_cons_of_mem _ hj))

theorem lsum_nonneg {l : List ι} {g : ι → ℝ} (e : ∀ i ∈ l, 0 ≤ g i) : 0 ≤ (l.map g).sum := by
  simpa using lsum_le_lsum (g := fun _ => (0 : ℝ)) e

theorem single_le_lsum {l : List ι} {g : ι → ℝ} (e : ∀ i ∈ l, 0 ≤ g i) {i : ι} (hi : i ∈ l) :
    g i ≤ (l.map g).sum := by
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hrest : 0 ≤ (l.map g).sum := lsum_nonneg fun j hj => e j (List.mem_cons_of_mem _ hj)
    rcases List.mem_cons.1 hi with rfl | hi
    · linarith
    · linarith [e k List.mem_cons_self, ih (fun j hj => e j (List.mem_cons_of_mem _ hj)) hi]

/-- Cauchy–Schwarz for a list sum. -/
theorem lsum_mul_le_sqrt_mul_sqrt (l : List ι) (g h : ι → ℝ) :
    (l.map fun i => g i * h i).sum ≤
      √((l.map fun i => g i ^ 2).sum) * √((l.map fun i => h i ^ 2).sum) := by
  rw [← Fin.sum_univ_fun_getElem, ← Fin.sum_univ_fun_getElem, ← Fin.sum_univ_fun_getElem]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- A finite sum over vertices commutes with a list sum over faces. -/
theorem sum_lsum_comm {κ : Type*} [Fintype κ] (l : List ι) (g : κ → ι → ℝ) :
    ∑ v, (l.map (g v)).sum = (l.map fun i => ∑ v, g v i).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

end ListSum

/-! ## The pairing (D1 item 7) -/

/-- The incidence pairing: vertex sums of a corner function, paired with a row. -/
theorem incidence_pairing (g : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ) (φ : Fin N.V → ℝ) :
    ∑ v, (N.faces.map fun f => ∑ j, if N.faceVertex f j = v then g f j else 0).sum * φ v =
      (N.faces.map fun f => ∑ j, g f j * φ (N.faceVertex f j)).sum := by
  simp_rw [← lsum_mul_right]
  rw [sum_lsum_comm]
  refine lsum_congr fun f _ => ?_
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- Per face: `−∑ⱼ (D angleⱼ) ψⱼ` is the local energy form. -/
theorem angleD_pairing (q φ ψ : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) :
    ∑ j, N.angleD q φ f j * ψ (N.faceVertex f j) = -N.energyFormT q φ ψ f := by
  simp only [Fin.sum_univ_three, Net.angleD, Net.energyFormT]
  rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
  ring

/-- D1 item 7: `∑ v, (A φ) v ψ v` is the energy form. -/
theorem lap_pairing (q φ ψ : Fin N.V → ℝ) : ∑ v, N.lap q φ v * ψ v = N.energyForm q φ ψ := by
  simp only [Net.lap, neg_mul, Finset.sum_neg_distrib]
  rw [incidence_pairing, Net.energyForm, ← lsum_neg]
  exact lsum_congr fun f _ => by rw [angleD_pairing, neg_neg]

theorem energyFormT_comm (q φ ψ : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) :
    N.energyFormT q φ ψ f = N.energyFormT q ψ φ f := by
  unfold Net.energyFormT
  exact Finset.sum_congr rfl fun j _ => by ring

theorem energyForm_comm (q φ ψ : Fin N.V → ℝ) : N.energyForm q φ ψ = N.energyForm q ψ φ :=
  lsum_congr fun f _ => energyFormT_comm q φ ψ f

theorem energyFormT_add_left (q φ φ' ψ : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) :
    N.energyFormT q (φ + φ') ψ f = N.energyFormT q φ ψ f + N.energyFormT q φ' ψ f := by
  unfold Net.energyFormT
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring

theorem energyFormT_smul_left (q φ ψ : Fin N.V → ℝ) (c : ℝ) (f : Fin N.V × Fin N.V × Fin N.V) :
    N.energyFormT q (c • φ) ψ f = c * N.energyFormT q φ ψ f := by
  unfold Net.energyFormT
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem energyFormT_sub_left (q φ φ' ψ : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) :
    N.energyFormT q (φ - φ') ψ f = N.energyFormT q φ ψ f - N.energyFormT q φ' ψ f := by
  unfold Net.energyFormT
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring

/-- D1 item 7: the energy form is bilinear (first slot; the second by `energyForm_comm`). -/
theorem energyForm_add_left (q φ φ' ψ : Fin N.V → ℝ) :
    N.energyForm q (φ + φ') ψ = N.energyForm q φ ψ + N.energyForm q φ' ψ := by
  unfold Net.energyForm
  rw [← lsum_add]
  exact lsum_congr fun f _ => energyFormT_add_left q φ φ' ψ f

theorem energyForm_smul_left (q φ ψ : Fin N.V → ℝ) (c : ℝ) :
    N.energyForm q (c • φ) ψ = c * N.energyForm q φ ψ := by
  unfold Net.energyForm
  rw [← lsum_mul_left]
  exact lsum_congr fun f _ => energyFormT_smul_left q φ ψ c f

theorem energyForm_sub_left (q φ φ' ψ : Fin N.V → ℝ) :
    N.energyForm q (φ - φ') ψ = N.energyForm q φ ψ - N.energyForm q φ' ψ := by
  unfold Net.energyForm
  rw [← lsum_sub]
  exact lsum_congr fun f _ => energyFormT_sub_left q φ φ' ψ f

theorem energyForm_add_right (q φ ψ ψ' : Fin N.V → ℝ) :
    N.energyForm q φ (ψ + ψ') = N.energyForm q φ ψ + N.energyForm q φ ψ' := by
  rw [energyForm_comm, energyForm_add_left, energyForm_comm q ψ, energyForm_comm q ψ']

theorem energyForm_smul_right (q φ ψ : Fin N.V → ℝ) (c : ℝ) :
    N.energyForm q φ (c • ψ) = c * N.energyForm q φ ψ := by
  rw [energyForm_comm, energyForm_smul_left, energyForm_comm]

theorem energyForm_sub_right (q φ ψ ψ' : Fin N.V → ℝ) :
    N.energyForm q φ (ψ - ψ') = N.energyForm q φ ψ - N.energyForm q φ ψ' := by
  rw [energyForm_comm, energyForm_sub_left, energyForm_comm q ψ, energyForm_comm q ψ']


/-! ## The local energy (D2) -/

theorem heronK_rot2 (a b c : ℝ) : heronK c a b = heronK a b c := by
  rw [heronK_rot b c a, heronK_rot a b c]

/-- The cotangent identity `XY + YZ + ZX = 1` of a strict triangle. -/
theorem triCot_identity {a b c : ℝ} (h : TriStrict a b c) :
    triCot a b c * triCot b c a + triCot b c a * triCot c a b + triCot c a b * triCot a b c = 1 := by
  have hK := heronK_pos h
  have hK2 := heronK_sq h
  rw [triCot, triCot, triCot, heronK_rot a b c, heronK_rot2 a b c]
  field_simp
  linear_combination (-1 : ℝ) * hK2

theorem triCot_add {a b c : ℝ} (h : TriStrict a b c) :
    triCot a b c + triCot b c a = 2 * c ^ 2 / heronK a b c := by
  have hK := heronK_pos h
  rw [triCot, triCot, heronK_rot a b c]
  field_simp
  ring

theorem triCot_add_pos {a b c : ℝ} (h : TriStrict a b c) : 0 < triCot a b c + triCot b c a := by
  obtain ⟨-, -, hc, -⟩ := id h
  rw [triCot_add h]
  exact div_pos (by positivity) (heronK_pos h)

/-- `sin α sin β / sin γ = K / (2c²) = 1 / (cot α + cot β)`. -/
theorem sin_mul_sin_div_sin {a b c : ℝ} (h : TriStrict a b c) :
    Real.sin (triAngle a b c) * Real.sin (triAngle b c a) / Real.sin (triAngle c a b) =
      1 / (triCot a b c + triCot b c a) := by
  obtain ⟨ha, hb, hc, -⟩ := id h
  have hK := heronK_pos h
  rw [sin_triAngle h, sin_triAngle h.rot, sin_triAngle h.rot.rot, triCot_add h,
    heronK_rot a b c, heronK_rot2 a b c]
  field_simp

/-- The completed square of a three-term cotangent form. -/
theorem completed_square {X Y Z u v w : ℝ} (hs : 0 < X + Y) (hc : X * Y + Y * Z + Z * X = 1) :
    X * (v - w) ^ 2 + Y * (w - u) ^ 2 + Z * (u - v) ^ 2 =
      (X + Y) * (w - (Y * u + X * v) / (X + Y)) ^ 2 + 1 / (X + Y) * (u - v) ^ 2 := by
  field_simp
  linear_combination (u - v) ^ 2 * hc

/-- The local energy as a three-term cotangent form, starting at corner `j`. -/
theorem energyFormT_rot (q φ : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    N.energyFormT q φ φ f =
      Real.cot (N.angle q f j) * (φ (N.faceVertex f (j + 1)) - φ (N.faceVertex f (j + 2))) ^ 2 +
      Real.cot (N.angle q f (j + 1)) * (φ (N.faceVertex f (j + 2)) - φ (N.faceVertex f j)) ^ 2 +
      Real.cot (N.angle q f (j + 2)) * (φ (N.faceVertex f j) - φ (N.faceVertex f (j + 1))) ^ 2 := by
  rw [Net.energyFormT, sum_fin3_rot _ j]
  simp only [fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one,
    fin3_add_two_add_two]
  ring

theorem triStrict_of_sin_angle {q : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : ∀ k, 0 < Real.sin (N.angle q f k)) (j : Fin 3) :
    TriStrict (N.side q f j) (N.side q f (j + 1)) (N.side q f (j + 2)) :=
  (triStrict_side_iff q f j).2 ((sin_angle_pos_iff q f 0).1 (hf 0))

theorem angle_rot_one (q : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    N.angle q f (j + 1) =
      triAngle (N.side q f (j + 1)) (N.side q f (j + 2)) (N.side q f j) := by
  rw [angle_eq_side, fin3_add_one_add_one, fin3_add_one_add_two]

theorem angle_rot_two (q : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    N.angle q f (j + 2) =
      triAngle (N.side q f (j + 2)) (N.side q f j) (N.side q f (j + 1)) := by
  rw [angle_eq_side, fin3_add_two_add_one, fin3_add_two_add_two]

/-- D2 item 8: `cot α_x + cot α_y = sin α_z / (sin α_x sin α_y) > 0`. -/
theorem cot_add_cot {q : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : ∀ k, 0 < Real.sin (N.angle q f k)) (j : Fin 3) :
    Real.cot (N.angle q f j) + Real.cot (N.angle q f (j + 1)) =
      Real.sin (N.angle q f (j + 2)) / (Real.sin (N.angle q f j) * Real.sin (N.angle q f (j + 1))) := by
  have hs := triStrict_of_sin_angle hf j
  have e := sin_mul_sin_div_sin hs
  rw [← angle_eq_side, ← angle_rot_one, ← angle_rot_two] at e
  rw [angle_eq_side q f j, angle_rot_one, cot_triAngle hs, cot_triAngle hs.rot,
    ← angle_eq_side, ← angle_rot_one]
  have h1 := hf j
  have h2 := hf (j + 1)
  have h3 := hf (j + 2)
  have hp := triCot_add_pos hs
  rw [div_eq_iff h3.ne'] at e
  field_simp
  rw [one_div, inv_mul_eq_div] at e
  field_simp at e
  linarith

theorem cot_add_cot_pos {q : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : ∀ k, 0 < Real.sin (N.angle q f k)) (j : Fin 3) :
    0 < Real.cot (N.angle q f j) + Real.cot (N.angle q f (j + 1)) := by
  rw [cot_add_cot hf j]
  have := hf j
  have := hf (j + 1)
  have := hf (j + 2)
  positivity

/-- D2 item 8: the completed square of the local energy. -/
theorem energyFormT_sq {q : Fin N.V → ℝ} (φ : Fin N.V → ℝ) {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : ∀ k, 0 < Real.sin (N.angle q f k)) (j : Fin 3) :
    N.energyFormT q φ φ f =
      (Real.cot (N.angle q f j) + Real.cot (N.angle q f (j + 1))) *
        (φ (N.faceVertex f (j + 2)) -
          (Real.cot (N.angle q f (j + 1)) * φ (N.faceVertex f j) +
            Real.cot (N.angle q f j) * φ (N.faceVertex f (j + 1))) /
          (Real.cot (N.angle q f j) + Real.cot (N.angle q f (j + 1)))) ^ 2 +
      Real.sin (N.angle q f j) * Real.sin (N.angle q f (j + 1)) / Real.sin (N.angle q f (j + 2)) *
        (φ (N.faceVertex f j) - φ (N.faceVertex f (j + 1))) ^ 2 := by
  have hs := triStrict_of_sin_angle hf j
  have hratio : Real.sin (N.angle q f j) * Real.sin (N.angle q f (j + 1)) /
      Real.sin (N.angle q f (j + 2)) =
      1 / (Real.cot (N.angle q f j) + Real.cot (N.angle q f (j + 1))) := by
    rw [angle_eq_side q f j, angle_rot_one, angle_rot_two, cot_triAngle hs, cot_triAngle hs.rot]
    exact sin_mul_sin_div_sin hs
  have hcot : Real.cot (N.angle q f j) * Real.cot (N.angle q f (j + 1)) +
      Real.cot (N.angle q f (j + 1)) * Real.cot (N.angle q f (j + 2)) +
      Real.cot (N.angle q f (j + 2)) * Real.cot (N.angle q f j) = 1 := by
    rw [angle_eq_side q f j, angle_rot_one, angle_rot_two, cot_triAngle hs, cot_triAngle hs.rot,
      cot_triAngle hs.rot.rot]
    exact triCot_identity hs
  rw [hratio, energyFormT_rot q φ f j]
  exact completed_square (cot_add_cot_pos hf j) hcot

theorem energyFormT_nonneg {q : Fin N.V → ℝ} (φ : Fin N.V → ℝ) {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : ∀ k, 0 < Real.sin (N.angle q f k)) : 0 ≤ N.energyFormT q φ φ f := by
  rw [energyFormT_sq φ hf 0]
  have := cot_add_cot_pos hf 0
  have := hf 0
  have := hf (0 + 1)
  have := hf (0 + 2)
  positivity

/-- D2 item 9, the proof's (35): under a sine margin `τ`, every squared difference of `φ` on a
face is at most the local energy over `τ²`. -/
theorem sq_sub_le_energyFormT {q : Fin N.V → ℝ} (φ : Fin N.V → ℝ)
    {f : Fin N.V × Fin N.V × Fin N.V} {τ : ℝ} (hτ : 0 < τ)
    (hf : ∀ j, τ ≤ Real.sin (N.angle q f j)) (j k : Fin 3) :
    (φ (N.faceVertex f j) - φ (N.faceVertex f k)) ^ 2 ≤ N.energyFormT q φ φ f / τ ^ 2 := by
  have hf' : ∀ k, 0 < Real.sin (N.angle q f k) := fun k => hτ.trans_le (hf k)
  have key : ∀ i : Fin 3, τ ^ 2 * (φ (N.faceVertex f i) - φ (N.faceVertex f (i + 1))) ^ 2 ≤
      N.energyFormT q φ φ f := by
    intro i
    rw [energyFormT_sq φ hf' i]
    have hA : 0 ≤ (Real.cot (N.angle q f i) + Real.cot (N.angle q f (i + 1))) *
        (φ (N.faceVertex f (i + 2)) -
          (Real.cot (N.angle q f (i + 1)) * φ (N.faceVertex f i) +
            Real.cot (N.angle q f i) * φ (N.faceVertex f (i + 1))) /
          (Real.cot (N.angle q f i) + Real.cot (N.angle q f (i + 1)))) ^ 2 :=
      mul_nonneg (cot_add_cot_pos hf' i).le (sq_nonneg _)
    have hB : τ ^ 2 ≤ Real.sin (N.angle q f i) * Real.sin (N.angle q f (i + 1)) /
        Real.sin (N.angle q f (i + 2)) := by
      calc τ ^ 2 = τ * τ := sq τ
        _ ≤ Real.sin (N.angle q f i) * Real.sin (N.angle q f (i + 1)) :=
          mul_le_mul (hf i) (hf (i + 1)) hτ.le (hf' i).le
        _ ≤ _ := le_div_self (mul_nonneg (hf' i).le (hf' (i + 1)).le) (hf' (i + 2))
            (Real.sin_le_one _)
    nlinarith [sq_nonneg (φ (N.faceVertex f i) - φ (N.faceVertex f (i + 1)))]
  rw [le_div_iff₀ (by positivity)]
  have hjk : k = j ∨ k = j + 1 ∨ j = k + 1 := by revert j k; decide
  rcases hjk with rfl | rfl | rfl
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact energyFormT_nonneg φ hf'
  · linarith [key j]
  · have := key k
    rw [show (φ (N.faceVertex f (k + 1)) - φ (N.faceVertex f k)) ^ 2 =
      (φ (N.faceVertex f k) - φ (N.faceVertex f (k + 1))) ^ 2 by ring]
    linarith

theorem abs_sub_le_sqrt_energyFormT {q : Fin N.V → ℝ} (φ : Fin N.V → ℝ)
    {f : Fin N.V × Fin N.V × Fin N.V} {τ : ℝ} (hτ : 0 < τ)
    (hf : ∀ j, τ ≤ Real.sin (N.angle q f j)) (j k : Fin 3) :
    |φ (N.faceVertex f j) - φ (N.faceVertex f k)| ≤ √(N.energyFormT q φ φ f) / τ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hτ.le, ← Real.sqrt_div' _ (sq_nonneg τ)]
  exact Real.sqrt_le_sqrt (sq_sub_le_energyFormT φ hτ hf j k)

theorem energy_nonneg {q : Fin N.V → ℝ} {τ : ℝ} (hτ : 0 < τ) (hq : N.SineMargin q τ)
    (φ : Fin N.V → ℝ) : 0 ≤ N.energy q φ :=
  lsum_nonneg fun f hf => energyFormT_nonneg φ fun k => hτ.trans_le (hq f hf k)

theorem energyFormT_le_energy {q : Fin N.V → ℝ} {τ : ℝ} (hτ : 0 < τ) (hq : N.SineMargin q τ)
    (φ : Fin N.V → ℝ) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    N.energyFormT q φ φ f ≤ N.energy q φ :=
  single_le_lsum (g := fun f => N.energyFormT q φ φ f)
    (fun f hf => energyFormT_nonneg φ fun k => hτ.trans_le (hq f hf k)) hf

theorem exists_face_of_adjB {a b : Fin N.V} (h : N.adjB a b = true) :
    ∃ f ∈ N.faces, ∃ j k : Fin 3, N.faceVertex f j = a ∧ N.faceVertex f k = b := by
  have key : ∀ x y, (x, y) ∈ N.dedges →
      ∃ f ∈ N.faces, ∃ j k : Fin 3, N.faceVertex f j = x ∧ N.faceVertex f k = y := by
    intro x y hd
    simp only [Net.dedges, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hd
    obtain ⟨f, hf, hd⟩ := hd
    refine ⟨f, hf, ?_⟩
    rcases hd with hd | hd | hd <;> simp only [Prod.mk.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd
    · exact ⟨0, 1, rfl, rfl⟩
    · exact ⟨1, 2, rfl, rfl⟩
    · exact ⟨2, 0, rfl, rfl⟩
  unfold Net.adjB at h
  simp only [Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact key a b h
  · obtain ⟨f, hf, j, k, h1, h2⟩ := key b a h
    exact ⟨f, hf, k, j, h2, h1⟩

theorem abs_sub_le_of_adjB {q : Fin N.V → ℝ} {τ : ℝ} (hτ : 0 < τ) (hq : N.SineMargin q τ)
    (φ : Fin N.V → ℝ) {a b : Fin N.V} (h : N.adjB a b = true) :
    |φ a - φ b| ≤ √(N.energy q φ) / τ := by
  obtain ⟨f, hf, j, k, rfl, rfl⟩ := exists_face_of_adjB h
  refine (abs_sub_le_sqrt_energyFormT φ hτ (hq f hf) j k).trans ?_
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (energyFormT_le_energy hτ hq φ hf)) hτ.le

/-- Along an edge path the differences of any row add up, with a count independent of the row. -/
theorem exists_path_bound {q : Fin N.V → ℝ} {τ : ℝ} (hτ : 0 < τ) (hq : N.SineMargin q τ)
    {a b : Fin N.V} (h : Relation.ReflTransGen (fun a b => N.adjB a b = true) a b) :
    ∃ n : ℕ, ∀ φ : Fin N.V → ℝ, |φ a - φ b| ≤ n * (√(N.energy q φ) / τ) := by
  induction h with
  | refl => exact ⟨0, fun φ => by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, fun φ => ?_⟩
    calc |φ a - φ c| ≤ |φ a - φ b| + |φ b - φ c| := abs_sub_le _ _ _
      _ ≤ n * (√(N.energy q φ) / τ) + √(N.energy q φ) / τ :=
          add_le_add (hn φ) (abs_sub_le_of_adjB hτ hq φ hbc)
      _ = ((n + 1 : ℕ) : ℝ) * (√(N.energy q φ) / τ) := by push_cast; ring

/-- D2 item 10: the energy is positive on nonzero free rows. -/
theorem energy_pos {q φ : Fin N.V → ℝ} {τ : ℝ} {free : Finset (Fin N.V)} (hτ : 0 < τ)
    (hq : N.SineMargin q τ) (hP : N.PinnedConnected free) (hφ : N.FreeRow free φ) (hne : φ ≠ 0) :
    0 < N.energy q φ := by
  rcases (energy_nonneg hτ hq φ).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hne
    funext v
    by_cases hv : v ∈ free
    · obtain ⟨p, hp, hpath⟩ := hP v hv
      obtain ⟨n, hn⟩ := exists_path_bound hτ hq hpath
      have := hn φ
      rw [← h, Real.sqrt_zero, zero_div, mul_zero, abs_nonpos_iff, sub_eq_zero, hφ p hp] at this
      exact this
    · exact hφ v hv

/-- D2 item 10: a coordinate bound by the energy, with a nonnegative constant. -/
theorem exists_coord_bound' {q : Fin N.V → ℝ} {τ : ℝ} {free : Finset (Fin N.V)} (hτ : 0 < τ)
    (hq : N.SineMargin q τ) (hP : N.PinnedConnected free) :
    ∃ C, 0 ≤ C ∧ ∀ φ, N.FreeRow free φ → ∀ v, |φ v| ≤ C * √(N.energy q φ) := by
  have key : ∀ v, ∃ n : ℕ, ∀ φ, N.FreeRow free φ → |φ v| ≤ n * (√(N.energy q φ) / τ) := by
    intro v
    by_cases hv : v ∈ free
    · obtain ⟨p, hp, hpath⟩ := hP v hv
      obtain ⟨n, hn⟩ := exists_path_bound hτ hq hpath
      exact ⟨n, fun φ hφ => by simpa [hφ p hp] using hn φ⟩
    · exact ⟨0, fun φ hφ => by simp [hφ v hv]⟩
  choose n hn using key
  refine ⟨(∑ v, (n v : ℝ)) / τ, by positivity, fun φ hφ v => ?_⟩
  calc |φ v| ≤ n v * (√(N.energy q φ) / τ) := hn v φ hφ
    _ ≤ (∑ w, (n w : ℝ)) * (√(N.energy q φ) / τ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Finset.single_le_sum (fun w _ => Nat.cast_nonneg (n w)) (Finset.mem_univ v)
    _ = (∑ w, (n w : ℝ)) / τ * √(N.energy q φ) := by ring

theorem exists_coord_bound {q : Fin N.V → ℝ} {τ : ℝ} {free : Finset (Fin N.V)} (hτ : 0 < τ)
    (hq : N.SineMargin q τ) (hP : N.PinnedConnected free) :
    ∃ C, ∀ φ, N.FreeRow free φ → ∀ v, |φ v| ≤ C * √(N.energy q φ) := by
  obtain ⟨C, -, hC⟩ := exists_coord_bound' hτ hq hP
  exact ⟨C, hC⟩


/-! ## Triangle balance (D5, the proof's (1)) -/

/-- One face: corner errors summing to zero pair with a row to at most `2/τ` times their norm
times the local energy. -/
theorem face_pairing_le {q : Fin N.V → ℝ} (φ : Fin N.V → ℝ) {f : Fin N.V × Fin N.V × Fin N.V}
    {τ : ℝ} (hτ : 0 < τ) (hf : ∀ j, τ ≤ Real.sin (N.angle q f j)) (d : Fin 3 → ℝ)
    (hd : ∑ j, d j = 0) :
    ∑ j, d j * φ (N.faceVertex f j) ≤
      2 / τ * (√(∑ j, d j ^ 2) * √(N.energyFormT q φ φ f)) := by
  have hb : ∀ j, |φ (N.faceVertex f j) - φ (N.faceVertex f 0)| ≤ √(N.energyFormT q φ φ f) / τ :=
    fun j => abs_sub_le_sqrt_energyFormT φ hτ hf j 0
  have hn : ∀ j, |d j| ≤ √(∑ j, d j ^ 2) := by
    intro j
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    exact Finset.single_le_sum (f := fun j => d j ^ 2) (fun i _ => sq_nonneg (d i))
      (Finset.mem_univ j)
  rw [Fin.sum_univ_three] at hd ⊢
  have e : d 0 * φ (N.faceVertex f 0) + d 1 * φ (N.faceVertex f 1) + d 2 * φ (N.faceVertex f 2) =
      d 1 * (φ (N.faceVertex f 1) - φ (N.faceVertex f 0)) +
        d 2 * (φ (N.faceVertex f 2) - φ (N.faceVertex f 0)) := by
    linear_combination φ (N.faceVertex f 0) * hd
  rw [e]
  have t : ∀ j, d j * (φ (N.faceVertex f j) - φ (N.faceVertex f 0)) ≤
      √(∑ j, d j ^ 2) * (√(N.energyFormT q φ φ f) / τ) := by
    intro j
    calc d j * (φ (N.faceVertex f j) - φ (N.faceVertex f 0))
        ≤ |d j * (φ (N.faceVertex f j) - φ (N.faceVertex f 0))| := le_abs_self _
      _ = |d j| * |φ (N.faceVertex f j) - φ (N.faceVertex f 0)| := abs_mul _ _
      _ ≤ √(∑ j, d j ^ 2) * (√(N.energyFormT q φ φ f) / τ) :=
          mul_le_mul (hn j) (hb j) (abs_nonneg _) (Real.sqrt_nonneg _)
  calc d 1 * (φ (N.faceVertex f 1) - φ (N.faceVertex f 0)) +
        d 2 * (φ (N.faceVertex f 2) - φ (N.faceVertex f 0))
      ≤ √(∑ j, d j ^ 2) * (√(N.energyFormT q φ φ f) / τ) +
        √(∑ j, d j ^ 2) * (√(N.energyFormT q φ φ f) / τ) := add_le_add (t 1) (t 2)
    _ = 2 / τ * (√(∑ j, d j ^ 2) * √(N.energyFormT q φ φ f)) := by ring

/-- D5 item 11 (triangle balance): reference angles `θ` summing to `π` on every face, with
vertex errors `δ` of dual size at most `M`, bound the dual size of the angle excess by
`(2/τ) ‖angle − θ‖ + M`. -/
theorem dualLe_angleExcess_of_balance {q : Fin N.V → ℝ} {free : Finset (Fin N.V)} {τ M : ℝ}
    (θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ) (hθ : ∀ f ∈ N.faces, ∑ j, θ f j = π)
    (hτ : 0 < τ) (hq : N.SineMargin q τ)
    (hδ : N.DualLe free q (fun v =>
      (N.faces.map fun f => ∑ j, if N.faceVertex f j = v then θ f j else 0).sum - 2 * π) M) :
    N.DualLe free q (N.angleExcess q)
      (2 / τ * √((N.faces.map fun f => ∑ j, (N.angle q f j - θ f j) ^ 2).sum) + M) := by
  intro φ hφ
  have e : ∀ v, N.angleExcess q v =
      (N.faces.map fun f => ∑ j,
        if N.faceVertex f j = v then N.angle q f j - θ f j else 0).sum +
      ((N.faces.map fun f => ∑ j, if N.faceVertex f j = v then θ f j else 0).sum - 2 * π) := by
    intro v
    rw [Net.angleExcess, add_sub_assoc', ← lsum_add]
    congr 2
    refine List.map_congr_left fun f _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  simp_rw [e, add_mul, Finset.sum_add_distrib]
  rw [incidence_pairing (fun f j => N.angle q f j - θ f j)]
  have hδφ := hδ φ hφ
  have hface : (N.faces.map fun f => ∑ j, (N.angle q f j - θ f j) * φ (N.faceVertex f j)).sum ≤
      2 / τ * √((N.faces.map fun f => ∑ j, (N.angle q f j - θ f j) ^ 2).sum) *
        √(N.energy q φ) := by
    calc (N.faces.map fun f => ∑ j, (N.angle q f j - θ f j) * φ (N.faceVertex f j)).sum
        ≤ (N.faces.map fun f => 2 / τ * (√(∑ j, (N.angle q f j - θ f j) ^ 2) *
            √(N.energyFormT q φ φ f))).sum := by
          refine lsum_le_lsum fun f hf => face_pairing_le φ hτ (hq f hf) _ ?_
          rw [Finset.sum_sub_distrib, angle_sum (hτ.trans_le (hq f hf 0)), hθ f hf, sub_self]
      _ = 2 / τ * (N.faces.map fun f => √(∑ j, (N.angle q f j - θ f j) ^ 2) *
            √(N.energyFormT q φ φ f)).sum := lsum_mul_left _ _ _
      _ ≤ 2 / τ * (√((N.faces.map fun f => √(∑ j, (N.angle q f j - θ f j) ^ 2) ^ 2).sum) *
            √((N.faces.map fun f => √(N.energyFormT q φ φ f) ^ 2).sum)) :=
          mul_le_mul_of_nonneg_left (lsum_mul_le_sqrt_mul_sqrt _ _ _) (by positivity)
      _ = 2 / τ * √((N.faces.map fun f => ∑ j, (N.angle q f j - θ f j) ^ 2).sum) *
            √(N.energy q φ) := by
          rw [mul_assoc]
          congr 3
          · exact lsum_congr fun f _ =>
              Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
          · exact lsum_congr fun f hf =>
              Real.sq_sqrt (energyFormT_nonneg φ fun k => hτ.trans_le (hq f hf k))
  calc (N.faces.map fun f => ∑ j, (N.angle q f j - θ f j) * φ (N.faceVertex f j)).sum +
        ∑ v, ((N.faces.map fun f => ∑ j, if N.faceVertex f j = v then θ f j else 0).sum -
          2 * π) * φ v
      ≤ 2 / τ * √((N.faces.map fun f => ∑ j, (N.angle q f j - θ f j) ^ 2).sum) *
          √(N.energy q φ) + M * √(N.energy q φ) := add_le_add hface hδφ
    _ = _ := by ring


/-! ## The equilateral row -/

theorem triAngle_one : triAngle 1 1 1 = π / 3 := by
  rw [triAngle, show ((1 : ℝ) ^ 2 + 1 ^ 2 - 1 ^ 2) / (2 * 1 * 1) = Real.cos (π / 3) by
    rw [Real.cos_pi_div_three]; norm_num]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

/-- At `q = 0` every face is equilateral. -/
theorem angle_zero (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) : N.angle 0 f j = π / 3 := by
  simp only [Net.angle, Pi.zero_apply, add_zero, Real.exp_zero]
  exact triAngle_one

theorem sin_angle_zero (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    Real.sin (N.angle 0 f j) = √3 / 2 := by
  rw [angle_zero, Real.sin_pi_div_three]

theorem cot_angle_zero (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    Real.cot (N.angle 0 f j) = 1 / √3 := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [angle_zero, Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  field_simp

theorem sineMargin_zero : N.SineMargin 0 (√3 / 2) := fun f _ j => (sin_angle_zero f j).ge

end FixedSep
