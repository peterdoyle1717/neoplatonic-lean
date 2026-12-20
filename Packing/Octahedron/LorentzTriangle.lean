import Packing.Octahedron.CornerLinks
import Packing.Octahedron.AnchorCorners
import Mathlib

/-!
# The reverse Cauchy–Schwarz and triangle inequalities on the upper sheet, and the bound `A_i ≤ 4`

Purely algebraic statements about `lorentzForm` on `ℝ^{3,1}` (time last).  For future unit
timelike vectors `a, b, c` (`⟨a,a⟩ = -1`, `a₃ > 0`): `⟨a,c⟩ ≤ -1`; the form is positive definite
on `b^⊥`; and with `α = -⟨a,b⟩`, `γ = -⟨b,c⟩`,
`αγ - √(α²-1)√(γ²-1) ≤ -⟨a,c⟩ ≤ αγ + √(α²-1)√(γ²-1)` (the hyperbolic triangle inequality and its
reverse in `cosh` form), with the equality case of the lower bound putting `c` in the span of
`a, b`.

Applied to a positive-radius upper-sheet realization through a common neighbour of an opposite
pair: `t_i ≥ -2`, i.e. `A_i ≤ 4` (the paper's `B_i = 4 - A_i ≥ 0`); at `t_i = -2` with the face
`(A 0, A 1, A 2)` nondegenerate the opposite pair coincides, and coincidence is exactly
`t_i = -2 ∧ r_{A i} = r_{B i}`.  On the joint parameters this gives the open opposite-pair
noncoincidence predicate `OppositeDistinct`, the region `physicalOpensD` (oriented candidate region
with noncoincident opposite pairs) on which `A_i < 4`, and the anchor's membership.
-/

namespace Packing.Octahedron

noncomputable section

/-- The spatial part of the Lorentz form. -/
def spatialInner (a b : Fin 4 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

theorem lorentzForm_eq_spatial (a b : Fin 4 → ℝ) :
    lorentzForm a b = spatialInner a b - a 3 * b 3 := rfl

theorem spatialInner_self_nonneg (a : Fin 4 → ℝ) : 0 ≤ spatialInner a a :=
  add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-- Cauchy–Schwarz in `ℝ³` (Lagrange's identity). -/
theorem spatialInner_sq_le (a b : Fin 4 → ℝ) :
    spatialInner a b ^ 2 ≤ spatialInner a a * spatialInner b b := by
  unfold spatialInner
  nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
    sq_nonneg (a 1 * b 2 - a 2 * b 1)]

/-- Future unit timelike vectors (the upper sheet of the unit hyperboloid). -/
def FutureUnit (a : Fin 4 → ℝ) : Prop := lorentzForm a a = -1 ∧ 0 < a 3

/-- Reverse Cauchy–Schwarz: two upper-sheet vectors have Lorentz product `≤ -1`. -/
theorem lorentzForm_le_neg_one {a c : Fin 4 → ℝ} (ha : FutureUnit a) (hc : FutureUnit c) :
    lorentzForm a c ≤ -1 := by
  obtain ⟨ha1, ha3⟩ := ha
  obtain ⟨hc1, hc3⟩ := hc
  rw [lorentzForm_eq_spatial] at ha1 hc1 ⊢
  have hpa := spatialInner_self_nonneg a
  have hpc := spatialInner_self_nonneg c
  have hCS := spatialInner_sq_le a c
  set p := Real.sqrt (spatialInner a a) with hp_def
  set q := Real.sqrt (spatialInner c c) with hq_def
  have hp : p ^ 2 = spatialInner a a := Real.sq_sqrt hpa
  have hq : q ^ 2 = spatialInner c c := Real.sq_sqrt hpc
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have h1 : spatialInner a c ≤ p * q := by
    have hsq : spatialInner a c ^ 2 ≤ (p * q) ^ 2 := by rw [mul_pow, hp, hq]; exact hCS
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have h2 : 1 + p * q ≤ a 3 * c 3 := by
    have hprod : (1 + p * q) ^ 2 ≤ (a 3 * c 3) ^ 2 := by
      have hA : a 3 ^ 2 = 1 + p ^ 2 := by rw [hp]; linarith
      have hC : c 3 ^ 2 = 1 + q ^ 2 := by rw [hq]; linarith
      rw [mul_pow, hA, hC]
      nlinarith [sq_nonneg (p - q)]
    exact (abs_le_of_sq_le_sq' hprod (by positivity)).2
  linarith

/-- On the orthogonal complement of an upper-sheet vector the form is nonnegative. -/
theorem lorentzForm_self_nonneg_of_orth {b w : Fin 4 → ℝ} (hb : FutureUnit b)
    (h : lorentzForm w b = 0) : 0 ≤ lorentzForm w w := by
  obtain ⟨hb1, hb3⟩ := hb
  rw [lorentzForm_eq_spatial] at hb1 h ⊢
  have hCS := spatialInner_sq_le w b
  have hww := spatialInner_self_nonneg w
  have hb3sq : 0 < b 3 ^ 2 := by positivity
  have hkey : (w 3 * b 3) ^ 2 ≤ spatialInner w w * (b 3 ^ 2 - 1) := by
    have hw3 : w 3 * b 3 = spatialInner w b := by linarith
    have hB : spatialInner b b = b 3 ^ 2 - 1 := by linarith
    rw [hw3, ← hB]; exact hCS
  have h2 : w 3 ^ 2 * b 3 ^ 2 ≤ spatialInner w w * b 3 ^ 2 := by nlinarith
  have h3 : w 3 ^ 2 ≤ spatialInner w w := le_of_mul_le_mul_right h2 hb3sq
  nlinarith

/-- Positive definiteness on the orthogonal complement of an upper-sheet vector. -/
theorem eq_zero_of_orth_of_lorentzForm_self_eq_zero {b w : Fin 4 → ℝ} (hb : FutureUnit b)
    (h : lorentzForm w b = 0) (hw : lorentzForm w w = 0) : w = 0 := by
  obtain ⟨hb1, hb3⟩ := hb
  rw [lorentzForm_eq_spatial] at hb1 h hw
  have hCS := spatialInner_sq_le w b
  have hww := spatialInner_self_nonneg w
  have hkey : (w 3 * b 3) ^ 2 ≤ spatialInner w w * (b 3 ^ 2 - 1) := by
    have hw3 : w 3 * b 3 = spatialInner w b := by linarith
    have hB : spatialInner b b = b 3 ^ 2 - 1 := by linarith
    rw [hw3, ← hB]; exact hCS
  have hs : spatialInner w w = 0 := by
    have h33 : w 3 ^ 2 = spatialInner w w := by linarith
    nlinarith
  have h0 : w 0 = 0 := by unfold spatialInner at hs; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  have h1 : w 1 = 0 := by unfold spatialInner at hs; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  have h2 : w 2 = 0 := by unfold spatialInner at hs; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  have h3 : w 3 = 0 := by nlinarith
  funext i
  fin_cases i <;> simp [h0, h1, h2, h3]

/-- Cauchy–Schwarz on the orthogonal complement of an upper-sheet vector. -/
theorem lorentzForm_sq_le_of_orth {b u v : Fin 4 → ℝ} (hb : FutureUnit b)
    (hu : lorentzForm u b = 0) (hv : lorentzForm v b = 0) :
    lorentzForm u v ^ 2 ≤ lorentzForm u u * lorentzForm v v := by
  have key : ∀ t : ℝ,
      0 ≤ lorentzForm v v * (t * t) + (2 * lorentzForm u v) * t + lorentzForm u u := by
    intro t
    have horth : lorentzForm (u + t • v) b = 0 := by
      simp only [lorentzForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
      linear_combination hu + t * hv
    have hexp : lorentzForm (u + t • v) (u + t • v) =
        lorentzForm v v * (t * t) + (2 * lorentzForm u v) * t + lorentzForm u u := by
      simp only [lorentzForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [← hexp]
    exact lorentzForm_self_nonneg_of_orth hb horth
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith [hd]

/-- The orthogonal part of `a` relative to `b`. -/
theorem orth_part_facts {a b : Fin 4 → ℝ} (ha : FutureUnit a) (hb : FutureUnit b) :
    lorentzForm (a + lorentzForm a b • b) b = 0 ∧
      lorentzForm (a + lorentzForm a b • b) (a + lorentzForm a b • b) = lorentzForm a b ^ 2 - 1 := by
  have ha1 := ha.1
  have hb1 := hb.1
  constructor
  · simp only [lorentzForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb1 ⊢
    linear_combination (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 - a 3 * b 3) * hb1
  · simp only [lorentzForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha1 hb1 ⊢
    linear_combination ha1 + (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 - a 3 * b 3) ^ 2 * hb1

/-- The hyperbolic triangle inequality and its reverse, in `cosh` form: with `α = -⟨a,b⟩`,
`γ = -⟨b,c⟩`, `αγ - √(α²-1)√(γ²-1) ≤ -⟨a,c⟩ ≤ αγ + √(α²-1)√(γ²-1)`. -/
theorem lorentz_triangle {a b c : Fin 4 → ℝ} (ha : FutureUnit a) (hb : FutureUnit b)
    (hc : FutureUnit c) :
    lorentzForm a b * lorentzForm b c -
        Real.sqrt (lorentzForm a b ^ 2 - 1) * Real.sqrt (lorentzForm b c ^ 2 - 1) ≤
      -lorentzForm a c ∧
    -lorentzForm a c ≤ lorentzForm a b * lorentzForm b c +
        Real.sqrt (lorentzForm a b ^ 2 - 1) * Real.sqrt (lorentzForm b c ^ 2 - 1) := by
  obtain ⟨hu0, huu⟩ := orth_part_facts ha hb
  have hcb : lorentzForm c b = lorentzForm b c := lorentzForm_comm c b
  obtain ⟨hv0, hvv⟩ := orth_part_facts hc hb
  rw [hcb] at hv0 hvv
  set u := a + lorentzForm a b • b with hu_def
  set v := c + lorentzForm b c • b with hv_def
  have hCS := lorentzForm_sq_le_of_orth hb hu0 hv0
  rw [huu, hvv] at hCS
  have huv : lorentzForm u v = lorentzForm a c + lorentzForm a b * lorentzForm b c := by
    have hb1 := hb.1
    simp only [hu_def, hv_def, lorentzForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb1 ⊢
    linear_combination (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 - a 3 * b 3) *
      (b 0 * c 0 + b 1 * c 1 + b 2 * c 2 - b 3 * c 3) * hb1
  have hα : 0 ≤ lorentzForm a b ^ 2 - 1 := by
    have := lorentzForm_le_neg_one ha hb; nlinarith
  have hγ : 0 ≤ lorentzForm b c ^ 2 - 1 := by
    have := lorentzForm_le_neg_one hb hc; nlinarith
  have hbound : |lorentzForm u v| ≤
      Real.sqrt (lorentzForm a b ^ 2 - 1) * Real.sqrt (lorentzForm b c ^ 2 - 1) := by
    rw [← Real.sqrt_mul hα, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hCS
  rw [abs_le] at hbound
  constructor <;> linarith [hbound.1, hbound.2]

/-! ## The opposite-pair bound on realizations -/

section opposite

variable {r : OctVertex → ℝ} {A : OppositeParams}

/-- The raw Gram entry of an opposite pair. -/
theorem rawGram_opposite (r : OctVertex → ℝ) (A : OppositeParams) (i : Fin 3) :
    rawGram r A (OctVertex.A i) (OctVertex.B i) =
      -(Real.cosh (r (OctVertex.A i) + r (OctVertex.B i))) -
        tOfA A i * Real.sinh (r (OctVertex.A i)) * Real.sinh (r (OctVertex.B i)) := by
  simp [rawGram, OctVertex.A, OctVertex.B]

/-- A realization on the upper sheet consists of future unit vectors. -/
theorem Realization.futureUnit (R : Realization r A) (hsheet : ∀ v, 0 < R.X v 3) (v : OctVertex) :
    FutureUnit (R.X v) :=
  ⟨R.self v, hsheet v⟩

theorem adjacent_A_A_succ (i : Fin 3) : OctVertex.Adjacent (OctVertex.A i) (OctVertex.A (i + 1)) := by
  unfold OctVertex.Adjacent; fin_cases i <;> decide

theorem adjacent_A_succ_B (i : Fin 3) : OctVertex.Adjacent (OctVertex.A (i + 1)) (OctVertex.B i) := by
  unfold OctVertex.Adjacent; fin_cases i <;> decide

/-- The reverse triangle inequality through a common neighbour: on a positive-radius upper-sheet
realization the opposite-pair parameter satisfies `t_i ≥ -2`, i.e. `A_i ≤ 4` (the paper's
`B_i = 4 - A_i ≥ 0`). -/
theorem Realization.tOfA_ge_neg_two (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsheet : ∀ v, 0 < R.X v 3) (i : Fin 3) : -2 ≤ tOfA A i := by
  set u := OctVertex.A i
  set w := OctVertex.A (i + 1)
  set u' := OctVertex.B i
  have hu := R.futureUnit hsheet u
  have hw := R.futureUnit hsheet w
  have hu' := R.futureUnit hsheet u'
  have hab : lorentzForm (R.X u) (R.X w) = -Real.cosh (r u + r w) := R.edge (adjacent_A_A_succ i)
  have hbc : lorentzForm (R.X w) (R.X u') = -Real.cosh (r w + r u') := R.edge (adjacent_A_succ_B i)
  have hac : lorentzForm (R.X u) (R.X u') =
      -(Real.cosh (r u + r u')) - tOfA A i * Real.sinh (r u) * Real.sinh (r u') := by
    rw [R.gram]; exact rawGram_opposite r A i
  have htri := (lorentz_triangle hu hw hu').1
  rw [hab, hbc, hac] at htri
  have hs1 : Real.sqrt ((-Real.cosh (r u + r w)) ^ 2 - 1) = Real.sinh (r u + r w) := by
    have h1 : (-Real.cosh (r u + r w)) ^ 2 - 1 = Real.sinh (r u + r w) ^ 2 := by
      rw [neg_sq, Real.cosh_sq']; ring
    rw [h1, Real.sqrt_sq (sinh_pos_of_pos (by linarith [hr u, hr w])).le]
  have hs2 : Real.sqrt ((-Real.cosh (r w + r u')) ^ 2 - 1) = Real.sinh (r w + r u') := by
    have h1 : (-Real.cosh (r w + r u')) ^ 2 - 1 = Real.sinh (r w + r u') ^ 2 := by
      rw [neg_sq, Real.cosh_sq']; ring
    rw [h1, Real.sqrt_sq (sinh_pos_of_pos (by linarith [hr w, hr u'])).le]
  rw [hs1, hs2] at htri
  -- cosh(r_u + r_w) cosh(r_w + r_u') - sinh(r_u + r_w) sinh(r_w + r_u') = cosh(r_u - r_u')
  have hcos : Real.cosh (r u + r w) * Real.cosh (r w + r u') -
      Real.sinh (r u + r w) * Real.sinh (r w + r u') = Real.cosh (r u - r u') := by
    rw [← Real.cosh_sub]; congr 1; ring
  have hsum := Real.cosh_add (r u) (r u')
  have hdiff := Real.cosh_sub (r u) (r u')
  have hpos : 0 < Real.sinh (r u) * Real.sinh (r u') :=
    mul_pos (sinh_pos_of_pos (hr u)) (sinh_pos_of_pos (hr u'))
  have hkey : -2 * (Real.sinh (r u) * Real.sinh (r u')) ≤ tOfA A i * (Real.sinh (r u) * Real.sinh (r u')) := by
    nlinarith [htri, hcos, hsum, hdiff]
  exact le_of_mul_le_mul_right hkey hpos

/-- `A_i ≤ 4` on any positive-radius realization on the upper sheet. -/
theorem Realization.A_le_four (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsheet : ∀ v, 0 < R.X v 3) (i : Fin 3) : A i ≤ 4 := by
  have := R.tOfA_ge_neg_two hr hsheet i
  unfold tOfA at this; linarith

end opposite

section region

variable {x : OctVertex → ℝ} {A : OppositeParams}

/-- A Lorentz Gram on the upper sheet at `x > 1` gives a realization on the upper sheet. -/
theorem ofLorentzGram_sheet (h : LorentzGram x A) (hx : ∀ v, 1 < x v) (hs : UpperSheet h.Λ) (v : OctVertex) :
    0 < (Realization.ofLorentzGram h hx).X v 3 := by
  show 0 < Real.sinh (radiusOfX (x v)) * h.Λ 3 v
  exact mul_pos (sinh_pos_of_pos (radiusOfX_pos (hx v))) (hs v)

/-- On the partial physical region every opposite-pair parameter is at most `4`. -/
theorem A_le_four_of_mem_physicalSet₁ (e : BlockSplit) {p : JointParams} (hp : p ∈ physicalSet₁ e)
    (i : Fin 3) : p.2 i ≤ 4 := by
  obtain ⟨_, ⟨hx, _⟩, _, h, hs⟩ := hp
  exact (Realization.ofLorentzGram h hx).A_le_four (fun v => radiusOfX_pos (hx v))
    (ofLorentzGram_sheet h hx hs) i

end region

/-! ## The equality case -/

section equality

/-- Cauchy–Schwarz equality on `b^⊥` forces proportionality (positive definiteness). -/
theorem eq_smul_of_lorentzForm_sq_eq {b u v : Fin 4 → ℝ} (hb : FutureUnit b)
    (hu : lorentzForm u b = 0) (hv : lorentzForm v b = 0) (hQ : 0 < lorentzForm u u)
    (heq : lorentzForm u v ^ 2 = lorentzForm u u * lorentzForm v v) :
    v = (lorentzForm u v / lorentzForm u u) • u := by
  set μ := lorentzForm u v / lorentzForm u u with hμ
  have hQ0 : lorentzForm u u ≠ 0 := hQ.ne'
  have hw0 : lorentzForm (v - μ • u) b = 0 := by
    simp only [lorentzForm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    linear_combination hv - μ * hu
  have hww : lorentzForm (v - μ • u) (v - μ • u) = 0 := by
    have hexp : lorentzForm (v - μ • u) (v - μ • u) =
        lorentzForm v v - 2 * μ * lorentzForm u v + μ ^ 2 * lorentzForm u u := by
      simp only [lorentzForm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hfrac : lorentzForm v v - 2 * μ * lorentzForm u v + μ ^ 2 * lorentzForm u u =
        (lorentzForm u u * lorentzForm v v - lorentzForm u v ^ 2) / lorentzForm u u := by
      rw [hμ]; field_simp; ring
    rw [hexp, hfrac, heq, sub_self, zero_div]
  have := eq_zero_of_orth_of_lorentzForm_self_eq_zero hb hw0 hww
  exact (sub_eq_zero.mp this)

/-- Equality in the reverse triangle inequality puts `c` in the span of `a` and `b`. -/
theorem mem_span_of_triangle_eq {a b c : Fin 4 → ℝ} (ha : FutureUnit a) (hb : FutureUnit b)
    (hc : FutureUnit c) (hab : lorentzForm a b < -1)
    (heq : -lorentzForm a c = lorentzForm a b * lorentzForm b c -
      Real.sqrt (lorentzForm a b ^ 2 - 1) * Real.sqrt (lorentzForm b c ^ 2 - 1)) :
    ∃ s t : ℝ, c = s • a + t • b := by
  obtain ⟨hu0, huu⟩ := orth_part_facts ha hb
  have hcb : lorentzForm c b = lorentzForm b c := lorentzForm_comm c b
  obtain ⟨hv0, hvv⟩ := orth_part_facts hc hb
  rw [hcb] at hv0 hvv
  set u := a + lorentzForm a b • b with hu_def
  set v := c + lorentzForm b c • b with hv_def
  have huv : lorentzForm u v = lorentzForm a c + lorentzForm a b * lorentzForm b c := by
    have hb1 := hb.1
    simp only [hu_def, hv_def, lorentzForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb1 ⊢
    linear_combination (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 - a 3 * b 3) *
      (b 0 * c 0 + b 1 * c 1 + b 2 * c 2 - b 3 * c 3) * hb1
  have hα : 0 < lorentzForm a b ^ 2 - 1 := by nlinarith
  have hγ : 0 ≤ lorentzForm b c ^ 2 - 1 := by
    have := lorentzForm_le_neg_one hb hc; nlinarith
  -- the product ⟨u,v⟩ equals √(Q u)√(Q v), so its square is Q u · Q v
  have hprod : lorentzForm u v = Real.sqrt (lorentzForm a b ^ 2 - 1) *
      Real.sqrt (lorentzForm b c ^ 2 - 1) := by rw [huv]; linarith
  have hsq : lorentzForm u v ^ 2 = lorentzForm u u * lorentzForm v v := by
    rw [hprod, huu, hvv, mul_pow, Real.sq_sqrt hα.le, Real.sq_sqrt hγ]
  have hQ : 0 < lorentzForm u u := by rw [huu]; exact hα
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, v = μ • u := ⟨_, eq_smul_of_lorentzForm_sq_eq hb hu0 hv0 hQ hsq⟩
  -- c = v - ⟨b,c⟩ b = μ u - ⟨b,c⟩ b = μ a + (μ ⟨a,b⟩ - ⟨b,c⟩) b
  refine ⟨μ, μ * lorentzForm a b - lorentzForm b c, ?_⟩
  funext k
  have hck : c k = v k - lorentzForm b c * b k := by
    rw [hv_def]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hvk : v k = μ * u k := by rw [hμ]; rfl
  have huk : u k = a k + lorentzForm a b * b k := by rw [hu_def]; rfl
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hck, hvk, huk]
  ring

end equality

/-! ## Strictness: `A_i = 4` with nondegenerate faces forces coincident opposite vertices -/

section strict

variable {r : OctVertex → ℝ} {A : OppositeParams}

/-- Three vectors in the span of two have a singular Lorentz Gram. -/
theorem det_gram_eq_zero_of_span (p q : Fin 4 → ℝ) (a b : Fin 3 → ℝ) :
    (Matrix.of fun j k => lorentzForm (a j • p + b j • q) (a k • p + b k • q)).det = 0 := by
  have hexp : ∀ j k, lorentzForm (a j • p + b j • q) (a k • p + b k • q) =
      a j * a k * lorentzForm p p + (a j * b k + b j * a k) * lorentzForm p q +
        b j * b k * lorentzForm q q := by
    intro j k; simp only [lorentzForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [Matrix.det_fin_three, Matrix.of_apply, hexp]; ring

/-- A face whose three vectors lie in the span of two vectors has a singular raw face minor. -/
theorem det_faceMinor_eq_zero_of_span (R : Realization r A) (f : Fin 6 × Fin 6 × Fin 6)
    (p q : Fin 4 → ℝ) (hspan : ∀ j, ∃ s t : ℝ, R.X (faceVerts f j) = s • p + t • q) :
    (faceMinor (rawGram r A) f).det = 0 := by
  choose a b hab using hspan
  have : faceMinor (rawGram r A) f =
      Matrix.of fun j k => lorentzForm (a j • p + b j • q) (a k • p + b k • q) := by
    ext j k
    simp only [faceMinor, Matrix.submatrix_apply, Matrix.of_apply, ← R.gram, hab]
  rw [this]; exact det_gram_eq_zero_of_span p q a b

/-- A unit future vector proportional to another unit future vector equals it. -/
theorem eq_of_futureUnit_smul {a c : Fin 4 → ℝ} (ha : FutureUnit a) (hc : FutureUnit c) (s : ℝ)
    (h : c = s • a) : c = a := by
  have h1 : lorentzForm c c = s ^ 2 * lorentzForm a a := by
    rw [h]; simp only [lorentzForm, Pi.smul_apply, smul_eq_mul]; ring
  rw [ha.1, hc.1] at h1
  have hs : s ^ 2 = 1 := by linarith
  have hc3 : c 3 = s * a 3 := by rw [h]; rfl
  have hs1 : s = 1 := by
    rcases mul_self_eq_one_iff.mp (show s * s = 1 by rw [← pow_two]; exact hs) with h1 | h1
    · exact h1
    · exfalso; rw [h1] at hc3; linarith [ha.2, hc.2]
  rw [h, hs1, one_smul]

theorem adjacent_A_A_of_ne {i j : Fin 3} (h : j ≠ i) : OctVertex.Adjacent (OctVertex.A i) (OctVertex.A j) :=
  fun e => h (by simpa [OctVertex.A] using e.symm)

theorem adjacent_A_B_of_ne {i j : Fin 3} (h : j ≠ i) : OctVertex.Adjacent (OctVertex.A j) (OctVertex.B i) :=
  fun e => h (by simpa [OctVertex.A, OctVertex.B] using e)

/-- At `t_i = -2` the reverse triangle inequality through any common neighbour is an equality,
so the neighbour's vector lies in the span of the opposite pair's vectors, unless the pair
coincides. -/
theorem Realization.neighbour_mem_span (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsheet : ∀ v, 0 < R.X v 3) (i : Fin 3) (heq : tOfA A i = -2)
    (hne : R.X (OctVertex.A i) ≠ R.X (OctVertex.B i)) {j : Fin 3} (hj : j ≠ i) :
    ∃ s t : ℝ, R.X (OctVertex.A j) = s • R.X (OctVertex.A i) + t • R.X (OctVertex.B i) := by
  set u := OctVertex.A i
  set w := OctVertex.A j
  set u' := OctVertex.B i
  have hu := R.futureUnit hsheet u
  have hw := R.futureUnit hsheet w
  have hu' := R.futureUnit hsheet u'
  have hab : lorentzForm (R.X u) (R.X w) = -Real.cosh (r u + r w) := R.edge (adjacent_A_A_of_ne hj)
  have hbc : lorentzForm (R.X w) (R.X u') = -Real.cosh (r w + r u') := R.edge (adjacent_A_B_of_ne hj)
  have hac : lorentzForm (R.X u) (R.X u') =
      -(Real.cosh (r u + r u')) - tOfA A i * Real.sinh (r u) * Real.sinh (r u') := by
    rw [R.gram]; exact rawGram_opposite r A i
  have hs1 : Real.sqrt ((-Real.cosh (r u + r w)) ^ 2 - 1) = Real.sinh (r u + r w) := by
    have h1 : (-Real.cosh (r u + r w)) ^ 2 - 1 = Real.sinh (r u + r w) ^ 2 := by
      rw [neg_sq, Real.cosh_sq']; ring
    rw [h1, Real.sqrt_sq (sinh_pos_of_pos (by linarith [hr u, hr w])).le]
  have hs2 : Real.sqrt ((-Real.cosh (r w + r u')) ^ 2 - 1) = Real.sinh (r w + r u') := by
    have h1 : (-Real.cosh (r w + r u')) ^ 2 - 1 = Real.sinh (r w + r u') ^ 2 := by
      rw [neg_sq, Real.cosh_sq']; ring
    rw [h1, Real.sqrt_sq (sinh_pos_of_pos (by linarith [hr w, hr u'])).le]
  have hlt : lorentzForm (R.X u) (R.X w) < -1 := by
    rw [hab]; have := Real.one_lt_cosh.mpr (by linarith [hr u, hr w] : r u + r w ≠ 0); linarith
  have hcos : Real.cosh (r u + r w) * Real.cosh (r w + r u') -
      Real.sinh (r u + r w) * Real.sinh (r w + r u') = Real.cosh (r u - r u') := by
    rw [← Real.cosh_sub]; congr 1; ring
  have hequal : -lorentzForm (R.X u) (R.X u') = lorentzForm (R.X u) (R.X w) * lorentzForm (R.X w) (R.X u') -
      Real.sqrt (lorentzForm (R.X u) (R.X w) ^ 2 - 1) * Real.sqrt (lorentzForm (R.X w) (R.X u') ^ 2 - 1) := by
    rw [hab, hbc, hac, hs1, hs2, heq, neg_mul_neg, hcos, Real.cosh_sub, Real.cosh_add]; ring
  obtain ⟨s, t, hst⟩ := mem_span_of_triangle_eq hu hw hu' hlt hequal
  -- X u' = s X u + t X w; if t = 0 the pair coincides
  have ht : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_smul, add_zero] at hst
    exact hne (eq_of_futureUnit_smul hu hu' s hst).symm
  refine ⟨-(s / t), 1 / t, ?_⟩
  have : R.X w = (1 / t) • (R.X u' - s • R.X u) := by
    rw [hst]; funext k; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring
  rw [this]; funext k
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring

theorem faceVerts_012 : faceVerts ((0 : Fin 6), (1 : Fin 6), (2 : Fin 6)) =
    ![OctVertex.A 0, OctVertex.A 1, OctVertex.A 2] := by
  decide

/-- `t_i = -2` with a nondegenerate face `(A 0, A 1, A 2)` forces the opposite pair `A i, B i`
to coincide. -/
theorem Realization.X_eq_of_tOfA_eq_neg_two (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsheet : ∀ v, 0 < R.X v 3) (i : Fin 3) (heq : tOfA A i = -2)
    (hface : (faceMinor (rawGram r A) ((0 : Fin 6), (1 : Fin 6), (2 : Fin 6))).det ≠ 0) :
    R.X (OctVertex.A i) = R.X (OctVertex.B i) := by
  by_contra hne
  apply hface
  apply det_faceMinor_eq_zero_of_span R _ (R.X (OctVertex.A i)) (R.X (OctVertex.B i))
  intro k
  rw [faceVerts_012]
  have hk : ∃ j : Fin 3, (![OctVertex.A 0, OctVertex.A 1, OctVertex.A 2] : Fin 3 → OctVertex) k =
      OctVertex.A j := ⟨k, by fin_cases k <;> rfl⟩
  obtain ⟨j, hj⟩ := hk
  rw [hj]
  by_cases hji : j = i
  · exact ⟨1, 0, by rw [hji, one_smul, zero_smul, add_zero]⟩
  · exact R.neighbour_mem_span hr hsheet i heq hne hji

end strict

/-! ## Coincident opposite vertices, in Gram terms -/

section coincide

variable {r : OctVertex → ℝ} {A : OppositeParams}

/-- Two upper-sheet vectors with Lorentz product `-1` coincide. -/
theorem eq_of_lorentzForm_eq_neg_one {a c : Fin 4 → ℝ} (ha : FutureUnit a) (hc : FutureUnit c)
    (h : lorentzForm a c = -1) : a = c := by
  have h0 : lorentzForm (a - c) a = 0 := by
    rw [lorentzForm_sub_left, ha.1, lorentzForm_comm c a, h]; ring
  have hQ : lorentzForm (a - c) (a - c) = 0 := by
    rw [lorentzForm_sub_left, lorentzForm_sub_right, lorentzForm_sub_right, ha.1, hc.1,
      lorentzForm_comm c a, h]; ring
  exact sub_eq_zero.mp (eq_zero_of_orth_of_lorentzForm_self_eq_zero ha h0 hQ)

/-- The opposite pair `A i, B i` coincides in a positive-radius realization on the upper sheet
exactly when `t_i = -2` and the two radii agree. -/
theorem Realization.X_eq_iff (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsheet : ∀ v, 0 < R.X v 3) (i : Fin 3) :
    R.X (OctVertex.A i) = R.X (OctVertex.B i) ↔
      tOfA A i = -2 ∧ r (OctVertex.A i) = r (OctVertex.B i) := by
  set u := OctVertex.A i
  set u' := OctVertex.B i
  have hu := R.futureUnit hsheet u
  have hu' := R.futureUnit hsheet u'
  have hac : lorentzForm (R.X u) (R.X u') =
      -(Real.cosh (r u + r u')) - tOfA A i * Real.sinh (r u) * Real.sinh (r u') := by
    rw [R.gram]; exact rawGram_opposite r A i
  have hpos : 0 < Real.sinh (r u) * Real.sinh (r u') :=
    mul_pos (sinh_pos_of_pos (hr u)) (sinh_pos_of_pos (hr u'))
  have hsum := Real.cosh_add (r u) (r u')
  have hdiff := Real.cosh_sub (r u) (r u')
  have hge := R.tOfA_ge_neg_two hr hsheet i
  constructor
  · intro heq
    have h1 : lorentzForm (R.X u) (R.X u') = -1 := by rw [heq, hu'.1]
    rw [hac] at h1
    -- cosh(r_u - r_u') ≤ 1 forces r_u = r_u', then t_i = -2
    have hcosh : Real.cosh (r u - r u') ≤ 1 := by nlinarith
    have hr_eq : r u = r u' := by
      by_contra hne
      have := Real.one_lt_cosh.mpr (sub_ne_zero.mpr hne)
      linarith
    refine ⟨?_, hr_eq⟩
    rw [hr_eq] at h1 hsum
    have hs : 0 < Real.sinh (r u') * Real.sinh (r u') :=
      mul_pos (sinh_pos_of_pos (hr u')) (sinh_pos_of_pos (hr u'))
    have hsq := Real.cosh_sq (r u')
    have h2 : tOfA A i * (Real.sinh (r u') * Real.sinh (r u')) =
        -2 * (Real.sinh (r u') * Real.sinh (r u')) := by nlinarith
    exact mul_right_cancel₀ hs.ne' h2
  · rintro ⟨ht, hr_eq⟩
    apply eq_of_lorentzForm_eq_neg_one hu hu'
    rw [hac, ht, hr_eq]
    have hsq := Real.cosh_sq (r u')
    rw [Real.cosh_add]; nlinarith

/-- The open opposite-pair noncoincidence predicate on the joint parameters: no opposite pair has
`A_i = 4` together with equal `x`-values.  For `x > 1` and a positive-radius upper-sheet
realization each conjunct is exactly noncoincidence of that opposite pair
(`oppositeDistinct_iff`); it is not the paper's edge fold-freeness or simple-link condition. -/
def OppositeDistinct (p : JointParams) : Prop :=
  ∀ i, ¬ (p.2 i = 4 ∧ p.1 (OctVertex.A i) = p.1 (OctVertex.B i))

theorem isOpen_oppositeDistinct : IsOpen {p : JointParams | OppositeDistinct p} := by
  have : {p : JointParams | OppositeDistinct p} =
      ⋂ i : Fin 3, ({p : JointParams | p.2 i = 4 ∧ p.1 (OctVertex.A i) = p.1 (OctVertex.B i)})ᶜ := by
    ext p; simp [OppositeDistinct]
  rw [this]
  refine isOpen_iInter_of_finite fun i => ?_
  rw [isOpen_compl_iff]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const
  · exact isClosed_eq ((continuous_apply _).comp continuous_fst) ((continuous_apply _).comp continuous_fst)

end coincide

section region2

variable {x : OctVertex → ℝ} {A : OppositeParams}

/-- The raw face minor at the transported radii is the normalized face minor conjugated by the
diagonal of `sinh r`. -/
theorem faceMinor_rawGram_eq (hx : ∀ v, 1 < x v) (f : Fin 6 × Fin 6 × Fin 6) :
    faceMinor (rawGram (fun v => radiusOfX (x v)) A) f =
      Matrix.diagonal (fun j => Real.sinh (radiusOfX (x (faceVerts f j)))) *
        faceMinor (normalizedGram x A) f *
      Matrix.diagonal (fun j => Real.sinh (radiusOfX (x (faceVerts f j)))) := by
  have hr : ∀ v, 0 < radiusOfX (x v) := fun v => radiusOfX_pos (hx v)
  have hfac := rawGram_factorization (fun v => radiusOfX (x v)) hr A
  have hx' : xOfRadius (fun v => radiusOfX (x v)) = x := funext fun v => xOfRadius_radiusOfX x hx v
  rw [hx'] at hfac
  ext j k
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [faceMinor, Matrix.submatrix_apply]
  rw [hfac, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem det_faceMinor_rawGram_ne_zero (hx : ∀ v, 1 < x v) (hfaces : FacesNondegenerate x A)
    (f : Fin 6 × Fin 6 × Fin 6) (hf : f ∈ octFaces) :
    (faceMinor (rawGram (fun v => radiusOfX (x v)) A) f).det ≠ 0 := by
  rw [faceMinor_rawGram_eq hx f, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hprod : 0 < ∏ j, Real.sinh (radiusOfX (x (faceVerts f j))) :=
    Finset.prod_pos fun j _ => sinh_pos_of_pos (radiusOfX_pos (hx _))
  have := hfaces f hf
  exact mul_ne_zero (mul_ne_zero hprod.ne' this.ne) hprod.ne'

/-- On the partial physical region, `A_i = 4` forces equal `x`-values of the opposite pair (the
realization's opposite vertices coincide). -/
theorem x_eq_of_A_eq_four (e : BlockSplit) {p : JointParams} (hp : p ∈ physicalSet₁ e) (i : Fin 3)
    (h4 : p.2 i = 4) : p.1 (OctVertex.A i) = p.1 (OctVertex.B i) := by
  obtain ⟨_, ⟨hx, _⟩, hfaces, h, hs⟩ := hp
  have hr : ∀ v, 0 < radiusOfX (p.1 v) := fun v => radiusOfX_pos (hx v)
  have hsheet := ofLorentzGram_sheet h hx hs
  have ht : tOfA p.2 i = -2 := by unfold tOfA; linarith
  have hface := det_faceMinor_rawGram_ne_zero hx hfaces ((0 : Fin 6), (1 : Fin 6), (2 : Fin 6))
    (by decide)
  have hXeq := (Realization.ofLorentzGram h hx).X_eq_of_tOfA_eq_neg_two hr hsheet i ht hface
  have := ((Realization.ofLorentzGram h hx).X_eq_iff hr hsheet i).mp hXeq
  have hr_eq : radiusOfX (p.1 (OctVertex.A i)) = radiusOfX (p.1 (OctVertex.B i)) := this.2
  calc p.1 (OctVertex.A i)
      = Real.cosh (radiusOfX (p.1 (OctVertex.A i))) / Real.sinh (radiusOfX (p.1 (OctVertex.A i))) :=
        (coth_radiusOfX (hx _)).symm
    _ = Real.cosh (radiusOfX (p.1 (OctVertex.B i))) / Real.sinh (radiusOfX (p.1 (OctVertex.B i))) := by
        rw [hr_eq]
    _ = p.1 (OctVertex.B i) := coth_radiusOfX (hx _)

/-- On the partial physical region with distinct opposite pairs, `A_i < 4` (the paper's
`B_i = 4 - A_i > 0`). -/
theorem A_lt_four_of_oppositeDistinct (e : BlockSplit) {p : JointParams} (hp : p ∈ physicalSet₁ e)
    (hd : OppositeDistinct p) (i : Fin 3) : p.2 i < 4 :=
  lt_of_le_of_ne (A_le_four_of_mem_physicalSet₁ e hp i) fun h4 => hd i ⟨h4, x_eq_of_A_eq_four e hp i h4⟩

theorem tOfA_add_two_pos_of_oppositeDistinct (e : BlockSplit) {p : JointParams}
    (hp : p ∈ physicalSet₁ e) (hd : OppositeDistinct p) (i : Fin 3) : 0 < 2 + tOfA p.2 i := by
  have := A_lt_four_of_oppositeDistinct e hp hd i; unfold tOfA; linarith

/-- The oriented candidate region with distinct opposite pairs. -/
def physicalSetD (e : BlockSplit) : Set JointParams := physicalSetO e ∩ {p | OppositeDistinct p}

theorem isOpen_physicalLocusD (e : BlockSplit) :
    IsOpen {q : schurZeroLocus e | q.1 ∈ physicalSetD e} := by
  have : {q : schurZeroLocus e | q.1 ∈ physicalSetD e} =
      {q : schurZeroLocus e | q.1 ∈ physicalSetO e} ∩
        (Subtype.val ⁻¹' {p : JointParams | OppositeDistinct p}) := by
    ext q; simp [physicalSetD]
  rw [this]
  exact (isOpen_physicalLocusO e).inter (isOpen_oppositeDistinct.preimage continuous_subtype_val)

def physicalOpensD (e : BlockSplit) : TopologicalSpace.Opens (schurZeroLocus e) :=
  ⟨{q | q.1 ∈ physicalSetD e}, isOpen_physicalLocusD e⟩

theorem physicalOpensD_le_physicalOpensO (e : BlockSplit) : physicalOpensD e ≤ physicalOpensO e :=
  fun _ hq => hq.1

/-- On the region with distinct opposite pairs every `A_i < 4`. -/
theorem A_lt_four_of_mem_physicalOpensD (e : BlockSplit) {q : schurZeroLocus e}
    (hq : q ∈ physicalOpensD e) (i : Fin 3) : q.1.2 i < 4 := by
  have h1 : q ∈ physicalOpens₁ e :=
    physicalOpens₃_le_physicalOpens₁ e (physicalOpensO_le_physicalOpens₃ e hq.1)
  exact A_lt_four_of_oppositeDistinct e h1 hq.2 i

end region2

section anchor

/-- The anchor has distinct opposite pairs (`A = 0 ≠ 4`). -/
theorem anchor_oppositeDistinct : OppositeDistinct ((anchorX, anchorA) : JointParams) := by
  intro i h; have := h.1; simp [anchorA] at this

theorem anchor_mem_physicalOpensD :
    (⟨((anchorX, anchorA) : JointParams), anchor_schurVec⟩ : schurZeroLocus onePairSplit) ∈
      physicalOpensD onePairSplit :=
  ⟨anchor_mem_physicalSetO, anchor_oppositeDistinct⟩

theorem physicalOpensD_onePairSplit_nonempty :
    ((physicalOpensD onePairSplit : Set (schurZeroLocus onePairSplit))).Nonempty :=
  ⟨_, anchor_mem_physicalOpensD⟩

end anchor

section dichotomy

variable {r : OctVertex → ℝ} {A : OppositeParams}

/-- The paper's algebraic alternative at `t_i = -2` (positive-radius upper-sheet realization):
unequal opposite radii make the face minor `(A 0, A 1, A 2)` singular, equal radii make the
opposite pair coincide. -/
theorem Realization.dichotomy_of_tOfA_eq_neg_two (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsheet : ∀ v, 0 < R.X v 3) (i : Fin 3) (heq : tOfA A i = -2) :
    (r (OctVertex.A i) ≠ r (OctVertex.B i) →
      (faceMinor (rawGram r A) ((0 : Fin 6), (1 : Fin 6), (2 : Fin 6))).det = 0) ∧
    (r (OctVertex.A i) = r (OctVertex.B i) → R.X (OctVertex.A i) = R.X (OctVertex.B i)) := by
  constructor
  · intro hne
    by_contra hdet
    have hX := R.X_eq_of_tOfA_eq_neg_two hr hsheet i heq hdet
    exact hne ((R.X_eq_iff hr hsheet i).mp hX).2
  · intro hreq
    exact (R.X_eq_iff hr hsheet i).mpr ⟨heq, hreq⟩

end dichotomy

section parameterLevel

variable {x : OctVertex → ℝ} {A : OppositeParams}

/-- For `x > 1` and a Lorentz factor on the upper sheet, each conjunct of `OppositeDistinct` is
exactly noncoincidence of that opposite pair in the transported realization. -/
theorem oppositeDistinct_iff (h : LorentzGram x A) (hx : ∀ v, 1 < x v) (hs : UpperSheet h.Λ) :
    OppositeDistinct ((x, A) : JointParams) ↔
      ∀ i, (Realization.ofLorentzGram h hx).X (OctVertex.A i) ≠
        (Realization.ofLorentzGram h hx).X (OctVertex.B i) := by
  have hr : ∀ v, 0 < radiusOfX (x v) := fun v => radiusOfX_pos (hx v)
  have hsheet := ofLorentzGram_sheet h hx hs
  have hcoth : ∀ v, Real.cosh (radiusOfX (x v)) / Real.sinh (radiusOfX (x v)) = x v :=
    fun v => coth_radiusOfX (hx v)
  refine forall_congr' fun i => ?_
  rw [Ne, (Realization.ofLorentzGram h hx).X_eq_iff hr hsheet i]
  show ¬ (A i = 4 ∧ x (OctVertex.A i) = x (OctVertex.B i)) ↔
    ¬ (tOfA A i = -2 ∧ radiusOfX (x (OctVertex.A i)) = radiusOfX (x (OctVertex.B i)))
  apply not_congr
  constructor
  · rintro ⟨h4, hxe⟩
    exact ⟨by unfold tOfA; linarith, by rw [hxe]⟩
  · rintro ⟨ht, hre⟩
    refine ⟨by unfold tOfA at ht; linarith, ?_⟩
    rw [← hcoth (OctVertex.A i), ← hcoth (OctVertex.B i), hre]

end parameterLevel

end

end Packing.Octahedron
