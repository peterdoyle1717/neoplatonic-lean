import IdealPrime.CoreTri

/-!
# The variational core, packet C2: the quadrilateral

G1 spec `notes/g1-specs/2026-11-06-idealprime-core-arch2.md` §5. A quadrilateral `ACBD` with diagonal `e = AB`
splits into the faces `(p, q, e)`, `p = BC`, `q = CA`, and `(r, s, e)`, `r = AD`, `s = DB`; the other diagonal
is Ptolemy's `e' = (pr + qs)/e`.

* `tilt_iff`, `pi_le_tilt_iff`, `tilt_le_iff`, `tilt_eq_iff`: the angles opposite `e` add up to more than (at
  least, at most, exactly) `π` iff `(pr + qs)(ps + qr) < e² (pq + rs)` (`≤`, `≥`, `=`);
* `quadM_sub`: the products of the side lengths drop by `(e² (pq + rs) − (pr + qs)(ps + qr))/e` under the flip;
* `flip_tri3`: a non-Delaunay diagonal (opposite angles adding up to at least `π`) of two strict faces flips to
  two strict faces, by direct algebra on Ptolemy's `e'`;
* `cyclic_quad`, `quadQ_cyclic`: in the cocircular case both splittings have the same angles at the sides and the
  same local energy `quadQ = 2 triF + 2 triF − 2π x_e`;
* `angle_at_A_le`: Ptolemy's inequality in the development (`A = 0`, `B = e`, `C = q e^{i a₁}`, `D = r e^{−i a₂}`
  in `ℂ`) bounds the angle opposite `e'` below by the angle of the quadrilateral at `A`;
* `quadQ_flip_le`: flipping a diagonal whose opposite angles add up to at least `π` does not increase `quadQ`
  (the difference is monotone along the diagonal from its cyclic value, with derivative twice the angle excess).
-/

namespace IdealPrime.Core

open Real

lemma angOpp_swap (a b c : ℝ) : angOpp a b c = angOpp a c b := by
  unfold angOpp; congr 1; ring_nf

/-- Strict triangle inequalities from the cosine of the angle opposite `a` and of the angle
opposite `b` lying in `(−1, 1)`. -/
lemma tri3_of_args {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : -1 < (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) ∧ (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) < 1)
    (h₂ : -1 < (c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a) ∧ (c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a) < 1) :
    Tri3 a b c := by
  have hbc : 0 < 2 * b * c := by positivity
  have hca : 0 < 2 * c * a := by positivity
  rw [lt_div_iff₀ hbc, div_lt_iff₀ hbc] at h₁
  rw [lt_div_iff₀ hca, div_lt_iff₀ hca] at h₂
  refine ⟨ha, hb, hc, ?_, ?_, ?_⟩ <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- The cosine of the angle opposite `q` is the same in the triangles `(q, r, e')` and `(q, p, e)`,
given the cyclic relation and Ptolemy. -/
lemma cyc_arg {p q r s e e' : ℝ} (hr : 0 < r) (hp : 0 < p) (he : 0 < e) (he' : 0 < e')
    (hc : e ^ 2 * (p * q + r * s) = (p * r + q * s) * (p * s + q * r))
    (hpt : e * e' = p * r + q * s) :
    (r ^ 2 + e' ^ 2 - q ^ 2) / (2 * r * e') = (p ^ 2 + e ^ 2 - q ^ 2) / (2 * p * e) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have hG : e * ((r ^ 2 + e' ^ 2 - q ^ 2) * (2 * p * e)) = e * ((p ^ 2 + e ^ 2 - q ^ 2) * (2 * r * e')) := by
    linear_combination (-2 * q) * hc + (2 * p * (e * e' + (p * r + q * s)) - 2 * r * (p ^ 2 + e ^ 2 - q ^ 2)) * hpt
  exact mul_left_cancel₀ he.ne' hG

/-- **The cyclic quadrilateral.** Sides `p = BC`, `q = CA`, `r = AD`, `s = DB`, diagonals `e = AB`,
`e' = CD`. If the angles opposite `e` add up to `π` and Ptolemy's relation holds, each side has the
same opposite angle in both triangulations, and the flipped triangles are strict. -/
theorem cyclic_quad {p q r s e e' : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (he : 0 < e) (he' : 0 < e') (t₁ : Tri3 p q e) (t₂ : Tri3 r s e)
    (hcyc : angOpp e p q + angOpp e r s = π) (hpt : e * e' = p * r + q * s) :
    angOpp q r e' = angOpp q p e ∧ angOpp r q e' = angOpp r s e ∧
    angOpp s p e' = angOpp s r e ∧ angOpp p s e' = angOpp p q e ∧
    Tri3 q r e' ∧ Tri3 s p e' := by
  -- the cosine form of `α + α' = π`: `e² (pq + rs) = (pr + qs)(ps + qr)`
  have hc : e ^ 2 * (p * q + r * s) = (p * r + q * s) * (p * s + q * r) := by
    have h1 := t₁.rot.rot; have h2 := t₂.rot.rot
    have := congrArg Real.cos (show angOpp e p q = π - angOpp e r s by linarith)
    rw [Real.cos_pi_sub] at this
    unfold angOpp at this
    rw [Real.cos_arccos h1.arg_mem.1.le h1.arg_mem.2.le,
      Real.cos_arccos h2.arg_mem.1.le h2.arg_mem.2.le, eq_neg_iff_add_eq_zero,
      div_add_div _ _ (by positivity) (by positivity), div_eq_zero_iff] at this
    rcases this with h | h
    · linear_combination (-1 / 2 : ℝ) * h
    · exfalso; have : 0 < 2 * p * q * (2 * r * s) := by positivity
      linarith
  have a1 := cyc_arg hr hp he he' hc hpt
  have a2 := cyc_arg (p := s) (q := r) (r := q) (s := p) hq hs he he' (by linear_combination hc)
    (by linear_combination hpt)
  have a3 := cyc_arg (p := r) (q := s) (r := p) (s := q) hp hr he he' (by linear_combination hc)
    (by linear_combination hpt)
  have a4 := cyc_arg (p := q) (q := p) (r := s) (s := r) hs hq he he' (by linear_combination hc)
    (by linear_combination hpt)
  have m1 := t₁.rot.arg_mem   -- opposite q in (q, e, p)
  have m2 := t₂.arg_mem       -- opposite r in (r, s, e)
  have m3 := t₂.rot.arg_mem   -- opposite s in (s, e, r)
  have m4 := t₁.arg_mem       -- opposite p in (p, q, e)
  have sw : ∀ x y z : ℝ, (x ^ 2 + y ^ 2 - z ^ 2) / (2 * x * y) = (y ^ 2 + x ^ 2 - z ^ 2) / (2 * y * x) :=
    fun x y z => by ring_nf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold angOpp; rw [a1]
  · unfold angOpp; rw [a2]
  · unfold angOpp; rw [a3]
  · unfold angOpp; rw [a4]
  · refine tri3_of_args hq hr he' (by rw [a1, sw]; exact m1) (by rw [sw, a2]; exact m2)
  · refine tri3_of_args hs hp he' (by rw [a3, sw]; exact m3) (by rw [sw, a4]; exact m4)

/-- The local energy of a quadrilateral split by a diagonal of log length `xe` into triangles with
log sides `(x₁, x₂, xe)` and `(x₃, x₄, xe)`: `2f + 2f − 2π xe`. -/
noncomputable def quadQ (x₁ x₂ x₃ x₄ xe : ℝ) : ℝ :=
  2 * triF x₁ x₂ xe + 2 * triF x₃ x₄ xe - 2 * π * xe

/-- **The cocircular flip identity**: in a cyclic quadrilateral (Ptolemy, angles opposite the diagonal
adding up to `π`) both triangulations have the same local energy. -/
theorem quadQ_cyclic {p q r s e e' : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (he : 0 < e) (he' : 0 < e') (t₁ : Tri3 p q e) (t₂ : Tri3 r s e)
    (hcyc : angOpp e p q + angOpp e r s = π) (hpt : e * e' = p * r + q * s) :
    quadQ (log p) (log q) (log r) (log s) (log e) = quadQ (log q) (log r) (log s) (log p) (log e') := by
  obtain ⟨b1, b2, b3, b4, t₃, t₄⟩ := cyclic_quad hp hq hr hs he he' t₁ t₂ hcyc hpt
  have s1 := t₁.angOpp_sum; have s2 := t₂.angOpp_sum
  have s3 := t₃.angOpp_sum; have s4 := t₄.angOpp_sum
  unfold quadQ triF triAng
  simp only [exp_log hp, exp_log hq, exp_log hr, exp_log hs, exp_log he, exp_log he']
  rw [angOpp_swap q e p, angOpp_swap s e r, angOpp_swap r e' q, angOpp_swap p e' s] at *
  rw [b1, b2, b3, b4] at *
  have h1 : angOpp e r s = π - angOpp e p q := by linarith
  have h2 : angOpp e' s p = π - angOpp e' q r := by linarith
  rw [h1, h2, lob_pi_sub, lob_pi_sub]
  ring
open Real

/-- Two angles in `[0, π]` given by cosines add to more than `π` iff the cosines add to less than `0`. -/
lemma pi_lt_arccos_add_iff {c₁ c₂ : ℝ} (h₁ : c₁ ∈ Set.Icc (-1 : ℝ) 1) (h₂ : c₂ ∈ Set.Icc (-1 : ℝ) 1) :
    π < arccos c₁ + arccos c₂ ↔ c₁ + c₂ < 0 := by
  have hn : -c₂ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [h₂.2], by linarith [h₂.1]⟩
  rw [show π < arccos c₁ + arccos c₂ ↔ arccos (-c₂) < arccos c₁ by rw [arccos_neg]; constructor <;> intro h <;> linarith,
    StrictAntiOn.lt_iff_gt Real.strictAntiOn_arccos hn h₁]
  constructor <;> intro h <;> linarith

lemma arccos_add_le_pi_iff {c₁ c₂ : ℝ} (h₁ : c₁ ∈ Set.Icc (-1 : ℝ) 1) (h₂ : c₂ ∈ Set.Icc (-1 : ℝ) 1) :
    arccos c₁ + arccos c₂ ≤ π ↔ 0 ≤ c₁ + c₂ := by
  rw [← not_lt, pi_lt_arccos_add_iff h₁ h₂, not_lt]

lemma arccos_add_eq_pi_iff {c₁ c₂ : ℝ} (h₁ : c₁ ∈ Set.Icc (-1 : ℝ) 1) (h₂ : c₂ ∈ Set.Icc (-1 : ℝ) 1) :
    arccos c₁ + arccos c₂ = π ↔ c₁ + c₂ = 0 := by
  have hn : -c₂ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [h₂.2], by linarith [h₂.1]⟩
  rw [show arccos c₁ + arccos c₂ = π ↔ arccos c₁ = arccos (-c₂) by rw [arccos_neg]; constructor <;> intro h <;> linarith,
    Real.arccos_injOn.eq_iff h₁ hn]
  constructor <;> intro h <;> linarith

lemma Tri3.arg_Icc {a b c : ℝ} (h : Tri3 a b c) :
    (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨h.arg_mem.1.le, h.arg_mem.2.le⟩

/-- The cosine sum across the diagonal `e`, cleared of denominators. -/
lemma cos_sum_sign {p q r s e : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    (p ^ 2 + q ^ 2 - e ^ 2) / (2 * p * q) + (r ^ 2 + s ^ 2 - e ^ 2) / (2 * r * s) =
      ((p * r + q * s) * (p * s + q * r) - e ^ 2 * (p * q + r * s)) / (2 * p * q * r * s) := by
  field_simp; ring

/-- **The tilt criterion.** The angles opposite the diagonal `e` add up to more than `π` iff
`(pr + qs)(ps + qr) < e² (pq + rs)`. -/
theorem tilt_iff {p q r s e : ℝ} (t₁ : Tri3 p q e) (t₂ : Tri3 r s e) :
    π < angOpp e p q + angOpp e r s ↔ (p * r + q * s) * (p * s + q * r) < e ^ 2 * (p * q + r * s) := by
  have h1 := t₁.rot.rot.arg_Icc; have h2 := t₂.rot.rot.arg_Icc
  unfold angOpp
  rw [pi_lt_arccos_add_iff h1 h2, cos_sum_sign t₁.1 t₁.2.1 t₂.1 t₂.2.1]
  have : 0 < 2 * p * q * r * s := by have := t₁.1; have := t₁.2.1; have := t₂.1; have := t₂.2.1; positivity
  rw [div_neg_iff]; constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> [linarith; linarith]
  · intro h; right; exact ⟨by linarith, this⟩

theorem tilt_le_iff {p q r s e : ℝ} (t₁ : Tri3 p q e) (t₂ : Tri3 r s e) :
    angOpp e p q + angOpp e r s ≤ π ↔ e ^ 2 * (p * q + r * s) ≤ (p * r + q * s) * (p * s + q * r) := by
  rw [← not_lt, tilt_iff t₁ t₂, not_lt]

theorem tilt_eq_iff {p q r s e : ℝ} (t₁ : Tri3 p q e) (t₂ : Tri3 r s e) :
    angOpp e p q + angOpp e r s = π ↔ e ^ 2 * (p * q + r * s) = (p * r + q * s) * (p * s + q * r) := by
  have h1 := t₁.rot.rot.arg_Icc; have h2 := t₂.rot.rot.arg_Icc
  unfold angOpp
  rw [arccos_add_eq_pi_iff h1 h2, cos_sum_sign t₁.1 t₁.2.1 t₂.1 t₂.2.1]
  have : 0 < 2 * p * q * r * s := by have := t₁.1; have := t₁.2.1; have := t₂.1; have := t₂.2.1; positivity
  rw [div_eq_zero_iff, or_iff_left this.ne']
  constructor <;> intro h <;> linarith

theorem pi_le_tilt_iff {p q r s e : ℝ} (t₁ : Tri3 p q e) (t₂ : Tri3 r s e) :
    π ≤ angOpp e p q + angOpp e r s ↔ (p * r + q * s) * (p * s + q * r) ≤ e ^ 2 * (p * q + r * s) := by
  rw [le_iff_lt_or_eq, tilt_iff t₁ t₂, eq_comm, tilt_eq_iff t₁ t₂]
  constructor
  · rintro (h | h); exacts [h.le, h.symm.le]
  · intro h; rcases h.lt_or_eq with h | h; exacts [Or.inl h, Or.inr h.symm]

/-- **The product potential.** With Ptolemy's `e e' = pr + qs`, the products of the side lengths of the two
faces drop by `(e² (pq + rs) − (pr + qs)(ps + qr)) / e` under the flip. -/
theorem quadM_sub {p q r s e e' : ℝ} (he : e ≠ 0) (hpt : e * e' = p * r + q * s) :
    p * q * e + r * s * e - (q * r * e' + s * p * e') =
      (e ^ 2 * (p * q + r * s) - (p * r + q * s) * (p * s + q * r)) / e := by
  have : e' = (p * r + q * s) / e := by field_simp; linarith
  subst this; field_simp; ring

/-- The third case of flip nondegeneracy: `e' ≥ q + r` would force `|p − s| ≥ q + r`, against the original
faces. -/
lemma flip_case3 {p q r s e e' : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (he : 0 < e)
    (a1 : p < q + e) (b2 : s < e + r) (a3 : e < p + q) (b3 : e < r + s)
    (ht : (p * r + q * s) * (p * s + q * r) ≤ e ^ 2 * (p * q + r * s)) (hpt : e * e' = p * r + q * s)
    (hc : q + r ≤ e') : False := by
  have hB : e' * (p * s + q * r) ≤ e * (p * q + r * s) := by
    have h := ht; rw [← hpt] at h
    have : e * (e' * (p * s + q * r)) ≤ e * (e * (p * q + r * s)) := by nlinarith
    exact le_of_mul_le_mul_left this he
  have h1 : (q + r) * (p * s + q * r) ≤ e * (p * q + r * s) :=
    le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) hB
  have h2 : e * (q + r) ≤ p * r + q * s := by rw [← hpt]; exact mul_le_mul_of_nonneg_left hc he.le
  have h3 : (q + r) * ((q + r) * (p * s + q * r)) ≤ (p * r + q * s) * (p * q + r * s) := by
    calc (q + r) * ((q + r) * (p * s + q * r)) ≤ (q + r) * (e * (p * q + r * s)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = e * (q + r) * (p * q + r * s) := by ring
      _ ≤ (p * r + q * s) * (p * q + r * s) := mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4 : (q + r) ^ 2 ≤ (p - s) ^ 2 := by
    have hid : (p * r + q * s) * (p * q + r * s) - (q + r) * ((q + r) * (p * s + q * r)) =
        q * r * ((p - s) ^ 2 - (q + r) ^ 2) := by ring
    have : 0 ≤ q * r * ((p - s) ^ 2 - (q + r) ^ 2) := by linarith
    by_contra hX; push Not at hX
    have := mul_neg_of_pos_of_neg (mul_pos hq hr) (by linarith : (p - s) ^ 2 - (q + r) ^ 2 < 0)
    linarith
  rcases le_or_gt s p with hps | hps
  · have : q + r ≤ p - s := by nlinarith
    linarith
  · have : q + r ≤ s - p := by nlinarith
    linarith

/-- **Flip nondegeneracy.** If the angles opposite the diagonal `e` of two strict faces add up to at least `π`,
the two faces of the flipped quadrilateral (Ptolemy's diagonal `e'`) are strict. -/
theorem flip_tri3 {p q r s e e' : ℝ} (t₁ : Tri3 p q e) (t₂ : Tri3 r s e)
    (hnd : π ≤ angOpp e p q + angOpp e r s) (hpt : e * e' = p * r + q * s) :
    Tri3 q r e' ∧ Tri3 s p e' := by
  have ht := (pi_le_tilt_iff t₁ t₂).1 hnd
  obtain ⟨hp, hq, he, a1, a2, a3⟩ := t₁
  obtain ⟨hr, hs, -, b1, b2, b3⟩ := t₂
  have he' : 0 < e' := by
    have : 0 < e * e' := by rw [hpt]; positivity
    exact pos_of_mul_pos_right this he.le
  have ht' : e' * (p * s + q * r) ≤ e * (p * q + r * s) := by
    have h := ht; rw [← hpt] at h
    have : e * (e' * (p * s + q * r)) ≤ e * (e * (p * q + r * s)) := by nlinarith
    exact le_of_mul_le_mul_left this he
  refine ⟨⟨hq, hr, he', ?_, ?_, ?_⟩, ⟨hs, hp, he', ?_, ?_, ?_⟩⟩
  · -- `q ≥ r + e'` would give `e > r + s`
    by_contra hc; push Not at hc
    have : e * (r + e') ≤ e * q := mul_le_mul_of_nonneg_left hc he.le
    nlinarith
  · by_contra hc; push Not at hc
    have : e * (e' + q) ≤ e * r := mul_le_mul_of_nonneg_left hc he.le
    nlinarith
  · by_contra hc; push Not at hc
    exact flip_case3 hp hq hr hs he a1 b2 a3 b3 ht hpt hc
  · by_contra hc; push Not at hc
    have : e * (p + e') ≤ e * s := mul_le_mul_of_nonneg_left hc he.le
    nlinarith
  · by_contra hc; push Not at hc
    have : e * (e' + s) ≤ e * p := mul_le_mul_of_nonneg_left hc he.le
    nlinarith
  · by_contra hc; push Not at hc
    exact flip_case3 hr hs hp hq he b1 a2 b3 a3 (by linarith) (by linarith) hc

/-- `triF` as a function of its third argument has derivative the angle opposite that side. -/
lemma triF_hasDerivAt_x3 {x₁ x₂ y : ℝ} (hT : TriIneq x₁ x₂ y) :
    HasDerivAt (fun x => triF x₁ x₂ x) (triAng y x₁ x₂) y := by
  have h := triF_hasDerivAt_line 0 0 1 hT
  simp only [mul_zero, add_zero, zero_add, mul_one] at h
  have h' := HasDerivAt.comp_add_const y (-y) (by rw [add_neg_cancel]; exact h)
  convert h' using 2 <;> ring_nf

/-- The angle opposite `e'` in `(q, r, e')` is at least the angle at `A` of the developed quadrilateral,
`angOpp p q e + angOpp s e r`, when the latter is at most `π` and `e e' = pr + qs` (Ptolemy's inequality). -/
lemma angle_at_A_le {p q r s e e' : ℝ} (t₁ : Tri3 p q e) (t₂ : Tri3 r s e) (hpt : e * e' = p * r + q * s)
    (hA : angOpp p q e + angOpp s e r ≤ π) :
    angOpp p q e + angOpp s e r ≤ angOpp e' q r := by
  have hp := t₁.1; have hq := t₁.2.1; have he := t₁.2.2.1
  have hr := t₂.1; have hs := t₂.2.1
  set a₁ := angOpp p q e with ha₁
  set a₂ := angOpp s e r with ha₂
  have c₁ : Real.cos a₁ = (q ^ 2 + e ^ 2 - p ^ 2) / (2 * q * e) :=
    Real.cos_arccos t₁.arg_mem.1.le t₁.arg_mem.2.le
  have c₂ : Real.cos a₂ = (e ^ 2 + r ^ 2 - s ^ 2) / (2 * e * r) :=
    Real.cos_arccos t₂.rot.arg_mem.1.le t₂.rot.arg_mem.2.le
  -- the development in `ℂ`: `A = 0`, `B = e`, `C = q e^{i a₁}`, `D = r e^{-i a₂}`
  set C : ℂ := q * Complex.exp (a₁ * Complex.I)
  set D : ℂ := r * Complex.exp (((-a₂ : ℝ) : ℂ) * Complex.I)
  have nC : ‖C‖ = q := by simp [C, Complex.norm_exp_ofReal_mul_I, abs_of_pos hq]
  have nD : ‖D‖ = r := by
    simp only [D, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs, abs_of_pos hr,
      mul_one]
  have sqn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have reC : C.re = q * Real.cos a₁ := by simp [C, Complex.exp_ofReal_mul_I_re]
  have imC : C.im = q * Real.sin a₁ := by simp [C, Complex.exp_ofReal_mul_I_im]
  have reD : D.re = r * Real.cos a₂ := by
    simp only [D, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have imD : D.im = -(r * Real.sin a₂) := by
    simp only [D, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg, mul_neg]
  have hsc₁ := Real.sin_sq_add_cos_sq a₁
  have hsc₂ := Real.sin_sq_add_cos_sq a₂
  have nBC : ‖(e : ℂ) - C‖ = p := by
    have : ‖(e : ℂ) - C‖ ^ 2 = p ^ 2 := by
      rw [sqn]; simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, reC, imC]
      have k : 2 * q * e * Real.cos a₁ = q ^ 2 + e ^ 2 - p ^ 2 := by rw [c₁]; field_simp
      linear_combination q ^ 2 * hsc₁ - k
    exact (pow_left_inj₀ (norm_nonneg _) hp.le two_ne_zero).1 this
  have nBD : ‖(e : ℂ) - D‖ = s := by
    have : ‖(e : ℂ) - D‖ ^ 2 = s ^ 2 := by
      rw [sqn]; simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, reD, imD]
      have k : 2 * e * r * Real.cos a₂ = e ^ 2 + r ^ 2 - s ^ 2 := by rw [c₂]; field_simp
      linear_combination r ^ 2 * hsc₂ - k
    exact (pow_left_inj₀ (norm_nonneg _) hs.le two_ne_zero).1 this
  -- Ptolemy's inequality
  have hP : e * ‖C - D‖ ≤ q * s + r * p := by
    have hid : (e : ℂ) * (C - D) = C * ((e : ℂ) - D) - D * ((e : ℂ) - C) := by ring
    have := congrArg norm hid
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he] at this
    rw [this]
    calc ‖C * ((e : ℂ) - D) - D * ((e : ℂ) - C)‖ ≤ ‖C * ((e : ℂ) - D)‖ + ‖D * ((e : ℂ) - C)‖ := norm_sub_le _ _
      _ = q * s + r * p := by rw [norm_mul C, norm_mul D, nC, nD, nBC, nBD]
  have hCD : ‖C - D‖ ≤ e' := by
    have : e * ‖C - D‖ ≤ e * e' := by rw [hpt]; linarith
    exact le_of_mul_le_mul_left this he
  have hCD2 : ‖C - D‖ ^ 2 = q ^ 2 + r ^ 2 - 2 * q * r * Real.cos (a₁ + a₂) := by
    rw [sqn]; simp only [Complex.sub_re, Complex.sub_im, reC, imC, reD, imD]
    rw [Real.cos_add]; nlinarith [hsc₁, hsc₂]
  -- compare cosines
  have hcos : (q ^ 2 + r ^ 2 - e' ^ 2) / (2 * q * r) ≤ Real.cos (a₁ + a₂) := by
    rw [div_le_iff₀ (by positivity)]
    have : ‖C - D‖ ^ 2 ≤ e' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hCD 2
    nlinarith
  have h0 : 0 ≤ a₁ + a₂ := add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)
  calc a₁ + a₂ = Real.arccos (Real.cos (a₁ + a₂)) := (Real.arccos_cos h0 hA).symm
    _ ≤ angOpp e' q r := Real.arccos_le_arccos hcos

lemma Tri3.swap {a b c : ℝ} (h : Tri3 a b c) : Tri3 b a c :=
  ⟨h.2.1, h.1, h.2.2.1, by linarith [h.2.2.2.2.1], by linarith [h.2.2.2.1], by linarith [h.2.2.2.2.2]⟩

lemma continuous_triF_x3 (a b : ℝ) : Continuous fun x => triF a b x := by
  have h : Continuous ((fun x : ℝ × ℝ × ℝ => triF x.1 x.2.1 x.2.2) ∘ fun x : ℝ => (a, b, x)) :=
    continuous_triF.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  exact h

/-- The lower bound of the strict range of the diagonal: `|p − q| < e_c` where
`e_c² (pq + rs) = (pr + qs)(ps + qr)`, as soon as `|p − q| < r + s`. -/
lemma sub_sq_mul_lt {p q r s : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : (p - q) ^ 2 < (r + s) ^ 2) :
    (p - q) ^ 2 * (p * q + r * s) < (p * r + q * s) * (p * s + q * r) := by
  have : (p * r + q * s) * (p * s + q * r) - (p - q) ^ 2 * (p * q + r * s) = p * q * ((r + s) ^ 2 - (p - q) ^ 2) := by
    ring
  have : 0 < p * q * ((r + s) ^ 2 - (p - q) ^ 2) := mul_pos (mul_pos hp hq) (by linarith)
  linarith

/-- **The flip energy inequality.** If the angles opposite the diagonal `e` add up to at least `π`, flipping
to Ptolemy's diagonal `e'` does not increase the local energy `quadQ`. -/
theorem quadQ_flip_le {p q r s e e' : ℝ} (t₁ : Tri3 p q e) (t₂ : Tri3 r s e)
    (hnd : π ≤ angOpp e p q + angOpp e r s) (hpt : e * e' = p * r + q * s) :
    quadQ (log q) (log r) (log s) (log p) (log e') ≤ quadQ (log p) (log q) (log r) (log s) (log e) := by
  have hp := t₁.1; have hq := t₁.2.1; have he := t₁.2.2.1; have hr := t₂.1; have hs := t₂.2.1
  have he' : 0 < e' := by
    have : 0 < e * e' := by rw [hpt]; positivity
    exact pos_of_mul_pos_right this he.le
  rcases hnd.lt_or_eq with hlt | heq
  swap
  · exact (quadQ_cyclic hp hq hr hs he he' t₁ t₂ heq.symm hpt).symm.le
  set K := (p * r + q * s) * (p * s + q * r) with hK
  set L := p * q + r * s with hL
  have hLpos : 0 < L := by positivity
  have hKpos : 0 < K := by positivity
  have hKe : K < e ^ 2 * L := (tilt_iff t₁ t₂).1 hlt
  set ec := Real.sqrt (K / L) with hec
  have hec_pos : 0 < ec := Real.sqrt_pos.2 (div_pos hKpos hLpos)
  have hec_sq : ec ^ 2 = K / L := Real.sq_sqrt (div_pos hKpos hLpos).le
  have hec_sqL : ec ^ 2 * L = K := by rw [hec_sq]; field_simp
  have hec_lt : ec < e := by
    have : ec ^ 2 < e ^ 2 := by rw [hec_sq, div_lt_iff₀ hLpos]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 he.le this
  -- the strict range contains `[ec, e]`
  have hpq : (p - q) ^ 2 < ec ^ 2 := by
    rw [hec_sq, lt_div_iff₀ hLpos]
    apply sub_sq_mul_lt hp hq
    obtain ⟨-, -, -, a1, a2, a3⟩ := t₁; obtain ⟨-, -, -, b1, b2, b3⟩ := t₂
    nlinarith
  have hrs : (r - s) ^ 2 < ec ^ 2 := by
    rw [hec_sq, lt_div_iff₀ hLpos]
    have := sub_sq_mul_lt (p := r) (q := s) (r := p) (s := q) hr hs (by
      obtain ⟨-, -, -, a1, a2, a3⟩ := t₁; obtain ⟨-, -, -, b1, b2, b3⟩ := t₂
      nlinarith)
    linarith
  have tri_on : ∀ E, ec ≤ E → E ≤ e → Tri3 p q E ∧ Tri3 r s E := by
    intro E h1 h2
    have hE : 0 < E := lt_of_lt_of_le hec_pos h1
    have k1 : |p - q| < E := by
      simpa using (sq_lt_sq.1 hpq).trans_le (by rw [abs_of_pos hec_pos]; exact h1)
    have k2 : |r - s| < E := (sq_lt_sq.1 hrs).trans_le (by rw [abs_of_pos hec_pos]; exact h1)
    obtain ⟨-, -, -, a1, a2, a3⟩ := t₁; obtain ⟨-, -, -, b1, b2, b3⟩ := t₂
    rw [abs_lt] at k1 k2
    exact ⟨⟨hp, hq, hE, by linarith, by linarith, by linarith⟩, ⟨hr, hs, hE, by linarith, by linarith, by linarith⟩⟩
  -- the energy difference along the path
  set c := log (p * r + q * s) with hc
  let Φ : ℝ → ℝ := fun x => quadQ (log p) (log q) (log r) (log s) x - quadQ (log q) (log r) (log s) (log p) (c - x)
  have hΦc : Continuous Φ := by
    simp only [Φ, quadQ]
    have h1 := continuous_triF_x3 (log p) (log q); have h2 := continuous_triF_x3 (log r) (log s)
    have h3 := continuous_triF_x3 (log q) (log r); have h4 := continuous_triF_x3 (log s) (log p)
    have hs' : Continuous fun x : ℝ => c - x := continuous_const.sub continuous_id
    exact (((h1.const_smul (2 : ℝ)).add (h2.const_smul (2 : ℝ))).sub (continuous_const.mul continuous_id)).sub
      ((((h3.comp hs').const_smul (2 : ℝ)).add ((h4.comp hs').const_smul (2 : ℝ))).sub
        (continuous_const.mul hs'))
  -- derivative and its sign in the interior
  have hderiv : ∀ x ∈ Set.Ioo (log ec) (log e), ∃ d, 0 ≤ d ∧ HasDerivAt Φ d x := by
    intro x hx
    set E := exp x with hE
    have hE1 : ec < E := by rw [hE, ← exp_log hec_pos]; exact exp_lt_exp.2 hx.1
    have hE2 : E < e := by rw [hE, ← exp_log he]; exact exp_lt_exp.2 hx.2
    obtain ⟨u₁, u₂⟩ := tri_on E hE1.le hE2.le
    have hEpos : 0 < E := exp_pos x
    set E' := (p * r + q * s) / E with hE'
    have hptE : E * E' = p * r + q * s := by rw [hE']; field_simp
    have hnd : π < angOpp E p q + angOpp E r s := by
      rw [tilt_iff u₁ u₂]
      have : ec ^ 2 < E ^ 2 := pow_lt_pow_left₀ hE1 hec_pos.le two_ne_zero
      nlinarith
    obtain ⟨v₁, v₂⟩ := flip_tri3 u₁ u₂ hnd.le hptE
    have hcx : c - x = log E' := by
      rw [hE', log_div (by positivity) hEpos.ne', hE, log_exp]
    -- derivatives of the four triangle terms
    have d1 := triF_hasDerivAt_x3 (x₁ := log p) (x₂ := log q) (y := x)
      ((triIneq_iff _ _ _).2 (by rw [exp_log hp, exp_log hq]; exact u₁))
    have d2 := triF_hasDerivAt_x3 (x₁ := log r) (x₂ := log s) (y := x)
      ((triIneq_iff _ _ _).2 (by rw [exp_log hr, exp_log hs]; exact u₂))
    have d3 := triF_hasDerivAt_x3 (x₁ := log q) (x₂ := log r) (y := c - x)
      ((triIneq_iff _ _ _).2 (by rw [exp_log hq, exp_log hr, hcx, exp_log (by positivity)]; exact v₁))
    have d4 := triF_hasDerivAt_x3 (x₁ := log s) (x₂ := log p) (y := c - x)
      ((triIneq_iff _ _ _).2 (by rw [exp_log hs, exp_log hp, hcx, exp_log (by positivity)]; exact v₂))
    have dsub : HasDerivAt (fun x : ℝ => c - x) (-1) x := by simpa using (hasDerivAt_id x).const_sub c
    have d3' := d3.comp x dsub
    have d4' := d4.comp x dsub
    have dΦ : HasDerivAt Φ ((2 * triAng x (log p) (log q) + 2 * triAng x (log r) (log s) - 2 * π * 1) -
        (2 * (triAng (c - x) (log q) (log r) * -1) + 2 * (triAng (c - x) (log s) (log p) * -1) - 2 * π * -1)) x := by
      have := ((((d1.const_mul 2).add (d2.const_mul 2)).sub ((hasDerivAt_id x).const_mul (2 * π))).sub
        (((d3'.const_mul 2).add (d4'.const_mul 2)).sub (dsub.const_mul (2 * π))))
      convert this using 1
    refine ⟨_, ?_, dΦ⟩
    -- the angles
    simp only [triAng, hcx, ← hE, exp_log hp, exp_log hq, exp_log hr, exp_log hs, exp_log (by positivity : 0 < E')]
    have sA := u₁.angOpp_sum    -- angOpp p q E + angOpp q E p + angOpp E p q = π
    have sB := u₂.angOpp_sum    -- angOpp r s E + angOpp s E r + angOpp E r s = π
    have pos1 := u₁.rot.angOpp_pos; have pos2 := u₂.angOpp_pos
    have hθA : angOpp p q E + angOpp s E r ≤ π := by linarith
    have hθB : angOpp q E p + angOpp r s E ≤ π := by linarith [u₁.angOpp_pos, u₂.rot.angOpp_pos]
    have kA := angle_at_A_le u₁ u₂ hptE hθA
    have kB := angle_at_A_le (p := q) (q := p) (r := s) (s := r) (e' := E') u₁.swap u₂.swap (by linarith)
      (by rw [angOpp_swap q p E, angOpp_swap r E s]; exact hθB)
    rw [angOpp_swap q p E, angOpp_swap r E s, angOpp_swap E' p s] at kB
    linarith
  have hmono : MonotoneOn Φ (Set.Icc (log ec) (log e)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hΦc.continuousOn
    · intro x hx; rw [interior_Icc] at hx
      obtain ⟨d, -, hd⟩ := hderiv x hx; exact hd.differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      obtain ⟨d, hd0, hd⟩ := hderiv x hx; rw [hd.deriv]; exact hd0
  have hlog : log ec ≤ log e := log_le_log hec_pos hec_lt.le
  have hm := hmono ⟨le_rfl, hlog⟩ ⟨hlog, le_rfl⟩ hlog
  -- `Φ (log ec) = 0` (cyclic) and `Φ (log e)` is the claim
  obtain ⟨w₁, w₂⟩ := tri_on ec le_rfl hec_lt.le
  set ec' := (p * r + q * s) / ec with hec'
  have hptc : ec * ec' = p * r + q * s := by rw [hec']; field_simp
  have hcyc : angOpp ec p q + angOpp ec r s = π := (tilt_eq_iff w₁ w₂).2 (by rw [hec_sqL])
  have h0 := quadQ_cyclic hp hq hr hs hec_pos (by positivity) w₁ w₂ hcyc hptc
  have hcx0 : c - log ec = log ec' := by rw [hec', log_div (by positivity) hec_pos.ne']
  have hcx1 : c - log e = log e' := by
    have : e' = (p * r + q * s) / e := by field_simp; linarith
    rw [this, log_div (by positivity) he.ne']
  simp only [Φ, hcx0, hcx1, h0, sub_self] at hm
  linarith

end IdealPrime.Core
