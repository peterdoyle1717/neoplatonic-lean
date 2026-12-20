import IdealPrime.Localize

/-!
# The cusp polygon at any vertex

`notes/g1-specs/2026-11-05-idealprime-cuspany.md`. `cusp_polygon_gen` takes its interior point from a vertex `y`
closer to `x` than a net edge. Here any vertex `x` and any cusp frame at it will do: the corners of `T` at `x` are
not all on a line (else every vertex would lie in one plane through `x`, `exists_noncollinear`), so the centroid of
three of them is strictly inside (`exists_inside`), and the polygon is translated to put it at `0` (`cusp_any`). The
marks bound the distance to every vertex `v ≠ x` by the arm comparison.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset
open scoped Real

noncomputable section

/-! ## Plane -/

theorem orient_translate (a b z g : ℂ) : orient (a - g) (b - g) (z - g) = orient a b z := by
  simp only [orient, Complex.sub_re, Complex.sub_im]; ring

/-- For `p, p'` on the line `ab`: `|b − a|² · orient p p' z = (s p' − s p) · orient a b z`, `s` the projection on
`b − a`. -/
theorem orient_on_line {a b p p' : ℂ} (z : ℂ) (hp : orient a b p = 0) (hp' : orient a b p' = 0) :
    ‖b - a‖ ^ 2 * orient p p' z =
      (((p' - a).re * (b - a).re + (p' - a).im * (b - a).im) -
        ((p - a).re * (b - a).re + (p - a).im * (b - a).im)) * orient a b z := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [orient, Complex.sub_re, Complex.sub_im] at hp hp' ⊢
  linear_combination
    ((z.re - p.re) * (b.re - a.re) + (z.im - p.im) * (b.im - a.im) -
      (((p'.re - a.re) * (b.re - a.re) + (p'.im - a.im) * (b.im - a.im)) -
        ((p.re - a.re) * (b.re - a.re) + (p.im - a.im) * (b.im - a.im)))) * hp -
    ((z.re - p.re) * (b.re - a.re) + (z.im - p.im) * (b.im - a.im)) * hp'

/-! ## The corners at a vertex -/

variable {N : Net} {R : RivinWitness N} {m e₁ e₂ : Fin 4 → ℝ}

/-- The corner `j` of the cusp polygon at `F₀.labs.1`: the chart point of the link vertex `ell F₀ j`. -/
def cpt (F₀ : TFace R) (e₁ e₂ : Fin 4 → ℝ) (j : ℕ) : ℂ := chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ j))

section Corners

variable (hP : PolyhedronFaces R.T R.vec) (F₀ : TFace R) (hF : CuspFrame (R.vec F₀.labs.1) m e₁ e₂)
include hP hF

theorem cpt_orient (j : ℕ) {v : Fin N.V} (hv : v ≠ F₀.labs.1) :
    0 ≤ orient (cpt F₀ e₁ e₂ j) (cpt F₀ e₁ e₂ (j + 1)) (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec v)) := by
  have := face_orient hF hP (fseq F₀ j) (fseq_x F₀ j) hv
  rwa [fseq_far] at this

theorem cpt_corner (j i : ℕ) : 0 ≤ orient (cpt F₀ e₁ e₂ j) (cpt F₀ e₁ e₂ (j + 1)) (cpt F₀ e₁ e₂ i) :=
  cpt_orient hP F₀ hF j (ell_ne_x F₀ i).symm

omit hP in
theorem cpt_ne (j : ℕ) : cpt F₀ e₁ e₂ j ≠ cpt F₀ e₁ e₂ (j + 1) := fun h =>
  (ne_of_mem_linkArcs R.closed (ell_arc F₀ j)).2.1
    (chart_inj hF (ell_ne_x F₀ j).symm (ell_ne_x F₀ (j + 1)).symm h)

/-- **The corners are not on one line**: otherwise every vertex would lie in the plane of `x` and two of its
neighbours in `T`, against the nonflatness of `P`. -/
theorem exists_noncollinear : ∃ i, 0 < orient (cpt F₀ e₁ e₂ 0) (cpt F₀ e₁ e₂ 1) (cpt F₀ e₁ e₂ i) := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ i, orient (cpt F₀ e₁ e₂ 0) (cpt F₀ e₁ e₂ 1) (cpt F₀ e₁ e₂ i) = 0 := fun i =>
    le_antisymm (hcon i) (cpt_corner hP F₀ hF 0 i)
  set s : ℕ → ℝ := fun i => (cpt F₀ e₁ e₂ i - cpt F₀ e₁ e₂ 0).re * (cpt F₀ e₁ e₂ 1 - cpt F₀ e₁ e₂ 0).re +
    (cpt F₀ e₁ e₂ i - cpt F₀ e₁ e₂ 0).im * (cpt F₀ e₁ e₂ 1 - cpt F₀ e₁ e₂ 0).im with hs
  have hs1 : 0 < s 1 := by
    have hu : cpt F₀ e₁ e₂ 1 - cpt F₀ e₁ e₂ 0 ≠ 0 := sub_ne_zero.2 (cpt_ne F₀ hF 0).symm
    have := Complex.normSq_pos.2 hu
    rw [Complex.normSq_apply] at this
    exact this
  have hsn : s (nper R F₀.labs.1) = 0 := by
    have h := ell_period F₀ 0
    rw [zero_add] at h
    simp only [hs, cpt, h, sub_self, Complex.zero_re, Complex.zero_im, zero_mul, add_zero]
  obtain ⟨j, hj⟩ : ∃ j, s (j + 1) < s j := by
    by_contra hc
    push Not at hc
    have hmono : ∀ k, s 1 ≤ s (k + 1) := fun k => by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact ih.trans (hc _)
    have h := hmono (nper R F₀.labs.1 - 1)
    rw [Nat.sub_add_cancel (nper_pos F₀), hsn] at h
    linarith
  have hz : ∀ v, v ≠ F₀.labs.1 →
      orient (cpt F₀ e₁ e₂ 0) (cpt F₀ e₁ e₂ 1) (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec v)) = 0 := by
    intro v hv
    have e := orient_on_line (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec v)) (h0 j) (h0 (j + 1))
    have h1 := cpt_orient hP F₀ hF j hv
    have h2 := cpt_orient hP F₀ hF 0 hv
    rw [zero_add] at h2
    have hneg : s (j + 1) - s j < 0 := by linarith
    have : s (j + 1) - s j = ((cpt F₀ e₁ e₂ (j + 1) - cpt F₀ e₁ e₂ 0).re * (cpt F₀ e₁ e₂ 1 - cpt F₀ e₁ e₂ 0).re +
        (cpt F₀ e₁ e₂ (j + 1) - cpt F₀ e₁ e₂ 0).im * (cpt F₀ e₁ e₂ 1 - cpt F₀ e₁ e₂ 0).im) -
        ((cpt F₀ e₁ e₂ j - cpt F₀ e₁ e₂ 0).re * (cpt F₀ e₁ e₂ 1 - cpt F₀ e₁ e₂ 0).re +
        (cpt F₀ e₁ e₂ j - cpt F₀ e₁ e₂ 0).im * (cpt F₀ e₁ e₂ 1 - cpt F₀ e₁ e₂ 0).im) := rfl
    rw [← this] at e
    have hl : 0 ≤ ‖cpt F₀ e₁ e₂ 1 - cpt F₀ e₁ e₂ 0‖ ^ 2 *
        orient (cpt F₀ e₁ e₂ j) (cpt F₀ e₁ e₂ (j + 1)) (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec v)) :=
      mul_nonneg (sq_nonneg _) h1
    rw [e] at hl
    exact le_antisymm (by nlinarith) h2
  have hxa : F₀.labs.1 ≠ ell F₀ 0 := ell_ne_x F₀ 0
  have hxb : F₀.labs.1 ≠ ell F₀ 1 := ell_ne_x F₀ 1
  have hab : ell F₀ 0 ≠ ell F₀ 1 := (ne_of_mem_linkArcs R.closed (ell_arc F₀ 0)).2.1
  have hdet : ∀ v, det4 (R.vec F₀.labs.1) (R.vec (ell F₀ 0)) (R.vec (ell F₀ 1)) (R.vec v) = 0 := by
    intro v
    by_cases hv : v = F₀.labs.1
    · rw [hv, det4_eq]; ring
    · have e := hF.det4_chart (ht_pos R hxa.symm).ne' (ht_pos R hxb.symm).ne' (ht_pos R hv).ne'
      have hzv := hz v hv
      simp only [cpt] at hzv
      rw [hzv, mul_zero] at e
      exact (mul_eq_zero.1 e).resolve_right hF.pos.ne'
  have hperp : ∀ v, mink (normal (R.vec F₀.labs.1) (R.vec (ell F₀ 0)) (R.vec (ell F₀ 1))) (R.vec v) = 0 :=
    fun v => by rw [mink_normal]; exact hdet v
  have hnn : mink (normal (R.vec F₀.labs.1) (R.vec (ell F₀ 0)) (R.vec (ell F₀ 1)))
      (normal (R.vec F₀.labs.1) (R.vec (ell F₀ 0)) (R.vec (ell F₀ 1))) ≠ 0 := by
    rw [mink_normal_self, R.null, R.null, R.null]
    have d1 := R.distinct _ _ hxa
    have d2 := R.distinct _ _ hab
    have d3 := R.distinct _ _ hxb
    have : ∀ p q r : ℝ, -(0 * (0 * 0 - q ^ 2) - p * (p * 0 - q * r) + r * (p * q - 0 * r)) = -2 * (p * q * r) :=
      fun p q r => by ring
    rw [this]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero d1 d2) d3)
  obtain ⟨t, -, v, hv⟩ := hP.2
  exact hv.ne' (det4_eq_zero_of_perp' hnn (hperp _) (hperp _) (hperp _) (hperp _))

/-- **A point strictly inside** the cusp polygon: the centroid of three non-collinear corners. -/
theorem exists_inside : ∃ g : ℂ, ∀ j, 0 < orient (cpt F₀ e₁ e₂ j) (cpt F₀ e₁ e₂ (j + 1)) g := by
  obtain ⟨i, hi⟩ := exists_noncollinear hP F₀ hF
  refine ⟨((1 / 3 : ℝ) : ℂ) * (cpt F₀ e₁ e₂ 0 + cpt F₀ e₁ e₂ 1 + cpt F₀ e₁ e₂ i), fun j => ?_⟩
  have h0 := cpt_corner hP F₀ hF j 0
  have h1 := cpt_corner hP F₀ hF j 1
  have h2 := cpt_corner hP F₀ hF j i
  have havg : orient (cpt F₀ e₁ e₂ j) (cpt F₀ e₁ e₂ (j + 1))
      (((1 / 3 : ℝ) : ℂ) * (cpt F₀ e₁ e₂ 0 + cpt F₀ e₁ e₂ 1 + cpt F₀ e₁ e₂ i)) =
      (orient (cpt F₀ e₁ e₂ j) (cpt F₀ e₁ e₂ (j + 1)) (cpt F₀ e₁ e₂ 0) +
        orient (cpt F₀ e₁ e₂ j) (cpt F₀ e₁ e₂ (j + 1)) (cpt F₀ e₁ e₂ 1) +
        orient (cpt F₀ e₁ e₂ j) (cpt F₀ e₁ e₂ (j + 1)) (cpt F₀ e₁ e₂ i)) / 3 := by
    simp only [orient, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_re, Complex.add_im]
    ring
  rw [havg]
  by_contra hc
  push Not at hc
  have e0 : orient (cpt F₀ e₁ e₂ j) (cpt F₀ e₁ e₂ (j + 1)) (cpt F₀ e₁ e₂ 0) = 0 := by linarith
  have e1 : orient (cpt F₀ e₁ e₂ j) (cpt F₀ e₁ e₂ (j + 1)) (cpt F₀ e₁ e₂ 1) = 0 := by linarith
  have e2 : orient (cpt F₀ e₁ e₂ j) (cpt F₀ e₁ e₂ (j + 1)) (cpt F₀ e₁ e₂ i) = 0 := by linarith
  have e := orient_on_line (cpt F₀ e₁ e₂ i) e0 e1
  rw [e2, mul_zero] at e
  have hn : 0 < ‖cpt F₀ e₁ e₂ (j + 1) - cpt F₀ e₁ e₂ j‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 (cpt_ne F₀ hF j).symm); positivity
  have := (mul_eq_zero.1 e).resolve_left hn.ne'
  linarith

end Corners

/-! ## The polygon -/

/-- **The cusp polygon from a given start.** In any cusp frame at `x`, from a face `F₀` at `x` and a Farey point
`Y₀` with `det2 X Y₀ = 1` and `fanB 0 ≥ 0`: a point `g` strictly inside, the sampling data of the corners
`cpt F₀ j − g` at the integer positions `kposD F₀ Y₀` (`= −ρ fanB`, `kposD_eq`), the sides as corners of `T`, steps of
length `1/ρ`, the `deg x` unit marks per turn at `ρ j`, containment of every vertex `v ≠ x`, and the arm bound at
each mark, labelled along the link from `R.lab Y₀`. -/
theorem cusp_from_H (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hH : HingeCmp R) {x : Fin N.V}
    (hF : CuspFrame (R.vec x) m e₁ e₂) (F₀ : TFace R) (Y₀ : Z2) (hx : F₀.labs.1 = x)
    (hXY : det2 F₀.pts.1 Y₀ = 1) (hb0 : 0 ≤ fanB F₀ Y₀ 0) :
    ∃ g : ℂ, SampleData (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) (nper R x) (N.deg x * rhoF F₀) ∧
      (∀ j, ‖cpt F₀ e₁ e₂ (j + 1) - cpt F₀ e₁ e₂ j‖ = (cornerAt R.lift x (fseq F₀ j).t : ℝ)) ∧
      (∀ k, ‖sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) (k + 1) -
        sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) k‖ = 1 / rhoF F₀) ∧
      MarksD (sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀)) (N.deg x * rhoF F₀) (fun j => rhoF F₀ * j)
        (N.deg x) ∧
      (∀ v, v ≠ x → Contains (sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀)) (N.deg x * rhoF F₀)
        (chart (R.vec x) e₁ e₂ (R.vec v) - g)) ∧
      ∀ j v, v ≠ x → -mink (R.vec (N.linkIter x (R.lab Y₀) j)) (R.vec v) ≤
        ht (R.vec x) (R.vec v) * ‖sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) (rhoF F₀ * j) -
          (chart (R.vec x) e₁ e₂ (R.vec v) - g)‖ ^ 2 := by
  have hlX : R.lab F₀.pts.1 = x := F₀.lab_pts.1.trans hx
  subst hx
  set w₀ := R.lab Y₀ with hlY
  obtain ⟨g, hg⟩ := exists_inside hP F₀ hF
  have hρ := rhoF_pos F₀ hXY
  have hκ := kposD_eq F₀ hXY
  have hGx : ∀ j, (fseq F₀ j).labs.1 = F₀.labs.1 := fseq_x F₀
  have hv22 : ∀ j, (fseq F₀ j).labs.2.2 = ell F₀ (j + 1) := fseq_far F₀
  set c : ℕ → ℂ := fun j => cpt F₀ e₁ e₂ j - g with hc
  have hcont : ∀ j v, v ≠ F₀.labs.1 →
      0 ≤ orient (c j) (c (j + 1)) (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec v) - g) := by
    intro j v hv
    simp only [hc, orient_translate]
    exact cpt_orient hP F₀ hF j hv
  have hd : SampleData c (kposD F₀ Y₀) (nper R F₀.labs.1) (N.deg F₀.labs.1 * rhoF F₀) :=
    { pos := nper_pos F₀
      mono := fun j => by
        have h3 := fanB_lt F₀ hXY j
        have : (kposD F₀ Y₀ j : ℝ) < kposD F₀ Y₀ (j + 1) := by
          rw [hκ, hκ]; have : (0 : ℝ) < rhoF F₀ := by exact_mod_cast hρ
          nlinarith
        exact_mod_cast this
      start := by
        have : (kposD F₀ Y₀ 0 : ℝ) ≤ 0 := by
          rw [hκ]; have : (0 : ℝ) < rhoF F₀ := by exact_mod_cast hρ
          nlinarith
        exact_mod_cast this
      kper := fun j => by
        have : (kposD F₀ Y₀ (j + nper R F₀.labs.1) : ℝ) =
            kposD F₀ Y₀ j + ((N.deg F₀.labs.1 * rhoF F₀ : ℕ) : ℤ) := by
          rw [hκ, hκ, fanB_period F₀ hXY]; push_cast; ring
        exact_mod_cast this
      cper := fun j => by simp only [hc, cpt]; rw [ell_period]
      cv := fun j i => hcont j _ (ell_ne_x F₀ i).symm
      inside := fun j => by
        have e := orient_translate (cpt F₀ e₁ e₂ j) (cpt F₀ e₁ e₂ (j + 1)) g g
        rw [sub_self] at e
        simp only [hc]
        rw [e]
        exact hg j
      inj := fun j j' hj hj' h =>
        ell_inj F₀ hj hj' (chart_inj hF (ell_ne_x F₀ j).symm (ell_ne_x F₀ j').symm (sub_left_inj.1 h)) }
  have hcorner : ∀ j, ‖cpt F₀ e₁ e₂ (j + 1) - cpt F₀ e₁ e₂ j‖ =
      (cornerAt R.lift F₀.labs.1 (fseq F₀ j).t : ℝ) := by
    intro j
    have := side_len (fseq F₀ j) ((fseq F₀ j).frame (hGx j) hF) hXY (fseq_X F₀ j)
    simp only [TFace.vecs, hGx, hv22] at this
    change ‖chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ (j + 1))) -
      chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (fseq F₀ j).labs.2.1)‖ = _
    rw [this, ← fanB_succ F₀ j]
    exact fanB_drop F₀ hXY j
  have hlen : ∀ j, ‖c (j + 1) - c j‖ = ((kposD F₀ Y₀ (j + 1) - kposD F₀ Y₀ j : ℤ) : ℝ) * (1 / rhoF F₀) := by
    intro j
    simp only [hc, sub_sub_sub_cancel_right]
    rw [hcorner, ← fanB_drop F₀ hXY j]
    push_cast; rw [hκ, hκ]; field_simp; ring
  have hstep := hd.step_len hlen
  refine ⟨g, hd, hcorner, hstep, ?_, ?_, ?_⟩
  · rw [← hc]
    refine ⟨fun a b h => (Nat.mul_lt_mul_left hρ).2 h, fun j => by ring, fun j => ?_⟩
    simp only [arcLen, hstep, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [show rhoF F₀ * (j + 1) - rhoF F₀ * j = rhoF F₀ by rw [Nat.mul_succ]; omega]
    field_simp
  · intro v hv k
    obtain ⟨j, -, h⟩ := hd.step k
    rw [h]
    exact mul_nonneg (one_div_pos.2 (hd.delta_pos j)).le (hcont j v hv)
  · -- the mark at `ρ j` is the development of `Y₀ + j X`, labelled `linkIter x w₀ j`
    intro j v hv
    show -mink (R.vec (N.linkIter F₀.labs.1 w₀ j)) (R.vec v) ≤
      ht (R.vec F₀.labs.1) (R.vec v) * ‖sample c (kposD F₀ Y₀) (rhoF F₀ * j) -
        (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec v) - g)‖ ^ 2
    set k := rhoF F₀ * j with hk
    obtain ⟨s1, s2⟩ := hd.sideOf_spec k
    set j' := sideOf (kposD F₀ Y₀) k with hj'
    set W : Z2 := Y₀ + (j : ℤ) • F₀.pts.1 with hW
    have hW1 : det2 F₀.pts.1 W = 1 := by rw [hW, det2_line, hXY]
    have hW0 : det2 F₀.pts.1 W ≠ 0 := by rw [hW1]; norm_num
    have hsW : fanCoord F₀.pts.1 Y₀ W = -(j : ℝ) := by
      have e : det2 Y₀ W = -(j : ℤ) * det2 F₀.pts.1 Y₀ := by
        simp only [hW, det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [fanCoord, hW1, e, hXY]; push_cast; ring
    have r1 : (kposD F₀ Y₀ j' : ℝ) ≤ (k : ℝ) := by exact_mod_cast s1
    have r2 : (k : ℝ) < kposD F₀ Y₀ (j' + 1) := by exact_mod_cast s2
    have hkR : (k : ℝ) = rhoF F₀ * j := by rw [hk]; push_cast; ring
    rw [hκ, hkR] at r1 r2
    have hρr : (0 : ℝ) < rhoF F₀ := by exact_mod_cast hρ
    have hBj : -(j : ℝ) ≤ fanB F₀ Y₀ j' := by nlinarith
    have hCj : fanB F₀ Y₀ (j' + 1) < -(j : ℝ) := by nlinarith
    obtain ⟨hBn, hCn, hlt⟩ := fan_face hXY (fseq F₀ j') (fseq_X F₀ j')
    have eB : fanB F₀ Y₀ j' = fanCoord F₀.pts.1 Y₀ (fseq F₀ j').pts.2.1 := rfl
    have eC : fanB F₀ Y₀ (j' + 1) = fanCoord F₀.pts.1 Y₀ (fseq F₀ j').pts.2.2 := fanB_succ F₀ j'
    have hside : side (fseq F₀ j').pts.2.1 (fseq F₀ j').pts.2.2 W ≤ 0 := by
      have hs := side_fan hXY hBn hCn hW0
      have : (side (fseq F₀ j').pts.2.1 (fseq F₀ j').pts.2.2 W : ℝ) ≤ 0 := by
        rw [hs]
        apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        rw [hsW, ← eB, ← eC]
        have h1 : -(j : ℝ) - fanB F₀ Y₀ j' ≤ 0 := by linarith
        have h2 : fanB F₀ Y₀ (j' + 1) - -(j : ℝ) < 0 := by linarith
        have h3 : fanB F₀ Y₀ (j' + 1) - fanB F₀ Y₀ j' < 0 := by linarith
        nlinarith [mul_nonneg_of_nonpos_of_nonpos h1 h2.le]
      exact_mod_cast this
    have harm := arm_at hH (fseq F₀ j') (primitive_of_det2 hW1) hside v
    have hlab : R.lab W = N.linkIter F₀.labs.1 w₀ j := by
      rw [hW, lab_line hN hXY j, hlX, hlY]
    obtain ⟨hDh, hDc⟩ := chart_dev (fseq F₀ j') ((fseq F₀ j').frame (hGx j') hF) hXY (fseq_X F₀ j') hW0
    simp only [TFace.vecs, hGx, hv22] at hDh hDc
    rw [hW1] at hDh
    rw [show (fseq F₀ j').labs.2.1 = ell F₀ j' from rfl] at hDc
    have htp : tpar (kposD F₀ Y₀) j' k = (fanCoord F₀.pts.1 Y₀ W - fanCoord F₀.pts.1 Y₀ (fseq F₀ j').pts.2.1) /
        (fanCoord F₀.pts.1 Y₀ (fseq F₀ j').pts.2.2 - fanCoord F₀.pts.1 Y₀ (fseq F₀ j').pts.2.1) := by
      have hden : fanB F₀ Y₀ (j' + 1) - fanB F₀ Y₀ j' ≠ 0 := by linarith
      simp only [tpar]; push_cast
      rw [hκ, hκ, hkR, hsW, ← eB, ← eC]
      have hden2 : -(rhoF F₀ : ℝ) * fanB F₀ Y₀ (j' + 1) - -(rhoF F₀ : ℝ) * fanB F₀ Y₀ j' ≠ 0 := by
        have : -(rhoF F₀ : ℝ) * fanB F₀ Y₀ (j' + 1) - -(rhoF F₀ : ℝ) * fanB F₀ Y₀ j' =
          -(rhoF F₀ : ℝ) * (fanB F₀ Y₀ (j' + 1) - fanB F₀ Y₀ j') := by ring
        rw [this]; exact mul_ne_zero (by linarith) hden
      rw [div_eq_div_iff hden2 hden]
      ring
    have hsamp : sample c (kposD F₀ Y₀) k = chart (R.vec F₀.labs.1) e₁ e₂ ((fseq F₀ j').dev W) - g := by
      rw [SampleData.sample_def, ← hj', htp, hDc]
      simp only [hc, cpt]
      ring
    have e := hF.neg_mink_chart ((fseq F₀ j').dev_null W) (R.null v) (by rw [hDh]; norm_num) (ht_pos R hv).ne'
    rw [hDh] at e
    push_cast at e
    have hn : sample c (kposD F₀ Y₀) k - (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec v) - g) =
        chart (R.vec F₀.labs.1) e₁ e₂ ((fseq F₀ j').dev W) - chart (R.vec F₀.labs.1) e₁ e₂ (R.vec v) := by
      rw [hsamp]; ring
    rw [hn, ← hlab]
    linarith

theorem cusp_from (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) {x : Fin N.V}
    (hF : CuspFrame (R.vec x) m e₁ e₂) (F₀ : TFace R) (Y₀ : Z2) (hx : F₀.labs.1 = x)
    (hXY : det2 F₀.pts.1 Y₀ = 1) (hb0 : 0 ≤ fanB F₀ Y₀ 0) :
    ∃ g : ℂ, SampleData (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) (nper R x) (N.deg x * rhoF F₀) ∧
      (∀ j, ‖cpt F₀ e₁ e₂ (j + 1) - cpt F₀ e₁ e₂ j‖ = (cornerAt R.lift x (fseq F₀ j).t : ℝ)) ∧
      (∀ k, ‖sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) (k + 1) -
        sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) k‖ = 1 / rhoF F₀) ∧
      MarksD (sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀)) (N.deg x * rhoF F₀) (fun j => rhoF F₀ * j)
        (N.deg x) ∧
      (∀ v, v ≠ x → Contains (sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀)) (N.deg x * rhoF F₀)
        (chart (R.vec x) e₁ e₂ (R.vec v) - g)) ∧
      ∀ j v, v ≠ x → -mink (R.vec (N.linkIter x (R.lab Y₀) j)) (R.vec v) ≤
        ht (R.vec x) (R.vec v) * ‖sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) (rhoF F₀ * j) -
          (chart (R.vec x) e₁ e₂ (R.vec v) - g)‖ ^ 2 :=
  cusp_from_H hN hP (hingeCmp_of_poly hP) hF F₀ Y₀ hx hXY hb0

/-- **The cusp polygon at any vertex, with its construction**: `cusp_from` at `exists_start`'s face. -/
theorem cusp_any_data_H (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hH : HingeCmp R) {x w₀ : Fin N.V}
    (hxw : (x, w₀) ∈ N.dedges) (hL : N.linkCycleB x = true) (hF : CuspFrame (R.vec x) m e₁ e₂) :
    ∃ (F₀ : TFace R) (Y₀ : Z2) (g : ℂ), F₀.labs.1 = x ∧ det2 F₀.pts.1 Y₀ = 1 ∧ R.lab Y₀ = w₀ ∧
      fanB F₀ Y₀ 1 < 0 ∧ 0 ≤ fanB F₀ Y₀ 0 ∧
      SampleData (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) (nper R x) (N.deg x * rhoF F₀) ∧
      (∀ j, ‖cpt F₀ e₁ e₂ (j + 1) - cpt F₀ e₁ e₂ j‖ = (cornerAt R.lift x (fseq F₀ j).t : ℝ)) ∧
      MarksD (sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀)) (N.deg x * rhoF F₀) (fun j => rhoF F₀ * j)
        (N.deg x) ∧
      (∀ v, v ≠ x → Contains (sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀)) (N.deg x * rhoF F₀)
        (chart (R.vec x) e₁ e₂ (R.vec v) - g)) ∧
      ∀ j v, v ≠ x → -mink (R.vec (N.linkIter x w₀ j)) (R.vec v) ≤
        ht (R.vec x) (R.vec v) * ‖sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) (rhoF F₀ * j) -
          (chart (R.vec x) e₁ e₂ (R.vec v) - g)‖ ^ 2 := by
  have hdeg : N.deg x ≠ 0 := by
    obtain ⟨z, hz⟩ := exists_linkArcs_of_dedge hN hxw
    rw [← length_linkArcs hN]; exact (List.length_pos_of_mem hz).ne'
  obtain ⟨F₀, Y₀, hx, hXY, hlY, hb1, hb0⟩ := exists_start (R := R) hN hL hxw hdeg
  obtain ⟨g, hd, hcorner, -, hm, hcon, harm⟩ := cusp_from_H hN hP hH hF F₀ Y₀ hx hXY hb0
  subst hlY
  exact ⟨F₀, Y₀, g, hx, hXY, rfl, hb1, hb0, hd, hcorner, hm, hcon, harm⟩

theorem cusp_any_data (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) {x w₀ : Fin N.V}
    (hxw : (x, w₀) ∈ N.dedges) (hL : N.linkCycleB x = true) (hF : CuspFrame (R.vec x) m e₁ e₂) :
    ∃ (F₀ : TFace R) (Y₀ : Z2) (g : ℂ), F₀.labs.1 = x ∧ det2 F₀.pts.1 Y₀ = 1 ∧ R.lab Y₀ = w₀ ∧
      fanB F₀ Y₀ 1 < 0 ∧ 0 ≤ fanB F₀ Y₀ 0 ∧
      SampleData (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) (nper R x) (N.deg x * rhoF F₀) ∧
      (∀ j, ‖cpt F₀ e₁ e₂ (j + 1) - cpt F₀ e₁ e₂ j‖ = (cornerAt R.lift x (fseq F₀ j).t : ℝ)) ∧
      MarksD (sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀)) (N.deg x * rhoF F₀) (fun j => rhoF F₀ * j)
        (N.deg x) ∧
      (∀ v, v ≠ x → Contains (sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀)) (N.deg x * rhoF F₀)
        (chart (R.vec x) e₁ e₂ (R.vec v) - g)) ∧
      ∀ j v, v ≠ x → -mink (R.vec (N.linkIter x w₀ j)) (R.vec v) ≤
        ht (R.vec x) (R.vec v) * ‖sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) (rhoF F₀ * j) -
          (chart (R.vec x) e₁ e₂ (R.vec v) - g)‖ ^ 2 :=
  cusp_any_data_H hN hP (hingeCmp_of_poly hP) hxw hL hF

/-- **The cusp polygon at any vertex.** In any cusp frame at `x`, translated by a point `g` strictly inside: a convex
polygon around `0` with `deg x` unit marks per turn starting at a neighbour `w₀`, whose corners are chart points of
vertices `v ≠ x`, which contains the chart point of every vertex `v ≠ x`, and whose mark `j` bounds
`-⟨linkIter x w₀ j, v⟩` by `ht v` times the squared distance to `v`. -/
theorem cusp_any (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) {x w₀ : Fin N.V}
    (hxw : (x, w₀) ∈ N.dedges) (hL : N.linkCycleB x = true) (hF : CuspFrame (R.vec x) m e₁ e₂) :
    ∃ (g : ℂ) (b : ℕ → ℂ) (M : ℕ) (idx : ℕ → ℕ), ConvexAround b M ∧ MarksD b M idx (N.deg x) ∧
      (∀ v, v ≠ x → Contains b M (chart (R.vec x) e₁ e₂ (R.vec v) - g)) ∧
      (∀ k, IsCorner b M k → ∃ v, v ≠ x ∧ b k = chart (R.vec x) e₁ e₂ (R.vec v) - g) ∧
      ∀ j v, v ≠ x → -mink (R.vec (N.linkIter x w₀ j)) (R.vec v) ≤
        ht (R.vec x) (R.vec v) * ‖b (idx j) - (chart (R.vec x) e₁ e₂ (R.vec v) - g)‖ ^ 2 := by
  obtain ⟨F₀, Y₀, g, hx, -, -, -, -, hd, -, hm, hcon, harm⟩ := cusp_any_data hN hP hxw hL hF
  subst hx
  refine ⟨g, _, _, _, hd.convexAround, hm, hcon, fun k hk => ?_, harm⟩
  obtain ⟨j, hj⟩ := hd.isCorner_sample hk
  exact ⟨ell F₀ j, (ell_ne_x F₀ j).symm, hj⟩

end

end IdealPrime
