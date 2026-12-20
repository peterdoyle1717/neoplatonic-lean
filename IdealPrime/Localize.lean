import IdealPrime.LemmaA

/-!
# Localization: a closest pair is a net edge, of degrees six and six

`notes/g1-specs/2026-11-05-idealprime-localize.md`. If some pair of vertices is closer than a net edge
(`-⟨u, v⟩ < 1`), a closest pair `x, y` is joined by a net edge and both have degree six: the hypotheses of
`lemma_A_bound`.

The cusp polygon of `cusp_polygon` is built here at any degree and from any start neighbour `w₀`
(`cusp_polygon_gen`): its marks `b (idx j)` are the developments of the link `linkIter x w₀ j`, and the arm
comparison bounds `-⟨linkIter x w₀ j, y⟩ ≤ q ‖b (idx j)‖²`. Two plane facts count the marks: a unit arc between
marks at radius `≥ 1` subtends at most `π/3` (`sweep_third`), and a two-unit arc less than `π` (`sweep_two`).
If no closest pair were a net edge, the vertices at the least distance from `y` would be closed under adjacency
(`all_far`), so would contain `y`; at a closest net edge the five far marks force degree six (`one_near`).
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset
open scoped Real

noncomputable section

/-! ## Marks at any degree -/

/-- `d` marks per turn at unit arclength, as vertices `b (idx j)`. -/
structure MarksD (b : ℕ → ℂ) (M : ℕ) (idx : ℕ → ℕ) (d : ℕ) : Prop where
  mono : StrictMono idx
  periodic : ∀ j, idx (j + d) = idx j + M
  unit : ∀ j, arcLen b (idx j) (idx (j + 1)) = 1

theorem cis_pi : cis π = -1 := by
  apply Complex.ext <;> simp [cis]

theorem eq_zero_of_mid {p z : ℂ} (hp : ‖p‖ = 1) (h1 : ‖z - p‖ ≤ 1) (h2 : ‖z + p‖ ≤ 1) : z = 0 := by
  have hs1 : ‖z - p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z - p)]
  have hs2 : ‖z + p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z + p)]
  have hp2 : ‖p‖ ^ 2 = 1 := by rw [hp]; norm_num
  rw [Complex.sq_norm, Complex.normSq_apply] at hs1 hs2 hp2
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] at hs1 hs2
  have hre : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have him : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  exact Complex.ext hre him

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

theorem norm_sub_sq_ang {k k' : ℕ} :
    ‖b k' - b k‖ ^ 2 = ‖b k'‖ ^ 2 + ‖b k‖ ^ 2 - 2 * ‖b k'‖ * ‖b k‖ * Real.cos (ang b k' - ang b k) := by
  have e := norm_sub_polar_sq ‖b k'‖ ‖b k‖ (ang b k') (ang b k)
  rw [← hb.polar_ang k', ← hb.polar_ang k] at e
  rw [e, show ang b k - ang b k' = -(ang b k' - ang b k) by ring, Real.cos_neg]

/-- A unit arc between vertices at radius `≥ 1` subtends at most `π/3`, and exactly `π/3` only at radius `1`. -/
theorem sweep_third {k k' : ℕ} (hkk : k ≤ k') (h1 : arcLen b k k' ≤ 1) (hr : 1 ≤ ‖b k‖) (hs : 1 ≤ ‖b k'‖) :
    ang b k' - ang b k ≤ π / 3 ∧ (ang b k' - ang b k = π / 3 → ‖b k‖ = 1) := by
  have hpi := Real.pi_pos
  have hθ0 : 0 ≤ ang b k' - ang b k := sub_nonneg.2 (hb.ang_mono hkk)
  have hlt : ang b k' - ang b k < π := by
    by_contra hc; push Not at hc
    have h := hb.half_turn (hb.ang_zero_le k) (show ang b k + π ≤ ang b k' by linarith)
    rw [hb.bd_ang, hb.bd_ang, hb.arc_ang, hb.arc_ang, ← arcLen_eq_cum b hkk] at h
    linarith
  have hch : ‖b k' - b k‖ ^ 2 ≤ 1 := by
    have := (norm_sub_le_arcLen b hkk).trans h1
    nlinarith [norm_nonneg (b k' - b k)]
  rw [hb.norm_sub_sq_ang] at hch
  set r := ‖b k‖
  set s := ‖b k'‖
  have hcos : 1 / 2 ≤ Real.cos (ang b k' - ang b k) := by
    by_contra hc; push Not at hc
    nlinarith [sq_nonneg (r - s), mul_le_mul hr hs zero_le_one (by linarith : (0 : ℝ) ≤ r)]
  refine ⟨?_, fun he => ?_⟩
  · by_contra hc; push Not at hc
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hlt.le hc
    rw [Real.cos_pi_div_three] at this
    linarith
  · rw [he, Real.cos_pi_div_three] at hch
    nlinarith [sq_nonneg (r - s), mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hs)]

/-- A two-unit arc between vertices at radius `≥ 1` subtends less than `π`. -/
theorem sweep_two {k k' k'' : ℕ} (h1k : k ≤ k') (h2k : k' ≤ k'') (h1 : arcLen b k k' ≤ 1)
    (h2 : arcLen b k' k'' ≤ 1) (hr : 1 ≤ ‖b k‖) (hs : 1 ≤ ‖b k''‖) (hlt : ang b k'' < ang b k + 3 * π) :
    ang b k'' - ang b k < π := by
  have hpi := Real.pi_pos
  have hkk : k ≤ k'' := h1k.trans h2k
  have hA : arcLen b k k'' ≤ 2 := by
    rw [arcLen_eq_cum b hkk]; rw [arcLen_eq_cum b h1k] at h1; rw [arcLen_eq_cum b h2k] at h2; linarith
  by_contra hc; push Not at hc
  rcases hc.lt_or_eq with hgt | heq
  · have h := hb.half_turn_strict (hb.ang_zero_le k) (show ang b k + π < ang b k'' by linarith) hlt
    rw [hb.bd_ang, hb.bd_ang, hb.arc_ang, hb.arc_ang, ← arcLen_eq_cum b hkk] at h
    linarith
  · have h := hb.half_turn (hb.ang_zero_le k) (show ang b k + π ≤ ang b k'' by linarith)
    rw [hb.bd_ang, hb.bd_ang, hb.arc_ang, hb.arc_ang, ← arcLen_eq_cum b hkk] at h
    have hr1 : ‖b k‖ = 1 := by linarith
    have hs1 : ‖b k''‖ = 1 := by linarith
    have hneg : b k'' = -b k := by
      have e1 := hb.polar_ang k''
      have e2 := hb.polar_ang k
      rw [hs1, show ang b k'' = ang b k + π by linarith, cis_add, cis_pi] at e1
      rw [hr1] at e2
      rw [e1, e2]; ring
    have d1 : ‖b k' - b k‖ ≤ 1 := (norm_sub_le_arcLen b h1k).trans h1
    have d2 : ‖b k'' - b k'‖ ≤ 1 := (norm_sub_le_arcLen b h2k).trans h2
    rw [hneg, show -b k - b k' = -(b k' + b k) by ring, norm_neg] at d2
    exact hb.ne_zero k' (eq_zero_of_mid hr1 d1 d2)

variable {idx : ℕ → ℕ} {d : ℕ}

theorem marks_turn (hm : MarksD b M idx d) (i : ℕ) : ang b (idx (i + d)) = ang b (idx i) + 2 * π := by
  rw [hm.periodic, hb.ang_add_period]

theorem marks_d_pos (hm : MarksD b M idx d) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · have := hm.periodic 0
    rw [h, add_zero] at this
    have := hb.pos; omega
  · exact h

/-- All marks at radius `≥ 1`, at most six of them: the first is at radius exactly `1` (and there are six). -/
theorem all_far (hm : MarksD b M idx d) (hd : d ≤ 6) (hfar : ∀ j, 1 ≤ ‖b (idx j)‖) : ‖b (idx 0)‖ = 1 := by
  have hpi := Real.pi_pos
  have hs : ∀ j, ang b (idx (j + 1)) - ang b (idx j) ≤ π / 3 ∧
      (ang b (idx (j + 1)) - ang b (idx j) = π / 3 → ‖b (idx j)‖ = 1) := fun j =>
    hb.sweep_third (hm.mono.monotone (Nat.le_succ j)) (hm.unit j).le (hfar j) (hfar (j + 1))
  have htot : ∑ j ∈ range d, (ang b (idx (j + 1)) - ang b (idx j)) = 2 * π := by
    rw [Finset.sum_range_sub (fun j => ang b (idx j)) d]
    have := hb.marks_turn hm 0
    rw [zero_add] at this
    linarith
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := hb.marks_d_pos hm; omega⟩
  rw [Finset.sum_range_succ'] at htot
  have hrest : ∑ j ∈ range e, (ang b (idx (j + 1 + 1)) - ang b (idx (j + 1))) ≤ e * (π / 3) := by
    calc _ ≤ ∑ _j ∈ range e, π / 3 := Finset.sum_le_sum fun j _ => (hs (j + 1)).1
      _ = e * (π / 3) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have he : (e : ℝ) ≤ 5 := by exact_mod_cast (show e ≤ 5 by omega)
  have h0 := (hs 0).1
  simp only [zero_add] at h0 htot
  exact (hs 0).2 (by simp only [zero_add]; nlinarith)

/-- Marks off a multiple of `d` at radius `≥ 1`, `3 ≤ d ≤ 6`: then `d = 6`. -/
theorem one_near (hm : MarksD b M idx d) (h3 : 3 ≤ d) (hd : d ≤ 6)
    (hfar : ∀ j, j % d ≠ 0 → 1 ≤ ‖b (idx j)‖) : d = 6 := by
  have hpi := Real.pi_pos
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have hfar' : ∀ j, 1 ≤ j → j ≤ e + 1 → 1 ≤ ‖b (idx j)‖ := fun j h1 h2 =>
    hfar j (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hs : ∀ j ∈ range e, ang b (idx (j + 1 + 1)) - ang b (idx (j + 1)) ≤ π / 3 := fun j hj => by
    have hj := Finset.mem_range.1 hj
    exact (hb.sweep_third (hm.mono.monotone (Nat.le_succ _)) (hm.unit (j + 1)).le
      (hfar' _ (by omega) (by omega)) (hfar' _ (by omega) (by omega))).1
  have hsum : ∑ j ∈ range e, (ang b (idx (j + 1 + 1)) - ang b (idx (j + 1))) = ang b (idx (e + 1)) - ang b (idx 1) :=
    Finset.sum_range_sub (fun j => ang b (idx (j + 1))) e
  have hrest : ang b (idx (e + 1)) - ang b (idx 1) ≤ e * (π / 3) := by
    rw [← hsum]
    calc _ ≤ ∑ _j ∈ range e, π / 3 := Finset.sum_le_sum hs
      _ = e * (π / 3) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hturn := hb.marks_turn hm 1
  rw [show 1 + (e + 2) = e + 3 by ring] at hturn
  have hfar3 : 1 ≤ ‖b (idx (e + 3))‖ := hfar _ (by
    rw [show e + 3 = 1 + (e + 2) * 1 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega)
  have hmono1 : ang b (idx 1) ≤ ang b (idx (e + 1)) := hb.ang_mono (hm.mono.monotone (by omega))
  have h2 := hb.sweep_two (hm.mono.monotone (Nat.le_succ (e + 1))) (hm.mono.monotone (Nat.le_succ (e + 2)))
    (hm.unit (e + 1)).le (hm.unit (e + 2)).le (hfar' _ (by omega) le_rfl) hfar3 (by linarith)
  have he : (2 : ℝ) * π < e * (π / 3) + π := by linarith
  have : (3 : ℝ) < e := by nlinarith
  have : 3 < e := by exact_mod_cast this
  omega

end ConvexAround

/-! ## Links -/

theorem linkIter_dedge {N : Net} (hN : N.ClosedOriented) {v a c : Fin N.V} (h : (a, c) ∈ N.linkArcs v)
    (j : ℕ) : (v, N.linkIter v a j) ∈ N.dedges := by
  have hi := iterate_mem_starts hN (List.mem_map.2 ⟨(a, c), h, rfl⟩) j
  rw [← linkIter_eq_iterate] at hi
  obtain ⟨⟨s, t⟩, hst, hs⟩ := List.mem_map.1 hi
  simp only at hs
  subst hs
  exact (dedges_of_mem_linkArcs hst).1

/-- Around the link the start returns only every `deg v` steps. -/
theorem linkIter_ne {N : Net} (hN : N.ClosedOriented) {v a c : Fin N.V} (hL : N.linkCycleB v = true)
    (h : (a, c) ∈ N.linkArcs v) {j : ℕ} (hj : j % N.deg v ≠ 0) : N.linkIter v a j ≠ a := by
  obtain ⟨hp, hne⟩ := linkIter_exact_period hN hL h
  rw [length_linkArcs hN] at hp hne
  have hper : Function.IsPeriodicPt (N.linkNext v) (N.deg v) a := by
    rw [linkIter_eq_iterate] at hp; exact hp
  rw [linkIter_eq_iterate, ← hper.iterate_mod_apply, ← linkIter_eq_iterate]
  have hpos : 0 < N.deg v := by rw [← length_linkArcs hN]; exact List.length_pos_of_mem h
  exact hne _ (Nat.pos_of_ne_zero hj) (Nat.mod_lt _ hpos)

theorem dedge_symm {N : Net} (hN : N.ClosedOriented) {u w : Fin N.V} (h : (u, w) ∈ N.dedges) :
    (w, u) ∈ N.dedges :=
  (closedOriented_parts hN).2.1 _ h

/-! ## The cusp polygon at any degree -/

variable {N : Net} {R : RivinWitness N} {e₁ e₂ : Fin 4 → ℝ}

/-- The sample positions at any degree: `kpos` with `deg x` in place of `6`. -/
noncomputable def kposD (F₀ : TFace R) (Y₀ : Z2) (j : ℕ) : ℤ :=
  -((rhoF F₀ : ℤ) / det2 F₀.pts.1 (fseq F₀ (j % nper R F₀.labs.1)).pts.2.1) *
      det2 Y₀ (fseq F₀ (j % nper R F₀.labs.1)).pts.2.1 +
    (N.deg F₀.labs.1 : ℤ) * (rhoF F₀ : ℤ) * ((j / nper R F₀.labs.1 : ℕ) : ℤ)

theorem kposD_eq (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (j : ℕ) :
    (kposD F₀ Y₀ j : ℝ) = -(rhoF F₀ : ℝ) * fanB F₀ Y₀ j := by
  have hr : j % nper R F₀.labs.1 < nper R F₀.labs.1 := Nat.mod_lt _ (nper_pos F₀)
  have hd0 := (fan_face hXY _ (fseq_X F₀ (j % nper R F₀.labs.1))).1
  have hdvd : det2 F₀.pts.1 (fseq F₀ (j % nper R F₀.labs.1)).pts.2.1 ∣ (rhoF F₀ : ℤ) :=
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hr)))
  have hj : fanB F₀ Y₀ j = fanB F₀ Y₀ (j % nper R F₀.labs.1) -
      (j / nper R F₀.labs.1 : ℕ) * (N.deg F₀.labs.1 : ℝ) := by
    conv_lhs => rw [← Nat.mod_add_div j (nper R F₀.labs.1)]
    rw [fanB_period_mul F₀ hXY]
  have hd0' : (det2 F₀.pts.1 (fseq F₀ (j % nper R F₀.labs.1)).pts.2.1 : ℝ) ≠ 0 := by exact_mod_cast hd0
  rw [hj, kposD, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_neg, Int.cast_div hdvd hd0']
  generalize j / nper R F₀.labs.1 = qq
  simp only [fanB, fanCoord]
  push_cast
  field_simp
  ring

/-- **The cusp polygon at any degree.** For `y ≠ x` with `q = -⟨x, y⟩ < 1`, a cusp frame at `x` with second null
vector `q⁻¹ y`, and a neighbour `w₀` of `x`: a convex polygon around `0` with `deg x` unit marks per turn, the mark
`j` bounding `-⟨linkIter x w₀ j, y⟩` by `q` times its squared radius. -/
theorem cusp_polygon_gen_H (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hH : HingeCmp R) {x y w₀ : Fin N.V}
    (hyx : y ≠ x) (hxw : (x, w₀) ∈ N.dedges) (hL : N.linkCycleB x = true)
    (hq : -mink (R.vec x) (R.vec y) < 1)
    (hF : CuspFrame (R.vec x) ((-mink (R.vec x) (R.vec y))⁻¹ • R.vec y) e₁ e₂) :
    ∃ (b : ℕ → ℂ) (M : ℕ) (idx : ℕ → ℕ), ConvexAround b M ∧ MarksD b M idx (N.deg x) ∧
      ∀ j, -mink (R.vec (N.linkIter x w₀ j)) (R.vec y) ≤ -mink (R.vec x) (R.vec y) * ‖b (idx j)‖ ^ 2 := by
  have hq0 : 0 < -mink (R.vec x) (R.vec y) := neg_mink_pos R hyx.symm
  have hy0 : chart (R.vec x) e₁ e₂ (R.vec y) = 0 := by
    have := chart_smul_m hF (-mink (R.vec x) (R.vec y))
    rwa [smul_inv_smul₀ hq0.ne'] at this
  have hyh : ht (R.vec x) (R.vec y) = -mink (R.vec x) (R.vec y) := by simp only [ht]; rw [mink_comm]
  have hdeg : N.deg x ≠ 0 := by
    obtain ⟨z, hz⟩ := exists_linkArcs_of_dedge hN hxw
    rw [← length_linkArcs hN]; exact (List.length_pos_of_mem hz).ne'
  obtain ⟨F₀, Y₀, hx, hXY, hlY, hb1, hb0⟩ := exists_start (R := R) hN hL hxw hdeg
  have hlX : R.lab F₀.pts.1 = x := F₀.lab_pts.1.trans hx
  subst hx
  have hρ := rhoF_pos F₀ hXY
  have hκ := kposD_eq F₀ hXY
  have hGx : ∀ j, (fseq F₀ j).labs.1 = F₀.labs.1 := fseq_x F₀
  have hv22 : ∀ j, (fseq F₀ j).labs.2.2 = ell F₀ (j + 1) := fseq_far F₀
  set c : ℕ → ℂ := fun j => chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ j)) with hc
  have hcont : ∀ j v, v ≠ F₀.labs.1 → 0 ≤ orient (c j) (c (j + 1)) (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec v)) := by
    intro j v hv
    have := face_orient hF hP (fseq F₀ j) (hGx j) hv
    rwa [hv22] at this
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
      cper := fun j => by simp only [hc]; rw [ell_period]
      cv := fun j i => hcont j _ (ell_ne_x F₀ i).symm
      inside := fun j => by
        rw [← hy0]
        have := face_orient_y hF hP (fseq F₀ j) (hGx j) hyx hq
        rwa [hv22] at this
      inj := fun j j' hj hj' h =>
        ell_inj F₀ hj hj' (chart_inj hF (ell_ne_x F₀ j).symm (ell_ne_x F₀ j').symm h) }
  have hlen : ∀ j, ‖c (j + 1) - c j‖ = ((kposD F₀ Y₀ (j + 1) - kposD F₀ Y₀ j : ℤ) : ℝ) * (1 / rhoF F₀) := by
    intro j
    have := side_len (fseq F₀ j) ((fseq F₀ j).frame (hGx j) hF) hXY (fseq_X F₀ j)
    simp only [TFace.vecs, hGx, hv22] at this
    change ‖chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ (j + 1))) -
      chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (fseq F₀ j).labs.2.1)‖ = _
    rw [this, ← fanB_succ F₀ j]
    change fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1) = _
    push_cast; rw [hκ, hκ]; field_simp; ring
  have hstep := hd.step_len hlen
  refine ⟨sample c (kposD F₀ Y₀), N.deg F₀.labs.1 * rhoF F₀, fun j => rhoF F₀ * j, hd.convexAround, ?_, ?_⟩
  · refine ⟨fun a b h => (Nat.mul_lt_mul_left hρ).2 h, fun j => by ring, fun j => ?_⟩
    simp only [arcLen, hstep, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [show rhoF F₀ * (j + 1) - rhoF F₀ * j = rhoF F₀ by rw [Nat.mul_succ]; omega]
    field_simp
  · -- the mark at `ρ j` is the development of `Y₀ + j X`, labelled `linkIter x w₀ j`
    intro j
    show -mink (R.vec (N.linkIter F₀.labs.1 w₀ j)) (R.vec y) ≤
      -mink (R.vec F₀.labs.1) (R.vec y) * ‖sample c (kposD F₀ Y₀) (rhoF F₀ * j)‖ ^ 2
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
    have harm := arm_at hH (fseq F₀ j') (primitive_of_det2 hW1) hside y
    have hlab : R.lab W = N.linkIter F₀.labs.1 w₀ j := by
      rw [hW, lab_line hN hXY j, hlX, hlY]
    obtain ⟨hDh, hDc⟩ := chart_dev (fseq F₀ j') ((fseq F₀ j').frame (hGx j') hF) hXY (fseq_X F₀ j') hW0
    simp only [TFace.vecs, hGx, hv22] at hDh hDc
    rw [hW1] at hDh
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
    have hsamp : sample c (kposD F₀ Y₀) k = chart (R.vec F₀.labs.1) e₁ e₂ ((fseq F₀ j').dev W) := by
      rw [SampleData.sample_def, ← hj', htp, hDc]; rfl
    have e := hF.neg_mink_chart ((fseq F₀ j').dev_null W) (R.null y) (by rw [hDh]; norm_num)
      (by rw [hyh]; exact hq0.ne')
    rw [hDh, hyh, hy0, sub_zero, ← hsamp] at e
    push_cast at e
    rw [← hlab]
    linarith

theorem cusp_polygon_gen (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) {x y w₀ : Fin N.V}
    (hyx : y ≠ x) (hxw : (x, w₀) ∈ N.dedges) (hL : N.linkCycleB x = true)
    (hq : -mink (R.vec x) (R.vec y) < 1)
    (hF : CuspFrame (R.vec x) ((-mink (R.vec x) (R.vec y))⁻¹ • R.vec y) e₁ e₂) :
    ∃ (b : ℕ → ℂ) (M : ℕ) (idx : ℕ → ℕ), ConvexAround b M ∧ MarksD b M idx (N.deg x) ∧
      ∀ j, -mink (R.vec (N.linkIter x w₀ j)) (R.vec y) ≤ -mink (R.vec x) (R.vec y) * ‖b (idx j)‖ ^ 2 :=
  cusp_polygon_gen_H hN hP (hingeCmp_of_poly hP) hyx hxw hL hq hF

/-! ## Localization -/

/-- A cusp frame at `x` whose second null vector is `q⁻¹ v`, `q = -⟨x, v⟩`. -/
theorem exists_frame_q (R : RivinWitness N) {x v : Fin N.V} (hv : v ≠ x) :
    ∃ e₁ e₂, CuspFrame (R.vec x) ((-mink (R.vec x) (R.vec v))⁻¹ • R.vec v) e₁ e₂ := by
  have hqpos : 0 < -mink (R.vec x) (R.vec v) := neg_mink_pos R hv.symm
  set q := -mink (R.vec x) (R.vec v)
  have hmm : mink (q⁻¹ • R.vec v) (q⁻¹ • R.vec v) = 0 := by
    rw [mink_smul_l, mink_smul_right, R.null v]; ring
  have hlm : mink (R.vec x) (q⁻¹ • R.vec v) = -1 := by
    rw [mink_smul_right, show mink (R.vec x) (R.vec v) = -q by simp [q]]
    field_simp
  exact exists_frame (R.null x) hmm hlm

/-- Some pair is at the least distance, and it is closer than a net edge. -/
theorem exists_closest (hnp : ¬ ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) :
    ∃ x y : Fin N.V, x ≠ y ∧ -mink (R.vec x) (R.vec y) < 1 ∧
      ∀ u v, u ≠ v → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec v) := by
  push Not at hnp
  obtain ⟨u₀, v₀, huv, h1⟩ := hnp
  set S := (Finset.univ : Finset (Fin N.V × Fin N.V)).filter (fun p => p.1 ≠ p.2) with hS
  have hmem : ∀ u v : Fin N.V, u ≠ v → (u, v) ∈ S := fun u v h => by simp [hS, h]
  obtain ⟨⟨x, y⟩, hxy, hmin⟩ := S.exists_min_image (fun p => -mink (R.vec p.1) (R.vec p.2)) ⟨_, hmem _ _ huv⟩
  simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
  exact ⟨x, y, hxy, (hmin _ (hmem _ _ huv)).trans_lt h1, fun u v h => hmin _ (hmem _ _ h)⟩

variable (hP : PolyhedronFaces R.T R.vec) (hN : N.ClosedOriented)
  (hL : ∀ v, N.linkCycleB v = true) (hM : N.maxDeg ≤ 6)
include hP hN hL hM

/-- **Foreign localization.** Some closest pair is a net edge. -/
theorem closest_edge (hC : N.connectedB = true) (hnp : ¬ ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) :
    ∃ x y : Fin N.V, y ≠ x ∧ (x, y) ∈ N.dedges ∧ -mink (R.vec x) (R.vec y) < 1 ∧
      ∀ u v, u ≠ v → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec v) := by
  obtain ⟨x₀, y, hxy₀, hq, hmin⟩ := exists_closest hnp
  by_contra hno
  have hnot : ∀ u, u ≠ y → -mink (R.vec u) (R.vec y) = -mink (R.vec x₀) (R.vec y) → (u, y) ∉ N.dedges := by
    intro u hu he hd
    exact hno ⟨u, y, hu.symm, hd, by rw [he]; exact hq, fun a b hab => by rw [he]; exact hmin a b hab⟩
  set A := (Finset.univ : Finset (Fin N.V)).filter
    (fun u => u ≠ y ∧ -mink (R.vec u) (R.vec y) = -mink (R.vec x₀) (R.vec y)) with hA
  have hq0 : 0 < -mink (R.vec x₀) (R.vec y) := neg_mink_pos R hxy₀
  have hcl : ∀ u w, u ∈ A → N.adjB u w = true → w ∈ A := by
    intro u w hu hadj
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨huy, he⟩ := hu
    have huw : (u, w) ∈ N.dedges := by
      obtain ⟨t, ht⟩ := exists_linkArcs_of_adjB hN hadj
      exact (dedges_of_mem_linkArcs ht).1
    have hwy : w ≠ y := by rintro rfl; exact hnot u huy he huw
    obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R huy.symm
    obtain ⟨b, M, idx, hb, hm, harm⟩ := cusp_polygon_gen hN hP huy.symm huw (hL u) (by rw [he]; exact hq) hF
    obtain ⟨z, hz⟩ := exists_linkArcs_of_dedge hN huw
    have hfar : ∀ j, 1 ≤ ‖b (idx j)‖ := by
      intro j
      have hne : N.linkIter u w j ≠ y := by
        intro h
        exact hnot u huy he (by rw [← h]; exact linkIter_dedge hN hz j)
      have h1 := (hmin _ _ hne).trans (harm j)
      rw [he] at h1
      have h2 : 1 ≤ ‖b (idx j)‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg (b (idx j))]
    have h0 := hb.all_far hm ((deg_le_maxDeg u).trans hM) hfar
    have harm0 := harm 0
    rw [h0, he] at harm0
    simp only [Net.linkIter, one_pow, mul_one] at harm0
    exact ⟨hwy, le_antisymm harm0 (hmin _ _ hwy)⟩
  have hne : A.Nonempty := ⟨x₀, by simp [hA, hxy₀]⟩
  have hy : y ∈ A := by rw [eq_univ_of_adj_closed hC hne hcl]; exact Finset.mem_univ y
  simp [hA] at hy

/-- **Degree six.** At a closest pair joined by a net edge, closer than `1`, the first end has degree six. -/
theorem closest_deg (hC : N.connectedB = true) {x y : Fin N.V} (hyx : y ≠ x) (hxy : (x, y) ∈ N.dedges)
    (hq : -mink (R.vec x) (R.vec y) < 1)
    (hmin : ∀ u, u ≠ y → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec y)) : N.deg x = 6 := by
  have hq0 : 0 < -mink (R.vec x) (R.vec y) := neg_mink_pos R hyx.symm
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hyx
  obtain ⟨b, M, idx, hb, hm, harm⟩ := cusp_polygon_gen hN hP hyx hxy (hL x) hq hF
  obtain ⟨z, hz⟩ := exists_linkArcs_of_dedge hN hxy
  refine hb.one_near hm (three_le_deg hN hC hL x) ((deg_le_maxDeg x).trans hM) fun j hj => ?_
  have h1 := (hmin _ (linkIter_ne hN (hL x) hz hj)).trans (harm j)
  have h2 : 1 ≤ ‖b (idx j)‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg (b (idx j))]

/-- **Localization.** If some pair is closer than a net edge, a closest pair is a net edge with both degrees six. -/
theorem localize (hC : N.connectedB = true) (hnp : ¬ ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) :
    ∃ x y : Fin N.V, y ≠ x ∧ (x, y) ∈ N.dedges ∧ (y, x) ∈ N.dedges ∧ N.deg x = 6 ∧ N.deg y = 6 ∧
      -mink (R.vec x) (R.vec y) < 1 ∧ ∀ u v, u ≠ v → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec v) := by
  obtain ⟨x, y, hyx, hxy, hq, hmin⟩ := closest_edge hP hN hL hM hC hnp
  have hqyx : -mink (R.vec y) (R.vec x) = -mink (R.vec x) (R.vec y) := by rw [mink_comm]
  refine ⟨x, y, hyx, hxy, dedge_symm hN hxy,
    closest_deg hP hN hL hM hC hyx hxy hq fun u hu => hmin u y hu,
    closest_deg hP hN hL hM hC hyx.symm (dedge_symm hN hxy) (by rw [hqyx]; exact hq)
      (fun u hu => by rw [hqyx]; exact hmin u x hu), hq, hmin⟩

end

end IdealPrime
