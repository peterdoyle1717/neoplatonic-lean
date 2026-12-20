import IdealPrime.Support

/-!
# Charts of a flat edge: general setup (IdealPrime)

Split from `Flat.lean` (informal-proof G1 spec `notes/g1-specs/2026-11-06-informal-noflat.md` §3, statements
unchanged): plane facts, the frame at the other end of a unit edge and the cross formula, support along link arcs,
the reduction of a degenerate face to a flat edge (`_H` forms, taking the hinge comparison), link positions,
primality's common neighbour, the two normalized charts of a flat edge, and chain length. The library's own flat-edge
route (`two_cusp`, `endgame`, `flat_false`) stays in `TwoCusp.lean` and `Flat.lean`.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset

variable {ℓ m e₁ e₂ : Fin 4 → ℝ}

/-! ## Plane facts -/

theorem orient_mul (w p q r : ℂ) : orient (w * p) (w * q) (w * r) = ‖w‖ ^ 2 * orient p q r := by
  rw [norm_sq_eq_re_im]
  simp only [orient, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]; ring

theorem orient_left (p q : ℂ) : orient p q p = 0 := by simp only [orient, sub_self, Complex.zero_re, Complex.zero_im]; ring

theorem orient_mid (p q : ℂ) : orient p q q = 0 := by simp only [orient]; ring

theorem orient_neg_one (w : ℂ) : orient (-1) 0 w = w.im := by
  simp only [orient, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    Complex.zero_re, Complex.zero_im]; ring

theorem orient_one (w : ℂ) : orient 1 0 w = -w.im := by
  simp only [orient, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.zero_re,
    Complex.zero_im]; ring

theorem orient_zero_one (w : ℂ) : orient w 0 1 = w.im := by
  simp only [orient, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.zero_re,
    Complex.zero_im]; ring

/-- A point on the line through `a ≠ b`. -/
theorem line_param {a b x : ℂ} (hab : a ≠ b) (h : orient a b x = 0) : ∃ t : ℝ, x = a + (t : ℂ) * (b - a) := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  refine ⟨((x - a) / (b - a)).re, ?_⟩
  have him : ((x - a) / (b - a)).im = 0 := by
    rw [Complex.div_im, ← sub_div,
      show (x - a).im * (b - a).re - (x - a).re * (b - a).im = orient a b x by simp only [orient]; ring, h, zero_div]
  have hw : ((((x - a) / (b - a)).re : ℝ) : ℂ) = (x - a) / (b - a) := Complex.ext (by simp) (by simp [him])
  rw [hw, div_mul_cancel₀ _ hne]; ring

theorem norm_param {a b x : ℂ} {t : ℝ} (hx : x = a + (t : ℂ) * (b - a)) :
    ‖x - a‖ ^ 2 = t ^ 2 * ‖b - a‖ ^ 2 ∧ ‖x - b‖ ^ 2 = (1 - t) ^ 2 * ‖b - a‖ ^ 2 := by
  subst hx
  simp only [norm_sq_eq_re_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  constructor <;> ring

theorem norm_eq_one_of_sq {z : ℂ} (h : ‖z‖ ^ 2 = 1) : ‖z‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h

theorem one_le_norm_of_sq {z : ℂ} (h : 1 ≤ ‖z‖ ^ 2) : 1 ≤ ‖z‖ := by nlinarith [norm_nonneg z]

theorem norm_conj_mul (ω w : ℂ) (hω : ‖ω‖ = 1) : ‖starRingEnd ℂ ω * w‖ = ‖w‖ := by
  rw [norm_mul, Complex.norm_conj, hω, one_mul]

/-! ## The two charts of an edge -/

/-- The frame at the other end of a unit edge. -/
theorem CuspFrame.swap1 (hF : CuspFrame ℓ m e₁ e₂) : CuspFrame m ℓ e₁ (-e₂) := by
  have h := hF.swap one_pos
  rwa [inv_one, one_smul, one_smul] at h

/-- **The cross formula** (G1 fix 2: directly from `mink_eq`). A point at height one over `ℓ` and a point at height
one over `m`: `-⟨y, y'⟩ = |z_y z'_{y'} − 1|²`. -/
theorem CuspFrame.cross (hF : CuspFrame ℓ m e₁ e₂) {y y' : Fin 4 → ℝ} (hy0 : mink y y = 0)
    (hy0' : mink y' y' = 0) (hy : ht ℓ y = 1) (hy' : ht m y' = 1) :
    -mink y y' = ‖chart ℓ e₁ e₂ y * chart m e₁ (-e₂) y' - 1‖ ^ 2 := by
  have hG := hF.swap1
  have e := hF.mink_eq y y'
  have n1 : ht ℓ y ≠ 0 := by rw [hy]; norm_num
  have n2 : ht m y' ≠ 0 := by rw [hy']; norm_num
  have h1 := hF.mink_m hy0 n1
  have h2 := hG.mink_m hy0' n2
  have r1 := chart_re (e₁ := e₁) (e₂ := e₂) n1
  have i1 := chart_im (e₁ := e₁) (e₂ := e₂) n1
  have r2 := chart_re (e₁ := e₁) (e₂ := -e₂) n2
  have i2 := chart_im (e₁ := e₁) (e₂ := -e₂) n2
  have l1 : mink y ℓ = -1 := by have : ht ℓ y = -mink y ℓ := rfl; linarith
  have l2 : mink y' m = -1 := by have : ht m y' = -mink y' m := rfl; linarith
  rw [mink_neg_r] at i2
  rw [hy] at h1 r1 i1
  rw [hy'] at h2 r2 i2
  rw [norm_sq_eq_re_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im]
  rw [e, h1, h2, l1, l2, r1, i1, r2, show mink y' e₂ = -(1 * (chart m e₁ (-e₂) y').im) by linarith]
  ring

/-! ## The net in the charts -/

variable {N : Net} {R : RivinWitness N}

theorem ht_vec_one {u y : Fin N.V} (h : -mink (R.vec u) (R.vec y) = 1) : ht (R.vec u) (R.vec y) = 1 := by
  simp only [ht]; rw [mink_comm]; exact h

/-- An arc of the link at `u` is a face rotation. -/
theorem arc_rot (hN : N.ClosedOriented) {u x y : Fin N.V} : (x, y) ∈ N.linkArcs u ↔ (y, u) ∈ N.linkArcs x := by
  rw [mem_linkArcs_iff hN, mem_linkArcs_iff hN]; tauto

theorem unit_re_im {z : ℂ} (h : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  rw [← norm_sq_eq_re_im, h]; norm_num

/-- Support along an arc of a link. -/
theorem arc_det_H (hP : PolyhedronFaces R.T R.vec) (hH : HingeCmp R) (hN : N.ClosedOriented) (hL : ∀ v, N.linkCycleB v = true)
    (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) {u x y : Fin N.V} (h : (x, y) ∈ N.linkArcs u)
    (w : Fin N.V) : 0 ≤ det4 (R.vec u) (R.vec x) (R.vec y) (R.vec w) := by
  rcases (mem_linkArcs_iff hN).1 h with hf | hf | hf
  · exact net_face_support_H hP hH hN hL hpack hf w
  · rw [TFace.det4_cyc]; exact net_face_support_H hP hH hN hL hpack hf w
  · rw [TFace.det4_cyc, TFace.det4_cyc]; exact net_face_support_H hP hH hN hL hpack hf w

/-- A flat edge `u b`: the two faces at it are coplanar. -/
def Flat (R : RivinWitness N) (u b : Fin N.V) : Prop :=
  ∃ c a, (c, b) ∈ N.linkArcs u ∧ (b, a) ∈ N.linkArcs u ∧ det4 (R.vec u) (R.vec c) (R.vec b) (R.vec a) = 0

/-! ## Reduction to a flat edge -/

/-- The exterior cases: a fourth vertex on the line of an edge of the face `(v, a, b)`, beyond `b` or before `a`. -/
theorem exterior_H (hP : PolyhedronFaces R.T R.vec) (hH : HingeCmp R) (hN : N.ClosedOriented) (hL : ∀ v, N.linkCycleB v = true)
    (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) {v a b x : Fin N.V} (hab : (a, b) ∈ N.linkArcs v)
    (hxv : x ≠ v) (hF : CuspFrame (R.vec v) m e₁ e₂) {t : ℝ}
    (hz : chart (R.vec v) e₁ e₂ (R.vec x) =
      chart (R.vec v) e₁ e₂ (R.vec a) + (t : ℂ) * (chart (R.vec v) e₁ e₂ (R.vec b) - chart (R.vec v) e₁ e₂ (R.vec a))) :
    (1 < t → Flat R v b) ∧ (t < 0 → Flat R v a) := by
  obtain ⟨hva, -, hbv⟩ := ne_of_mem_linkArcs hN hab
  obtain ⟨d1, -, d3⟩ := dedges_of_mem_linkArcs hab
  have hpos : ∀ y, y ≠ v → 0 < ht (R.vec v) (R.vec y) := fun y hy => neg_mink_pos R hy
  have sup : ∀ {p q : Fin N.V}, (p, q) ∈ N.linkArcs v → ∀ y, y ≠ v →
      0 ≤ orient (chart (R.vec v) e₁ e₂ (R.vec p)) (chart (R.vec v) e₁ e₂ (R.vec q)) (chart (R.vec v) e₁ e₂ (R.vec y)) := by
    intro p q hpq y hy
    obtain ⟨h1, -, h3⟩ := ne_of_mem_linkArcs hN hpq
    exact (hF.det4_nonneg_iff (hpos p h1.symm) (hpos q h3) (hpos y hy)).1 (arc_det_H hP hH hN hL hpack hpq y)
  have zero : ∀ {p q y : Fin N.V}, p ≠ v → q ≠ v → y ≠ v →
      orient (chart (R.vec v) e₁ e₂ (R.vec p)) (chart (R.vec v) e₁ e₂ (R.vec q)) (chart (R.vec v) e₁ e₂ (R.vec y)) = 0 →
      det4 (R.vec v) (R.vec p) (R.vec q) (R.vec y) = 0 := by
    intro p q y hp hq hy h
    have e := hF.det4_chart (hpos p hp).ne' (hpos q hq).ne' (hpos y hy).ne'
    rw [h, mul_zero] at e
    exact (mul_eq_zero.1 e).resolve_right hF.pos.ne'
  constructor
  · intro ht
    obtain ⟨c, hbc⟩ := exists_linkArcs_of_adjB hN (adjB_of_dedge d3).2
    obtain ⟨-, -, hcv⟩ := ne_of_mem_linkArcs hN hbc
    have s1 := sup hbc x hxv
    have s2 := sup hbc a hva.symm
    have e := orient_affine (chart (R.vec v) e₁ e₂ (R.vec b)) (chart (R.vec v) e₁ e₂ (R.vec c))
      (chart (R.vec v) e₁ e₂ (R.vec a)) (chart (R.vec v) e₁ e₂ (R.vec b)) t
    rw [orient_left, ← hz, mul_zero, add_zero] at e
    rw [e] at s1
    have ho : orient (chart (R.vec v) e₁ e₂ (R.vec b)) (chart (R.vec v) e₁ e₂ (R.vec c))
        (chart (R.vec v) e₁ e₂ (R.vec a)) = 0 := le_antisymm (by nlinarith) s2
    refine ⟨a, c, hab, hbc, ?_⟩
    rw [show det4 (R.vec v) (R.vec a) (R.vec b) (R.vec c) = det4 (R.vec v) (R.vec b) (R.vec c) (R.vec a) by
      simp only [det4_eq]; ring]
    exact zero hbv hcv hva.symm ho
  · intro ht
    obtain ⟨c, hvc⟩ := exists_linkArcs_of_adjB hN (adjB_of_dedge d1).2
    have hca : (c, a) ∈ N.linkArcs v := (arc_rot hN).1 hvc
    obtain ⟨-, -, -⟩ := ne_of_mem_linkArcs hN hca
    have hcv : c ≠ v := (ne_of_mem_linkArcs hN hca).1.symm
    have s1 := sup hca x hxv
    have s2 := sup hca b hbv
    have e := orient_affine (chart (R.vec v) e₁ e₂ (R.vec c)) (chart (R.vec v) e₁ e₂ (R.vec a))
      (chart (R.vec v) e₁ e₂ (R.vec a)) (chart (R.vec v) e₁ e₂ (R.vec b)) t
    rw [orient_mid, ← hz, mul_zero, zero_add] at e
    rw [e] at s1
    have ho : orient (chart (R.vec v) e₁ e₂ (R.vec c)) (chart (R.vec v) e₁ e₂ (R.vec a))
        (chart (R.vec v) e₁ e₂ (R.vec b)) = 0 := le_antisymm (by nlinarith) s2
    exact ⟨c, b, hca, hab, zero hcv hva.symm hbv ho⟩

/-- **Reduction** (spec §2): a fourth vertex in the plane of a net face makes some edge of the face flat. -/
theorem flat_of_zero_H (hP : PolyhedronFaces R.T R.vec) (hH : HingeCmp R) (hN : N.ClosedOriented) (hL : ∀ v, N.linkCycleB v = true)
    (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) {v a b x : Fin N.V} (hab : (a, b) ∈ N.linkArcs v)
    (hxv : x ≠ v) (hxa : x ≠ a) (hxb : x ≠ b) (h0 : det4 (R.vec v) (R.vec a) (R.vec b) (R.vec x) = 0) :
    Flat R v b ∨ Flat R v a ∨ Flat R a b := by
  obtain ⟨hva, hab', hbv⟩ := ne_of_mem_linkArcs hN hab
  obtain ⟨d1, d2, d3⟩ := dedges_of_mem_linkArcs hab
  have u1 := unit_of_pack_H hP hH hN hL hpack d1
  have u2 := unit_of_pack_H hP hH hN hL hpack d2
  have u3 := unit_of_pack_H hP hH hN hL hpack d3
  -- the chart at `v`
  obtain ⟨m, e₁, e₂, hF⟩ := exists_frame_at R (x := v) (v := a) hva.symm
  have hta : ht (R.vec v) (R.vec a) = 1 := ht_vec_one u1
  have htb : ht (R.vec v) (R.vec b) = 1 := ht_vec_one (by rw [mink_comm]; exact u3)
  have htx : 0 < ht (R.vec v) (R.vec x) := neg_mink_pos R hxv
  set z := fun y => chart (R.vec v) e₁ e₂ (R.vec y) with hz_def
  have ho : orient (z a) (z b) (z x) = 0 := by
    have e := hF.det4_chart (a := R.vec a) (b := R.vec b) (c := R.vec x) (by rw [hta]; norm_num)
      (by rw [htb]; norm_num) htx.ne'
    rw [h0, zero_mul, hta, htb, one_mul, one_mul] at e
    exact (mul_eq_zero.1 e.symm).resolve_left htx.ne'
  have dab : ‖z b - z a‖ ^ 2 = 1 := by
    have e := hF.neg_mink_chart (R.null b) (R.null a) (by rw [htb]; norm_num) (by rw [hta]; norm_num)
    rw [htb, hta, one_mul, one_mul, mink_comm] at e
    rw [← e, u2]
  have hne : z a ≠ z b := fun h => by rw [h, sub_self, norm_zero] at dab; norm_num at dab
  obtain ⟨t, hzx⟩ := line_param hne ho
  have ext := exterior_H hP hH hN hL hpack hab hxv hF hzx
  obtain ⟨nxa, nxb⟩ := norm_param hzx
  rw [dab, mul_one] at nxa nxb
  -- the distances from `x` in the chart at `v`
  have dxa : -mink (R.vec x) (R.vec a) = ht (R.vec v) (R.vec x) * t ^ 2 := by
    have e := hF.neg_mink_chart (R.null x) (R.null a) htx.ne' (by rw [hta]; norm_num)
    rw [hta, mul_one] at e; rw [e]; exact congrArg _ nxa
  have dxb : -mink (R.vec x) (R.vec b) = ht (R.vec v) (R.vec x) * (1 - t) ^ 2 := by
    have e := hF.neg_mink_chart (R.null x) (R.null b) htx.ne' (by rw [htb]; norm_num)
    rw [htb, mul_one] at e; rw [e]; exact congrArg _ nxb
  rcases lt_trichotomy t 0 with h | h | h
  · exact Or.inr (Or.inl (ext.2 h))
  · subst h; have := neg_mink_pos R hxa; rw [dxa] at this; simp at this
  rcases lt_trichotomy t 1 with h' | h' | h'
  · -- the interior case: in the chart at `a`, `x` lies before `b` on the line of `b v`
    right; right
    have hbva : (b, v) ∈ N.linkArcs a := (arc_rot hN).1 hab
    obtain ⟨m', f₁, f₂, hG⟩ := exists_frame_at R (x := a) (v := v) hva
    have gb : ht (R.vec a) (R.vec b) = 1 := ht_vec_one u2
    have gv : ht (R.vec a) (R.vec v) = 1 := by simp only [ht]; linarith
    have gx : 0 < ht (R.vec a) (R.vec x) := neg_mink_pos R hxa
    set w := fun y => chart (R.vec a) f₁ f₂ (R.vec y) with hw_def
    have ho' : orient (w b) (w v) (w x) = 0 := by
      have e := hG.det4_chart (a := R.vec b) (b := R.vec v) (c := R.vec x) (by rw [gb]; norm_num)
        (by rw [gv]; norm_num) gx.ne'
      rw [TFace.det4_cyc, h0, zero_mul, gb, gv, one_mul, one_mul] at e
      exact (mul_eq_zero.1 e.symm).resolve_left gx.ne'
    have dbv : ‖w v - w b‖ ^ 2 = 1 := by
      have e := hG.neg_mink_chart (R.null v) (R.null b) (by rw [gv]; norm_num) (by rw [gb]; norm_num)
      rw [gv, gb, one_mul, one_mul] at e
      rw [← e]; linarith [u3, mink_comm (R.vec v) (R.vec b)]
    have hne' : w b ≠ w v := fun h => by rw [h, sub_self, norm_zero] at dbv; norm_num at dbv
    obtain ⟨s, hwx⟩ := line_param hne' ho'
    obtain ⟨nxb', nxv'⟩ := norm_param hwx
    rw [dbv, mul_one] at nxb' nxv'
    have dxv : -mink (R.vec x) (R.vec v) = ht (R.vec a) (R.vec x) * (1 - s) ^ 2 := by
      have e := hG.neg_mink_chart (R.null x) (R.null v) gx.ne' (by rw [gv]; norm_num)
      rw [gv, mul_one] at e; rw [e]; exact congrArg _ nxv'
    have dxb' : -mink (R.vec x) (R.vec b) = ht (R.vec a) (R.vec x) * s ^ 2 := by
      have e := hG.neg_mink_chart (R.null x) (R.null b) gx.ne' (by rw [gb]; norm_num)
      rw [gb, mul_one] at e; rw [e]; exact congrArg _ nxb'
    have hv : ht (R.vec v) (R.vec x) = -mink (R.vec x) (R.vec v) := rfl
    have ha : ht (R.vec a) (R.vec x) = -mink (R.vec x) (R.vec a) := rfl
    set H := ht (R.vec v) (R.vec x)
    -- `H' = H t²`, `H = H' (1 − s)²`, `H (1 − t)² = H' s²`
    have E1 : (t * (1 - s)) ^ 2 = 1 := by
      have : H * ((t * (1 - s)) ^ 2 - 1) = 0 := by rw [ha, dxa] at dxv; rw [← hv] at dxv; linear_combination -dxv
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left htx.ne')
    have E2 : (t * s) ^ 2 = (1 - t) ^ 2 := by
      have : H * ((t * s) ^ 2 - (1 - t) ^ 2) = 0 := by rw [ha, dxa] at dxb'; linear_combination dxb - dxb'
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left htx.ne')
    have hs : s < 0 := by
      by_contra hs; push Not at hs
      have h1 : t * s = 1 - t := by
        have := mul_nonneg h.le hs
        nlinarith
      nlinarith
    exact (exterior_H hP hH hN hL hpack hbva hxa hG hwx).2 hs
  · subst h'; have := neg_mink_pos R hxb; rw [dxb] at this; simp at this
  · exact Or.inl (ext.1 h')

/-! ## Links and primality -/

/-- Positions in the link of `v` from a flat pair of arcs `(c, b), (b, a)`: starting at `a`, the link visits `b` last
and `c` just before (G1 fix 1 uses the injectivity). -/
theorem link_pos (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true) {a b c : Fin N.V}
    (hcb : (c, b) ∈ N.linkArcs v) (hba : (b, a) ∈ N.linkArcs v) :
    (∀ k, (N.linkIter v a k, N.linkIter v a (k + 1)) ∈ N.linkArcs v) ∧
    (∀ i j, i < (N.linkArcs v).length → j < (N.linkArcs v).length → N.linkIter v a i = N.linkIter v a j → i = j) ∧
    N.linkIter v a ((N.linkArcs v).length - 1) = b ∧ N.linkIter v a ((N.linkArcs v).length - 2) = c := by
  obtain ⟨-, hba', -⟩ := ne_of_mem_linkArcs hN hba
  obtain ⟨-, -, d3⟩ := dedges_of_mem_linkArcs hba
  obtain ⟨a', haa'⟩ := exists_linkArcs_of_adjB hN (adjB_of_dedge d3).2
  have hmp := minimalPeriod_linkNext hN hL haa'
  have hper := (linkIter_exact_period hN hL haa').1
  set d := (N.linkArcs v).length
  have harc : ∀ k, (N.linkIter v a k, N.linkIter v a (k + 1)) ∈ N.linkArcs v := by
    have hstart : ∀ k, ∃ y, (N.linkIter v a k, y) ∈ N.linkArcs v := by
      intro k
      induction k with
      | zero => exact ⟨a', haa'⟩
      | succ k ih =>
        obtain ⟨y, hy⟩ := ih
        have e : N.linkIter v a (k + 1) = y := linkNext_eq_of_mem hN hy
        rw [e]
        exact exists_linkArcs_of_adjB hN (adjB_of_dedge (dedges_of_mem_linkArcs hy).2.2).2
    intro k
    obtain ⟨y, hy⟩ := hstart k
    have e : N.linkIter v a (k + 1) = y := linkNext_eq_of_mem hN hy
    rw [e]; exact hy
  have hinj : ∀ i j, i < d → j < d → N.linkIter v a i = N.linkIter v a j → i = j := by
    intro i j hi hj h
    rw [linkIter_eq_iterate, linkIter_eq_iterate] at h
    exact Function.iterate_injOn_Iio_minimalPeriod (by rw [hmp]; exact hi) (by rw [hmp]; exact hj) h
  have hd0 : 0 < d := List.length_pos_of_mem haa'
  have hpred : ∀ y k, (∃ w, (y, w) ∈ N.linkArcs v) → k < d → N.linkNext v y = N.linkIter v a (k + 1) →
      N.linkIter v a k = y := by
    rintro y k ⟨w, hyw⟩ hk h
    obtain ⟨j, hj, hjy⟩ := exists_iterate_eq_of_linkCycleB hN hL haa' hyw
    rw [← linkIter_eq_iterate] at hjy
    have e : N.linkIter v a (j + 1) = N.linkIter v a (k + 1) := by
      show N.linkNext v (N.linkIter v a j) = _
      rw [hjy, h]
    have hjk : j = k := by
      rcases Nat.lt_or_ge (j + 1) d with h1 | h1 <;> rcases Nat.lt_or_ge (k + 1) d with h2 | h2
      · have := hinj _ _ h1 h2 e; omega
      · rw [show k + 1 = d by omega, hper] at e
        have := hinj (j + 1) 0 h1 hd0 e; omega
      · rw [show j + 1 = d by omega, hper] at e
        have := hinj 0 (k + 1) hd0 h2 e; omega
      · omega
    subst hjk; exact hjy
  have hb : N.linkIter v a (d - 1) = b :=
    hpred b (d - 1) ⟨a, hba⟩ (by omega) (by rw [linkNext_eq_of_mem hN hba, Nat.sub_add_cancel hd0, hper])
  have hd2 : 2 ≤ d := by
    by_contra h
    rw [show d - 1 = 0 by omega] at hb
    exact hba' hb.symm
  refine ⟨harc, hinj, hb, ?_⟩
  exact hpred c (d - 2) ⟨b, hcb⟩ (by omega) (by rw [linkNext_eq_of_mem hN hcb, show d - 2 + 1 = d - 1 by omega, hb])

/-- **Primality**: a common neighbour of the two ends of a flat edge is one of the two apexes. -/
theorem common_nbr (hN : N.ClosedOriented) (hPr : N.IsPrime) {v a b c y : Fin N.V} (hcb : (c, b) ∈ N.linkArcs v)
    (hba : (b, a) ∈ N.linkArcs v) (hy1 : (v, y) ∈ N.dedges) (hy2 : (b, y) ∈ N.dedges) : y = a ∨ y = c := by
  obtain ⟨hvb, -, -⟩ := ne_of_mem_linkArcs hN hba
  have hvy := fst_ne_snd_of_mem_dedges hN hy1
  have hby := fst_ne_snd_of_mem_dedges hN hy2
  have h1 : N.adjB v b = true := (adjB_of_dedge (dedges_of_mem_linkArcs hcb).2.2).2
  have h2 : N.adjB b y = true := (adjB_of_dedge hy2).1
  have h3 : N.adjB v y = true := (adjB_of_dedge hy1).1
  -- the faces at the dedges `(b, v)` and `(v, b)`
  have C1 : ∀ g ∈ N.faces, (b, v) ∈ [(g.1, g.2.1), (g.2.1, g.2.2), (g.2.2, g.1)] → y ∈ [g.1, g.2.1, g.2.2] →
      y = c := by
    intro g hg hd hy
    rcases (mem_linkArcs_iff hN).1 hcb with hf | hf | hf <;>
    · have := face_eq_of_dedge hN hg hf hd (by simp)
      subst this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h | h | h <;> first | exact h | exact absurd h hvy.symm | exact absurd h hby.symm
  have C2 : ∀ g ∈ N.faces, (v, b) ∈ [(g.1, g.2.1), (g.2.1, g.2.2), (g.2.2, g.1)] → y ∈ [g.1, g.2.1, g.2.2] →
      y = a := by
    intro g hg hd hy
    rcases (mem_linkArcs_iff hN).1 hba with hf | hf | hf <;>
    · have := face_eq_of_dedge hN hg hf hd (by simp)
      subst this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h | h | h <;> first | exact h | exact absurd h hvy.symm | exact absurd h hby.symm
  unfold Net.IsPrime Net.isPrimeB at hPr
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hPr
  have hF := hPr v b y
  simp [hvb, hby, hvy, h1, h2, h3] at hF
  obtain ⟨f1, f2, f3, hf, ⟨hv, hb⟩, hy⟩ := hF
  rcases hv with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hvb | exact absurd rfl hvy | exact absurd rfl hby
    | (left; refine C2 _ hf ?_ ?_ <;> simp <;> done) | (right; refine C1 _ hf ?_ ?_ <;> simp <;> done)

/-! ## The flat-edge theorem -/

/-- **The two normalized charts of a flat edge** `v b` with apexes `a, c` (spec §3): the chart at `v` with
`z_b = 0, z_a = 1, z_c = −1` and the net in the upper half-plane, the chart at `b` with `z'_v = 0, z'_a = 1,
z'_c = −1` and the net in the lower half-plane, and the cross formula between them. -/
theorem two_charts {v a b c : Fin N.V}
    (hvb : -mink (R.vec v) (R.vec b) = 1) (hva : -mink (R.vec v) (R.vec a) = 1) (hvc : -mink (R.vec v) (R.vec c) = 1)
    (hba : -mink (R.vec b) (R.vec a) = 1) (hbc : -mink (R.vec b) (R.vec c) = 1) (hca : c ≠ a)
    (h0 : det4 (R.vec v) (R.vec c) (R.vec b) (R.vec a) = 0)
    (hs1 : ∀ y, 0 ≤ det4 (R.vec v) (R.vec c) (R.vec b) (R.vec y))
    (hs2 : ∀ y, 0 ≤ det4 (R.vec b) (R.vec a) (R.vec v) (R.vec y)) :
    ∃ Z Z' : Fin N.V → ℂ, Z b = 0 ∧ Z a = 1 ∧ Z c = -1 ∧ Z' v = 0 ∧ Z' a = 1 ∧ Z' c = -1 ∧
      (∀ y, y ≠ v → 0 ≤ (Z y).im) ∧ (∀ y, y ≠ b → (Z' y).im ≤ 0) ∧
      (∀ y y', -mink (R.vec v) (R.vec y) = 1 → -mink (R.vec v) (R.vec y') = 1 →
        -mink (R.vec y) (R.vec y') = ‖Z y - Z y'‖ ^ 2) ∧
      (∀ y y', -mink (R.vec b) (R.vec y) = 1 → -mink (R.vec b) (R.vec y') = 1 →
        -mink (R.vec y) (R.vec y') = ‖Z' y - Z' y'‖ ^ 2) ∧
      (∀ y y', -mink (R.vec v) (R.vec y) = 1 → -mink (R.vec b) (R.vec y') = 1 →
        -mink (R.vec y) (R.vec y') = ‖Z y * Z' y' - 1‖ ^ 2) := by
  have ne : ∀ {p q : Fin N.V}, -mink (R.vec p) (R.vec q) = 1 → q ≠ p := by
    rintro p q h rfl; rw [R.null] at h; norm_num at h
  have hbv := ne hvb
  have hav := ne hva
  have hcv := ne hvc
  have hab := ne hba
  obtain ⟨e₁, e₂, hF⟩ := exists_frame (R.null v) (R.null b) (by linarith)
  have hG := hF.swap1
  have hpos : ∀ y, y ≠ v → 0 < ht (R.vec v) (R.vec y) := fun y hy => neg_mink_pos R hy
  have hpos' : ∀ y, y ≠ b → 0 < ht (R.vec b) (R.vec y) := fun y hy => neg_mink_pos R hy
  have hbv' : -mink (R.vec b) (R.vec v) = 1 := by rw [mink_comm]; exact hvb
  have hω : ‖chart (R.vec v) e₁ e₂ (R.vec a)‖ = 1 := by
    have e := hF.neg_mink_chart (R.null a) (R.null b) (by rw [ht_vec_one hva]; norm_num)
      (by rw [ht_vec_one hvb]; norm_num)
    rw [ht_vec_one hva, ht_vec_one hvb, one_mul, one_mul, hF.chart_m, sub_zero, mink_comm, hba] at e
    exact norm_eq_one_of_sq e.symm
  set ω := chart (R.vec v) e₁ e₂ (R.vec a) with hωdef
  have hω2 : starRingEnd ℂ ω * ω = 1 := by rw [Complex.conj_mul', hω]; simp
  set Z : Fin N.V → ℂ := fun y => starRingEnd ℂ ω * chart (R.vec v) e₁ e₂ (R.vec y) with hZ
  set Z' : Fin N.V → ℂ := fun y => ω * chart (R.vec b) e₁ (-e₂) (R.vec y) with hZ'
  have dZ : ∀ y y', -mink (R.vec v) (R.vec y) = 1 → -mink (R.vec v) (R.vec y') = 1 →
      -mink (R.vec y) (R.vec y') = ‖Z y - Z y'‖ ^ 2 := fun y y' h h' => by
    have e := hF.neg_mink_chart (R.null y) (R.null y') (by rw [ht_vec_one h]; norm_num)
      (by rw [ht_vec_one h']; norm_num)
    rw [ht_vec_one h, ht_vec_one h', one_mul, one_mul] at e
    rw [e, hZ]; simp only; rw [← mul_sub, norm_conj_mul ω _ hω]
  have dZ' : ∀ y y', -mink (R.vec b) (R.vec y) = 1 → -mink (R.vec b) (R.vec y') = 1 →
      -mink (R.vec y) (R.vec y') = ‖Z' y - Z' y'‖ ^ 2 := fun y y' h h' => by
    have e := hG.neg_mink_chart (R.null y) (R.null y') (by rw [ht_vec_one h]; norm_num)
      (by rw [ht_vec_one h']; norm_num)
    rw [ht_vec_one h, ht_vec_one h', one_mul, one_mul] at e
    rw [e, hZ']; simp only; rw [← mul_sub, norm_mul, hω, one_mul]
  have xZ : ∀ y y', -mink (R.vec v) (R.vec y) = 1 → -mink (R.vec b) (R.vec y') = 1 →
      -mink (R.vec y) (R.vec y') = ‖Z y * Z' y' - 1‖ ^ 2 := fun y y' h h' => by
    have e := hF.cross (R.null y) (R.null y') (ht_vec_one h) (ht_vec_one h')
    have hm : Z y * Z' y' = chart (R.vec v) e₁ e₂ (R.vec y) * chart (R.vec b) e₁ (-e₂) (R.vec y') := by
      rw [hZ, hZ']; simp only
      linear_combination (chart (R.vec v) e₁ e₂ (R.vec y) * chart (R.vec b) e₁ (-e₂) (R.vec y')) * hω2
    rw [hm]; exact e
  have Zb : Z b = 0 := by rw [hZ]; simp only; rw [hF.chart_m, mul_zero]
  have Za : Z a = 1 := hω2
  have Zv' : Z' v = 0 := by rw [hZ']; simp only; rw [hG.chart_m, mul_zero]
  have self : ∀ y, -mink (R.vec v) (R.vec y) = 1 → -mink (R.vec b) (R.vec y) = 1 → Z y * Z' y = 1 := by
    intro y h h'
    have e := xZ y y h h'
    rw [R.null, neg_zero] at e
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e.symm))
  have Za' : Z' a = 1 := by have := self a hva hba; rwa [Za, one_mul] at this
  have rot : ∀ p q r : Fin N.V, orient (Z p) (Z q) (Z r) =
      orient (chart (R.vec v) e₁ e₂ (R.vec p)) (chart (R.vec v) e₁ e₂ (R.vec q)) (chart (R.vec v) e₁ e₂ (R.vec r)) := by
    intro p q r; rw [hZ]; simp only; rw [orient_mul, Complex.norm_conj, hω, one_pow, one_mul]
  have rot' : ∀ p q r : Fin N.V, orient (Z' p) (Z' q) (Z' r) =
      orient (chart (R.vec b) e₁ (-e₂) (R.vec p)) (chart (R.vec b) e₁ (-e₂) (R.vec q))
        (chart (R.vec b) e₁ (-e₂) (R.vec r)) := by
    intro p q r; rw [hZ']; simp only; rw [orient_mul, hω, one_pow, one_mul]
  have Zc : Z c = -1 := by
    have ho : orient (Z c) (Z b) (Z a) = 0 := by
      rw [rot]
      have e := hF.det4_chart (a := R.vec c) (b := R.vec b) (c := R.vec a) (hpos c hcv).ne' (hpos b hbv).ne'
        (hpos a hav).ne'
      rw [h0, zero_mul] at e
      have hh : ht (R.vec v) (R.vec c) * ht (R.vec v) (R.vec b) * ht (R.vec v) (R.vec a) ≠ 0 := by
        have := hpos c hcv; have := hpos b hbv; have := hpos a hav; positivity
      exact (mul_eq_zero.1 e.symm).resolve_left hh
    rw [Zb, Za, orient_zero_one] at ho
    have hn : ‖Z c‖ ^ 2 = 1 := by
      have e := dZ c b hvc hvb
      rw [Zb, sub_zero, mink_comm, hbc] at e; exact e.symm
    have hu := unit_re_im (norm_eq_one_of_sq hn)
    rw [ho] at hu
    have : ((Z c).re - 1) * ((Z c).re + 1) = 0 := by linear_combination hu
    rcases mul_eq_zero.1 this with h | h
    · exfalso
      have hca' : Z c = Z a := by rw [Za]; exact Complex.ext (by simp; linarith) (by simpa using ho)
      have e := dZ c a hvc hva
      rw [hca', sub_self, norm_zero] at e
      exact R.distinct c a hca (by linarith)
    · exact Complex.ext (by simp; linarith) (by simpa using ho)
  have Zc' : Z' c = -1 := by
    have := self c hvc hbc
    rw [Zc] at this; linear_combination -this
  refine ⟨Z, Z', Zb, Za, Zc, Zv', Za', Zc', ?_, ?_, dZ, dZ', xZ⟩
  · intro y hy
    have s := (hF.det4_nonneg_iff (hpos c hcv) (hpos b hbv) (hpos y hy)).1 (hs1 y)
    rw [← rot, Zc, Zb, orient_neg_one] at s; exact s
  · intro y hy
    have s := (hG.det4_nonneg_iff (hpos' a hab) (hpos' v hbv.symm) (hpos' y hy)).1 (hs2 y)
    rw [← rot', Za', Zv', orient_one] at s; linarith

theorem chain_le (p : ℕ → ℂ) (hp : ∀ k, ‖p (k + 1) - p k‖ = 1) (i j : ℕ) : ‖p (i + j) - p i‖ ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc ‖p (i + (j + 1)) - p i‖ = ‖(p (i + j + 1) - p (i + j)) + (p (i + j) - p i)‖ := by
          rw [← add_assoc]; congr 1; ring
      _ ≤ ‖p (i + j + 1) - p (i + j)‖ + ‖p (i + j) - p i‖ := norm_add_le _ _
      _ ≤ 1 + j := by rw [hp]; linarith
      _ = ((j + 1 : ℕ) : ℝ) := by push_cast; ring

end IdealPrime
