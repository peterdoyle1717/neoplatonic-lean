import IdealPrime.Doubled

/-!
# Packing gives the net's faces as supporting planes (IdealPrime, the support step)

G1 spec `notes/g1-specs/2026-11-05-idealprime-support.md` with its verdict (APPROVE WITH FIXES). Under packing
(`1 ≤ -⟨u, v⟩` for all `u ≠ v`) the arm bound makes every net edge unit (`unit_of_pack`). A spoke of length `≥ 1`
inside the sector of a placed face develops onto its vertex (`spoke_straight`). For a net face `(x, w, w')`, the
boundary of the cusp polygon at `x` from `z_w` to `z_{w'}` has length `1`, the chord `z_w z_{w'}` has length `1`, so the
path is straight (`orient_chain`) and the support of each `T`-face side at `x` passes to the chord
(`net_face_support`). Nonflatness of a net face follows from that of `T` (`net_face_pos`); `convex_of_pack` assembles
`ConvexRealization`. Strictness is the flat-edge theorem, a later step.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset

variable {N : Net} {R : RivinWitness N}

theorem norm_sq_eq_re_im (a : ℂ) : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- A polyline as long as its chord is straight: each piece's half-plane is the chord's. -/
theorem orient_chain (p : ℕ → ℂ) (n : ℕ) (he : p n ≠ p 0)
    (hsum : ∑ i ∈ range n, ‖p (i + 1) - p i‖ = ‖p n - p 0‖) (z : ℂ)
    (hz : ∀ i < n, 0 ≤ orient (p i) (p (i + 1)) z) : 0 ≤ orient (p 0) (p n) z := by
  set e := p n - p 0 with he_def
  set E := ‖e‖ with hE
  have hE0 : 0 < E := norm_pos_iff.2 (sub_ne_zero.2 he)
  set a : ℕ → ℂ := fun i => p (i + 1) - p i with ha
  set dot : ℕ → ℝ := fun i => (a i).re * e.re + (a i).im * e.im with hdot
  set crs : ℕ → ℝ := fun i => (a i).re * e.im - (a i).im * e.re with hcrs
  have hlag : ∀ i, dot i ^ 2 + crs i ^ 2 = ‖a i‖ ^ 2 * E ^ 2 := fun i => by
    rw [hE, norm_sq_eq_re_im, norm_sq_eq_re_im]; simp only [hdot, hcrs]; ring
  have hcs : ∀ i, dot i ≤ ‖a i‖ * E := fun i => by
    have h1 := hlag i
    have h2 : 0 ≤ ‖a i‖ * E := by positivity
    nlinarith [sq_nonneg (crs i), sq_nonneg (dot i - ‖a i‖ * E)]
  have htel : ∀ m, ∑ i ∈ range m, a i = p m - p 0 := fun m => sum_range_sub (fun i => p i) m
  have hdsum : ∑ i ∈ range n, dot i = E ^ 2 := by
    have hre := congrArg Complex.re (htel n)
    have him := congrArg Complex.im (htel n)
    rw [Complex.re_sum] at hre; rw [Complex.im_sum] at him
    simp only [hdot, sum_add_distrib, ← sum_mul, hre, him, hE, norm_sq_eq_re_im, he_def]; ring
  have hzero : ∀ i ∈ range n, ‖a i‖ * E - dot i = 0 := by
    apply (sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (hcs i)).1
    rw [sum_sub_distrib, ← sum_mul, hsum, hdsum]; ring
  have hcrs0 : ∀ i ∈ range n, crs i = 0 := fun i hi => by
    have h1 := hlag i
    have h2 : dot i = ‖a i‖ * E := by linarith [hzero i hi]
    rw [h2] at h1
    nlinarith [sq_nonneg (crs i)]
  -- the offsets are parallel to `e`
  have hoff : ∀ m ≤ n, e.re * (p m - p 0).im - e.im * (p m - p 0).re = 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hcrs0 m (mem_range.2 (by omega))
      have e1 : p (m + 1) - p 0 = (p m - p 0) + a m := by simp only [ha]; ring
      rw [e1, Complex.add_re, Complex.add_im]
      simp only [hcrs] at h2
      linear_combination h1 - h2
  -- some piece has positive length
  obtain ⟨i, hi, hpos⟩ : ∃ i ∈ range n, 0 < ‖a i‖ := by
    by_contra h
    push Not at h
    have : ∑ i ∈ range n, ‖a i‖ ≤ 0 := sum_nonpos h
    simp only [ha] at this
    linarith
  have hin := hz i (mem_range.1 hi)
  have hd : dot i = ‖a i‖ * E := by linarith [hzero i hi]
  have hc := hcrs0 i hi
  have hoi := hoff i (mem_range.1 hi).le
  -- `E² · orient_i = dot_i · orient_chord`
  have key : E ^ 2 * orient (p i) (p (i + 1)) z = dot i * orient (p 0) (p n) z := by
    rw [hE, norm_sq_eq_re_im]
    simp only [orient, hdot, hcrs, ha, he_def] at hc hoi ⊢
    simp only [Complex.sub_re, Complex.sub_im] at hc hoi ⊢
    linear_combination (((p n).re - (p 0).re) * (z.re - (p i).re) + ((p n).im - (p 0).im) * (z.im - (p i).im)) * hc
      - (((p (i + 1)).re - (p i).re) * ((p n).re - (p 0).re) + ((p (i + 1)).im - (p i).im) * ((p n).im - (p 0).im)) * hoi
  rw [hd] at key
  have hpE : 0 < ‖a i‖ * E := mul_pos hpos hE0
  by_contra hneg
  push Not at hneg
  have : ‖a i‖ * E * orient (p 0) (p n) z < 0 := mul_neg_of_pos_of_neg hpE hneg
  nlinarith [mul_nonneg (sq_nonneg E) hin]

/-- A point within `t L` of `p` and `(1 - t) L` of `q`, `L = ‖q - p‖`, is the point at parameter `t`. -/
theorem eq_of_seg {z p q : ℂ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h1 : ‖z - p‖ ^ 2 ≤ t ^ 2 * ‖q - p‖ ^ 2)
    (h2 : ‖z - q‖ ^ 2 ≤ (1 - t) ^ 2 * ‖q - p‖ ^ 2) : z = p + (t : ℂ) * (q - p) := by
  rw [norm_sq_eq_re_im, norm_sq_eq_re_im] at h1 h2
  simp only [Complex.sub_re, Complex.sub_im] at h1 h2
  set u1 := z.re - (p.re + t * (q.re - p.re))
  set u2 := z.im - (p.im + t * (q.im - p.im))
  have hu : u1 ^ 2 + u2 ^ 2 ≤ 0 := by
    have e1 : (z.re - p.re) ^ 2 + (z.im - p.im) ^ 2 - t ^ 2 * ((q.re - p.re) ^ 2 + (q.im - p.im) ^ 2) =
        u1 ^ 2 + u2 ^ 2 + 2 * t * (u1 * (q.re - p.re) + u2 * (q.im - p.im)) := by simp only [u1, u2]; ring
    have e2 : (z.re - q.re) ^ 2 + (z.im - q.im) ^ 2 - (1 - t) ^ 2 * ((q.re - p.re) ^ 2 + (q.im - p.im) ^ 2) =
        u1 ^ 2 + u2 ^ 2 - 2 * (1 - t) * (u1 * (q.re - p.re) + u2 * (q.im - p.im)) := by simp only [u1, u2]; ring
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h1), mul_nonneg ht0 (sub_nonneg.2 h2)]
  have hu1 : u1 = 0 := by nlinarith [sq_nonneg u1, sq_nonneg u2]
  have hu2 : u2 = 0 := by nlinarith [sq_nonneg u1, sq_nonneg u2]
  apply Complex.ext <;> simp <;> linarith

/-- A cusp frame at a vertex `x`, from any other vertex. -/
theorem exists_frame_at (R : RivinWitness N) {x v : Fin N.V} (hv : v ≠ x) :
    ∃ m e₁ e₂, CuspFrame (R.vec x) m e₁ e₂ := by
  have hqpos : 0 < -mink (R.vec x) (R.vec v) := neg_mink_pos R hv.symm
  set q := -mink (R.vec x) (R.vec v)
  have hmm : mink (q⁻¹ • R.vec v) (q⁻¹ • R.vec v) = 0 := by
    simp only [mink, Pi.smul_apply, smul_eq_mul] at ⊢
    have := R.null v; simp only [mink] at this; linear_combination q⁻¹ ^ 2 * this
  have hlm : mink (R.vec x) (q⁻¹ • R.vec v) = -1 := by
    have e : mink (R.vec x) (q⁻¹ • R.vec v) = q⁻¹ * mink (R.vec x) (R.vec v) := by
      simp only [mink, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    have : mink (R.vec x) (R.vec v) = -q := by simp [q]
    rw [this]; field_simp
  obtain ⟨e₁, e₂, hF⟩ := exists_frame (R.null x) hmm hlm
  exact ⟨_, e₁, e₂, hF⟩

/-- **Spoke straightness.** A net spoke `x W` of ambient length `≥ 1`, in the sector of the placed face `F` at `X`,
develops onto its vertex: the arm comparison against the far vertices of `F` and the triangle inequality. -/
theorem spoke_straight (hH : HingeCmp R) (F : TFace R) {X Y₀ W : Z2} (hFX : PEq F.pts.1 X) (hXY : det2 X Y₀ = 1)
    (hW1 : det2 X W = 1) (hC : fanCoord X Y₀ F.pts.2.2 ≤ fanCoord X Y₀ W)
    (hB : fanCoord X Y₀ W ≤ fanCoord X Y₀ F.pts.2.1)
    (h1 : 1 ≤ -mink (R.vec F.labs.1) (R.vec (R.lab W))) : R.vec (R.lab W) = F.dev W := by
  set x := F.labs.1 with hx
  set w := R.lab W
  set D := F.dev W with hD
  have hwx : w ≠ x := by
    intro h; rw [h, R.null, neg_zero] at h1; norm_num at h1
  obtain ⟨m, e₁, e₂, hF⟩ := exists_frame_at R hwx
  have hF' := F.frame rfl hF
  obtain ⟨hBn, hCn, hlt⟩ := fan_face hXY F hFX
  have hW0 : det2 X W ≠ 0 := by rw [hW1]; norm_num
  have hside : side F.pts.2.1 F.pts.2.2 W ≤ 0 := by
    have hs := side_fan hXY hBn hCn hW0
    have : (side F.pts.2.1 F.pts.2.2 W : ℝ) ≤ 0 := by
      rw [hs]
      apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      have h3 : fanCoord X Y₀ F.pts.2.2 - fanCoord X Y₀ F.pts.2.1 < 0 := by linarith
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : fanCoord X Y₀ W - fanCoord X Y₀ F.pts.2.1 ≤ 0)
        (by linarith : fanCoord X Y₀ F.pts.2.2 - fanCoord X Y₀ W ≤ 0)]
    exact_mod_cast this
  have harm := arm_at hH F (primitive_of_det2 hW1) hside
  obtain ⟨hDh, hDc⟩ := chart_dev F hF' hXY hFX hW0
  rw [hW1] at hDh
  push_cast at hDh
  rw [one_pow] at hDh
  -- heights
  have hwh : ht (R.vec x) (R.vec w) = 1 := by
    have := harm x
    simp only [ht] at hDh ⊢
    change -mink (R.vec w) (R.vec x) ≤ -mink D (R.vec x) at this
    change -mink D (R.vec x) = 1 at hDh
    rw [mink_comm] at h1
    linarith
  change ht (R.vec x) D = 1 at hDh
  set sB := fanCoord X Y₀ F.pts.2.1
  set sC := fanCoord X Y₀ F.pts.2.2
  set sW := fanCoord X Y₀ W
  set t := (sW - sB) / (sC - sB) with ht_def
  have hden : sC - sB < 0 := by linarith
  have ht0 : 0 ≤ t := div_nonneg_of_nonpos (by linarith) hden.le
  have ht1 : t ≤ 1 := by rw [div_le_one_of_neg hden]; linarith
  set zb := chart (R.vec x) e₁ e₂ (R.vec F.labs.2.1)
  set zc := chart (R.vec x) e₁ e₂ (R.vec F.labs.2.2)
  have hzD : chart (R.vec x) e₁ e₂ D = zb + (t : ℂ) * (zc - zb) := hDc
  obtain ⟨n1, -, n3⟩ := F.labs_ne
  have hbx : F.labs.2.1 ≠ x := n1.symm
  have hcx : F.labs.2.2 ≠ x := n3
  have hD0 : mink D D = 0 := F.dev_null W
  have cmp : ∀ v, v ≠ x → ‖chart (R.vec x) e₁ e₂ (R.vec w) - chart (R.vec x) e₁ e₂ (R.vec v)‖ ^ 2 ≤
      ‖chart (R.vec x) e₁ e₂ D - chart (R.vec x) e₁ e₂ (R.vec v)‖ ^ 2 := by
    intro v hv
    have hvh := ht_pos (x := x) R hv
    have e1 := hF.neg_mink_chart (R.null w) (R.null v) (by rw [hwh]; norm_num) hvh.ne'
    have e2 := hF.neg_mink_chart hD0 (R.null v) (by rw [hDh]; norm_num) hvh.ne'
    have h := harm v
    rw [e1, e2, hwh, hDh] at h
    simp only [one_mul] at h
    exact le_of_mul_le_mul_left h hvh
  have cb := cmp _ hbx
  have cc := cmp _ hcx
  rw [hzD] at cb cc
  have eb : zb + (t : ℂ) * (zc - zb) - zb = (t : ℂ) * (zc - zb) := by ring
  have ec : zb + (t : ℂ) * (zc - zb) - zc = ((t - 1 : ℝ) : ℂ) * (zc - zb) := by push_cast; ring
  rw [eb, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at cb
  rw [ec, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    show (t - 1) ^ 2 = (1 - t) ^ 2 by ring] at cc
  have hz := eq_of_seg ht0 ht1 cb cc
  rw [← hzD] at hz
  -- equal charts and heights
  have e3 := hF.neg_mink_chart (R.null w) hD0 (by rw [hwh]; norm_num) (by rw [hDh]; norm_num)
  rw [hz, sub_self, norm_zero] at e3
  have hwD : mink (R.vec w) D = 0 := by simp at e3; linarith
  have hD3 : D 3 ≠ 0 := time_ne_zero hD0 (show mink D (R.vec x) ≠ 0 by
    intro h0; simp only [ht] at hDh; rw [h0] at hDh; norm_num at hDh)
  have hs := null_perp hD0 hD3 (R.null w) hwD
  set s := R.vec w 3 / D 3
  have hs1 : s = 1 := by
    have : ht (R.vec x) (R.vec w) = s * ht (R.vec x) D := by
      rw [hs]; simp only [ht, mink_smul_l]; ring
    rw [hwh, hDh] at this; linarith
  rw [hs, hs1, one_smul]


/-- The arm upper bound on a net edge. -/
theorem edge_upper (hH : HingeCmp R) (hN : N.ClosedOriented) {x w : Fin N.V}
    (hL : N.linkCycleB x = true) (hxw : (x, w) ∈ N.dedges) (hx : N.deg x ≠ 0) :
    -mink (R.vec x) (R.vec w) ≤ 1 := by
  obtain ⟨G, hG⟩ := exists_face_at (R := R) x hx
  have hlX : R.lab G.pts.1 = x := G.lab_pts.1.trans hG
  obtain ⟨W, hW1, hlW⟩ := exists_Y0_lab hN G.primitive.1 (by rw [hlX]; exact hL) (by rw [hlX]; exact hxw)
  obtain ⟨F, hFX, -, hle⟩ := arm hH G (primitive_of_det2 hW1) (by rw [hW1]; norm_num)
  have h := hle x
  rw [hlW] at h
  have hFx : F.labs.1 = x := by rw [← F.lab_pts.1, hFX.lab R.farey.neg, hlX]
  have e : -mink (F.dev W) (R.vec x) = (det2 F.pts.1 W : ℝ) ^ 2 := by
    rw [← hFx]; exact F.faceData.mink_dev_a W
  have e1 : (det2 F.pts.1 W : ℝ) ^ 2 = 1 := by
    rcases hFX with h' | h'
    · rw [h', hW1]; norm_num
    · rw [h', det2_neg_left, hW1]; norm_num
  rw [mink_comm]; linarith

theorem unit_of_pack_H (hP : PolyhedronFaces R.T R.vec) (hH : HingeCmp R) (hN : N.ClosedOriented) (hL : ∀ v, N.linkCycleB v = true)
    (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) {a b : Fin N.V} (hab : (a, b) ∈ N.dedges) :
    -mink (R.vec a) (R.vec b) = 1 :=
  le_antisymm (edge_upper hH hN (hL a) hab (deg_ne_zero_of_dedge hN hab))
    (hpack _ _ (fst_ne_snd_of_mem_dedges hN hab))

theorem unit_of_pack (hP : PolyhedronFaces R.T R.vec) (hN : N.ClosedOriented) (hL : ∀ v, N.linkCycleB v = true)
    (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) {a b : Fin N.V} (hab : (a, b) ∈ N.dedges) :
    -mink (R.vec a) (R.vec b) = 1 :=
  unit_of_pack_H hP (hingeCmp_of_poly hP) hN hL hpack hab

theorem orient_sub (a e z : ℂ) (τ τ' : ℝ) :
    orient (a + (τ : ℂ) * e) (a + (τ' : ℂ) * e) z = (τ' - τ) * orient a (a + e) z := by
  simp only [orient, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
  ring


/-- The point at fan coordinate `σ` on the side of `Q_x` across `fseq F₀ i`, in a chart at `x`. -/
noncomputable def sidePt (F₀ : TFace R) (Y₀ : Z2) (e₁ e₂ : Fin 4 → ℝ) (i : ℕ) (σ : ℝ) : ℂ :=
  chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ i)) +
    (((σ - fanB F₀ Y₀ i) / (fanB F₀ Y₀ (i + 1) - fanB F₀ Y₀ i) : ℝ) : ℂ) *
      (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ (i + 1))) - chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ i)))

section Side

variable (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) {m e₁ e₂ : Fin 4 → ℝ}
include hXY

theorem sidePt_right (i : ℕ) :
    sidePt F₀ Y₀ e₁ e₂ i (fanB F₀ Y₀ (i + 1)) = chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ (i + 1))) := by
  have h := sub_ne_zero.2 (fanB_lt F₀ hXY i).ne
  rw [sidePt, div_self h]; push_cast; ring

theorem sidePt_len (hF : CuspFrame (R.vec F₀.labs.1) m e₁ e₂) (i : ℕ) {σ σ' : ℝ} (h : σ' ≤ σ) :
    ‖sidePt F₀ Y₀ e₁ e₂ i σ' - sidePt F₀ Y₀ e₁ e₂ i σ‖ = σ - σ' := by
  have hL := side_len (fseq F₀ i) ((fseq F₀ i).frame (fseq_x F₀ i) hF) hXY (fseq_X F₀ i)
  simp only [TFace.vecs, fseq_x, fseq_far] at hL
  rw [← fanB_succ] at hL
  change ‖chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ (i + 1))) - chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ i))‖ =
    fanB F₀ Y₀ i - fanB F₀ Y₀ (i + 1) at hL
  have hd := fanB_lt F₀ hXY i
  have e : sidePt F₀ Y₀ e₁ e₂ i σ' - sidePt F₀ Y₀ e₁ e₂ i σ =
      (((σ' - σ) / (fanB F₀ Y₀ (i + 1) - fanB F₀ Y₀ i) : ℝ) : ℂ) *
        (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ (i + 1))) - chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ i))) := by
    simp only [sidePt]; push_cast; ring
  have hr : 0 ≤ (σ' - σ) / (fanB F₀ Y₀ (i + 1) - fanB F₀ Y₀ i) :=
    div_nonneg_of_nonpos (by linarith) (by linarith)
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, hL]
  have hne : fanB F₀ Y₀ (i + 1) - fanB F₀ Y₀ i ≠ 0 := (sub_neg.2 hd).ne
  field_simp
  ring

theorem sidePt_orient (hF : CuspFrame (R.vec F₀.labs.1) m e₁ e₂) (hP : PolyhedronFaces R.T R.vec) (i : ℕ)
    {σ σ' : ℝ} (h : σ' ≤ σ) {v : Fin N.V} (hv : v ≠ F₀.labs.1) :
    0 ≤ orient (sidePt F₀ Y₀ e₁ e₂ i σ) (sidePt F₀ Y₀ e₁ e₂ i σ') (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec v)) := by
  have ho := face_orient hF hP (fseq F₀ i) (fseq_x F₀ i) hv
  rw [fseq_far] at ho
  change 0 ≤ orient (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ i))) _ _ at ho
  have hd := fanB_lt F₀ hXY i
  simp only [sidePt]
  rw [orient_sub, add_sub_cancel]
  apply mul_nonneg _ ho
  rw [← sub_div]
  exact div_nonneg_of_nonpos (by linarith) (by linarith)

theorem sidePt_dev (hH : HingeCmp R) (hF : CuspFrame (R.vec F₀.labs.1) m e₁ e₂) (i : ℕ) {W : Z2}
    (hW1 : det2 F₀.pts.1 W = 1) (hC : fanB F₀ Y₀ (i + 1) ≤ fanCoord F₀.pts.1 Y₀ W)
    (hB : fanCoord F₀.pts.1 Y₀ W ≤ fanB F₀ Y₀ i) (h1 : 1 ≤ -mink (R.vec F₀.labs.1) (R.vec (R.lab W))) :
    chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (R.lab W)) = sidePt F₀ Y₀ e₁ e₂ i (fanCoord F₀.pts.1 Y₀ W) := by
  have hs := spoke_straight hH (fseq F₀ i) (fseq_X F₀ i) hXY hW1 (by rw [← fanB_succ]; exact hC) hB
    (by rw [fseq_x]; exact h1)
  have hc := (chart_dev (fseq F₀ i) ((fseq F₀ i).frame (fseq_x F₀ i) hF) hXY (fseq_X F₀ i)
    (W := W) (by rw [hW1]; norm_num)).2
  simp only [TFace.vecs, fseq_x, fseq_far] at hc
  rw [← fanB_succ] at hc
  rw [hs, hc]
  rfl

end Side

theorem net_face_support_H (hP : PolyhedronFaces R.T R.vec) (hH : HingeCmp R) (hN : N.ClosedOriented)
    (hL : ∀ v, N.linkCycleB v = true) (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v))
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (v : Fin N.V) :
    0 ≤ det4 (R.vec f.1) (R.vec f.2.1) (R.vec f.2.2) (R.vec v) := by
  obtain ⟨x, w, w'⟩ := f
  have harc : (w, w') ∈ N.linkArcs x := (mem_linkArcs_iff hN).2 (Or.inl hf)
  obtain ⟨hxw, -, hw'x⟩ := ne_of_mem_linkArcs hN harc
  obtain ⟨dxw, dww', -⟩ := dedges_of_mem_linkArcs harc
  have hdeg : N.deg x ≠ 0 := deg_ne_zero_of_dedge hN dxw
  obtain ⟨F₀, Y₀, hx0, hXY, hlY, hb1, hb0⟩ := exists_start (R := R) hN (hL x) dxw hdeg
  subst hx0
  set x := F₀.labs.1 with hx
  set X := F₀.pts.1 with hX
  have hlX : R.lab X = x := F₀.lab_pts.1
  -- the next spoke
  set W₁ := Y₀ + X with hW₁
  have hW1 : det2 X W₁ = 1 := by
    simp only [hW₁, det2, Pi.add_apply] at hXY ⊢; linarith
  have hYW : det2 Y₀ W₁ = -1 := by
    simp only [hW₁, det2, Pi.add_apply] at hXY ⊢; linarith
  have hlW : R.lab W₁ = w' := by
    have h0 := arc_line (R := R) hN hXY 0
    simp only [Nat.cast_zero, zero_smul, add_zero, zero_add, Nat.cast_one, one_smul] at h0
    rw [hlX, hlY] at h0
    exact (linkNext_eq_of_mem hN h0).symm.trans (linkNext_eq_of_mem hN harc)
  have s0 : fanCoord X Y₀ Y₀ = 0 := by
    simp only [fanCoord, show det2 Y₀ Y₀ = 0 by simp [det2]; ring, Int.cast_zero, zero_div]
  have s1 : fanCoord X Y₀ W₁ = -1 := by
    rw [fanCoord, hYW, hW1]; norm_num
  -- the last face of the polyline
  have hex : ∃ j, fanB F₀ Y₀ (j + 1) ≤ -1 := by
    refine ⟨nper R x, ?_⟩
    have h := fanB_period_mul F₀ hXY 1 1
    rw [show 1 + nper R F₀.labs.1 * 1 = nper R x + 1 by ring] at h
    rw [h]
    have : (1 : ℝ) ≤ N.deg x := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hdeg
    push_cast; linarith
  set k := Nat.find hex with hk
  have hk1 : fanB F₀ Y₀ (k + 1) ≤ -1 := Nat.find_spec hex
  have hk0 : -1 < fanB F₀ Y₀ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h]; linarith
    · have := Nat.find_min hex (show k - 1 < k by omega)
      rw [Nat.sub_add_cancel h] at this; linarith
  -- the chart at x
  obtain ⟨m, e₁, e₂, hF⟩ := exists_frame_at R hxw.symm
  set σ : ℕ → ℝ := fun i => if i = 0 then 0 else if i ≤ k then fanB F₀ Y₀ i else -1 with hσ
  set p : ℕ → ℂ := fun i => sidePt F₀ Y₀ e₁ e₂ (min i k) (σ i) with hp
  have hpi : ∀ i ≤ k, p i = sidePt F₀ Y₀ e₁ e₂ i (σ i) := fun i hi => by
    simp only [hp, min_eq_left hi]
  have hpi1 : ∀ i ≤ k, p (i + 1) = sidePt F₀ Y₀ e₁ e₂ i (σ (i + 1)) := fun i hi => by
    rcases hi.lt_or_eq with hlt | heq
    · have h1 : i + 1 ≤ k := hlt
      have : σ (i + 1) = fanB F₀ Y₀ (i + 1) := by simp only [hσ]; rw [if_neg (by omega), if_pos h1]
      simp only [hp, min_eq_left h1]
      rw [this, sidePt_right F₀ hXY]
      simp only [sidePt, sub_self, zero_div, Complex.ofReal_zero, zero_mul, add_zero]
    · subst heq; simp only [hp, min_eq_right (Nat.le_succ _)]
  have hmono : ∀ i ≤ k, σ (i + 1) ≤ σ i := fun i hi => by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      simp only [hσ, zero_add, one_ne_zero, if_false, if_true]
      split_ifs <;> linarith
    · simp only [hσ, hpos.ne', if_false, hi, if_true, Nat.succ_ne_zero]
      split_ifs with h1
      · exact (fanB_lt F₀ hXY i).le
      · have : i = k := by omega
        subst this; exact hk0.le
  -- the end points are the net vertices `w`, `w'`
  have hp0 : p 0 = chart (R.vec x) e₁ e₂ (R.vec w) := by
    rw [hpi 0 (Nat.zero_le _)]
    have := sidePt_dev F₀ hXY hH hF 0 (W := Y₀) hXY (by rw [s0]; exact hb1.le)
      (by rw [s0]; exact hb0) (by rw [hlY]; exact hpack _ _ hxw)
    rw [hlY, s0] at this
    rw [this]; simp [hσ]
  have hpk : p (k + 1) = chart (R.vec x) e₁ e₂ (R.vec w') := by
    rw [hpi1 k le_rfl]
    have := sidePt_dev F₀ hXY hH hF k (W := W₁) hW1 (by rw [s1]; exact hk1)
      (by rw [s1]; exact hk0.le) (by rw [hlW]; exact hpack _ _ hw'x.symm)
    rw [hlW, s1] at this
    rw [this]; simp [hσ]
  -- the chord has length one
  have hu : ∀ {a b : Fin N.V}, (a, b) ∈ N.dedges → -mink (R.vec a) (R.vec b) = 1 :=
    fun h => unit_of_pack_H hP hH hN hL hpack h
  have htw : ht (R.vec x) (R.vec w) = 1 := by rw [ht, mink_comm]; exact hu dxw
  have htw' : ht (R.vec x) (R.vec w') = 1 := by
    rw [ht]; exact hu (dedges_of_mem_linkArcs harc).2.2
  have hchord : ‖p (k + 1) - p 0‖ = 1 := by
    have e := hF.neg_mink_chart (R.null w') (R.null w) (by rw [htw']; norm_num) (by rw [htw]; norm_num)
    rw [htw, htw', mink_comm, hu dww'] at e
    rw [hpk, hp0]
    have h2 : ‖chart (R.vec x) e₁ e₂ (R.vec w') - chart (R.vec x) e₁ e₂ (R.vec w)‖ ^ 2 = 1 := by linarith
    have hn := norm_nonneg (chart (R.vec x) e₁ e₂ (R.vec w') - chart (R.vec x) e₁ e₂ (R.vec w))
    nlinarith
  have hsum : ∑ i ∈ range (k + 1), ‖p (i + 1) - p i‖ = ‖p (k + 1) - p 0‖ := by
    rw [hchord]
    have : ∀ i ∈ range (k + 1), ‖p (i + 1) - p i‖ = σ i - σ (i + 1) := fun i hi => by
      have hi' : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
      rw [hpi1 i hi', hpi i hi']; exact sidePt_len F₀ hXY hF i (hmono i hi')
    rw [sum_congr rfl this, sum_range_sub' σ (k + 1)]
    simp [hσ]
  have hne : p (k + 1) ≠ p 0 := fun h => by rw [h, sub_self, norm_zero] at hchord; exact zero_ne_one hchord
  -- support
  by_cases hvx : v = x
  · rw [hvx]; simp only; rw [det4_eq]; ring_nf; rfl
  have hor := orient_chain p (k + 1) hne hsum (chart (R.vec x) e₁ e₂ (R.vec v)) fun i hi => by
    have hi' : i ≤ k := Nat.lt_succ_iff.1 hi
    rw [hpi1 i hi', hpi i hi']; exact sidePt_orient F₀ hXY hF hP i (hmono i hi') hvx
  rw [hp0, hpk] at hor
  exact (hF.det4_nonneg_iff (ht_pos R hxw.symm) (ht_pos R hw'x) (ht_pos R hvx)).2 hor

theorem net_face_support (hP : PolyhedronFaces R.T R.vec) (hN : N.ClosedOriented)
    (hL : ∀ v, N.linkCycleB v = true) (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v))
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (v : Fin N.V) :
    0 ≤ det4 (R.vec f.1) (R.vec f.2.1) (R.vec f.2.2) (R.vec v) :=
  net_face_support_H hP (hingeCmp_of_poly hP) hN hL hpack hf v

/-- **Nonflatness of net faces** (G1 fix 5): a unit net triangle has a vertex strictly on its inner side. If every
vertex were on its plane, every vertex would be orthogonal to its normal, of square `2`, and every determinant of
four vertices would vanish, against the nonflatness of `T`. -/
theorem net_face_pos_H (hP : PolyhedronFaces R.T R.vec) (hH : HingeCmp R) (hN : N.ClosedOriented)
    (hL : ∀ v, N.linkCycleB v = true) (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v))
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    ∃ v, 0 < det4 (R.vec f.1) (R.vec f.2.1) (R.vec f.2.2) (R.vec v) := by
  by_contra hc
  push Not at hc
  have h0 : ∀ v, mink (normal (R.vec f.1) (R.vec f.2.1) (R.vec f.2.2)) (R.vec v) = 0 := fun v => by
    rw [mink_normal]; exact le_antisymm (hc v) (net_face_support_H hP hH hN hL hpack hf v)
  have hu : ∀ {a b : Fin N.V}, (a, b) ∈ N.dedges → mink (R.vec a) (R.vec b) = -1 := fun h => by
    linarith [unit_of_pack_H hP hH hN hL hpack h]
  have hab := hu (mem_dedges_of_mem hf (d := (f.1, f.2.1)) (by simp))
  have hbc := hu (mem_dedges_of_mem hf (d := (f.2.1, f.2.2)) (by simp))
  have hca := hu (mem_dedges_of_mem hf (d := (f.2.2, f.1)) (by simp))
  have hnn : mink (normal (R.vec f.1) (R.vec f.2.1) (R.vec f.2.2))
      (normal (R.vec f.1) (R.vec f.2.1) (R.vec f.2.2)) ≠ 0 := by
    rw [mink_normal_self, R.null, R.null, R.null, hab, hbc, mink_comm (R.vec f.1) (R.vec f.2.2), hca]
    norm_num
  obtain ⟨t, -, x, hx⟩ := hP.2
  exact hx.ne' (det4_eq_zero_of_perp' hnn (h0 _) (h0 _) (h0 _) (h0 _))

theorem net_face_pos (hP : PolyhedronFaces R.T R.vec) (hN : N.ClosedOriented)
    (hL : ∀ v, N.linkCycleB v = true) (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v))
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    ∃ v, 0 < det4 (R.vec f.1) (R.vec f.2.1) (R.vec f.2.2) (R.vec v) :=
  net_face_pos_H hP (hingeCmp_of_poly hP) hN hL hpack hf

/-- The witness's vertex vectors, under packing, as an ideal realization of the net. -/
noncomputable def realizationOfPack_H (hP : PolyhedronFaces R.T R.vec) (hH : HingeCmp R) (hN : N.ClosedOriented)
    (hL : ∀ v, N.linkCycleB v = true) (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) :
    IdealRealization N where
  vec := R.vec
  null := R.null
  future := R.future
  equilateral a b h := by
    have h' := (SimpleGraph.fromRel_adj _ a b).1 h
    simp only [List.contains_iff_mem] at h'
    rcases h'.2 with h1 | h1
    · linarith [unit_of_pack_H hP hH hN hL hpack h1]
    · rw [mink_comm]; linarith [unit_of_pack_H hP hH hN hL hpack h1]

/-- The witness's vertex vectors, under packing, as an ideal realization of the net. -/
noncomputable def realizationOfPack (hP : PolyhedronFaces R.T R.vec) (hN : N.ClosedOriented)
    (hL : ∀ v, N.linkCycleB v = true) (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) :
    IdealRealization N :=
  realizationOfPack_H hP (hingeCmp_of_poly hP) hN hL hpack

/-- **Packing gives a convex realization** with exactly the net's faces (weakly: strictness is the flat-edge
theorem). -/
theorem convex_of_pack_H (hP : PolyhedronFaces R.T R.vec) (hH : HingeCmp R) (hN : N.ClosedOriented) (hC : N.connectedB = true)
    (hL : ∀ v, N.linkCycleB v = true) (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) :
    ConvexRealization (realizationOfPack_H hP hH hN hL hpack) := by
  refine ⟨fun a b h => R.distinct a b h, fun f hf x _ => net_face_support_H hP hH hN hL hpack hf x, ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f ∈ N.faces := by
    obtain ⟨-, -, x, -⟩ := hP.2
    have h3 := three_le_deg hN hC hL x
    rw [← length_linkArcs hN x] at h3
    obtain ⟨⟨a, b⟩, hab⟩ := List.exists_mem_of_length_pos (by omega : 0 < (N.linkArcs x).length)
    rcases (mem_linkArcs_iff hN).1 hab with h | h | h <;> exact ⟨_, h⟩
  obtain ⟨v, hv⟩ := net_face_pos_H hP hH hN hL hpack hf
  refine ⟨f, hf, v, ?_, hv⟩
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [det4_eq] at hv <;> linarith

theorem convex_of_pack (hP : PolyhedronFaces R.T R.vec) (hN : N.ClosedOriented) (hC : N.connectedB = true)
    (hL : ∀ v, N.linkCycleB v = true) (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) :
    ConvexRealization (realizationOfPack hP hN hL hpack) :=
  convex_of_pack_H hP (hingeCmp_of_poly hP) hN hC hL hpack

end IdealPrime
