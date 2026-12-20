import IdealPrime.Sampled
import IdealPrime.FanCycle
import IdealPrime.Inside

/-!
# The cusp polygon `Q_x` (assembly)

`notes/g1-specs/2026-11-05-idealprime-cuspgon.md` §5, with fixes 5–7 of its G1 verdict. In the cusp chart at `x`
the link vertices `ℓ j` of the fan are the corners `c j` of a convex polygon around `z_y = 0`, sampled at integer
positions `κ j = −ρ b j` (`b` the fan coordinate); the sample at `ρ j` is the development of the Farey point
`Y₀ + j X`, which carries the label `linkIter x y j`.

This first part: chart distances in fan coordinates (`fan_dist`), the chart of a developed Farey point
(`chart_dev`, via `seg_of_dist`), the arm comparison at a given face (`arm_at`, the tail of `arm`), and the labels
along `Y₀ + j X` (`lab_line`, `exists_Y0_lab`, `lab_line_ne`).
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Matrix

/-! ## Plane: a point at prescribed distances from two points -/

/-- A point at distances `|t| L` from `a` and `|1 - t| L` from `b` (`L = |b - a|`) is `a + t (b - a)`. -/
theorem seg_of_dist {p a b : ℂ} {t : ℝ} (h1 : ‖p - a‖ ^ 2 = t ^ 2 * ‖b - a‖ ^ 2)
    (h2 : ‖p - b‖ ^ 2 = (1 - t) ^ 2 * ‖b - a‖ ^ 2) : p = a + (t : ℂ) * (b - a) := by
  simp only [sq_norm_eq, Complex.sub_re, Complex.sub_im] at h1 h2
  have hS : (p.re - a.re - t * (b.re - a.re)) ^ 2 + (p.im - a.im - t * (b.im - a.im)) ^ 2 = 0 := by
    linear_combination (1 - t) * h1 + t * h2
  have e1 : (p.re - a.re - t * (b.re - a.re)) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (p.im - a.im - t * (b.im - a.im))]) (sq_nonneg _)
  have e2 : (p.im - a.im - t * (b.im - a.im)) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (p.re - a.re - t * (b.re - a.re))]) (sq_nonneg _)
  have r1 := (pow_eq_zero_iff two_ne_zero).1 e1
  have r2 := (pow_eq_zero_iff two_ne_zero).1 e2
  apply Complex.ext <;>
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
    linarith

/-! ## Chart distances in fan coordinates -/

variable {ℓ m e₁ e₂ : Fin 4 → ℝ}

/-- Two null vectors with heights `det2 X U ²`, `det2 X V ²` and `-⟨u, v⟩ = det2 U V ²` are at chart distance
`|s U - s V|`. -/
theorem fan_dist (hF : CuspFrame ℓ m e₁ e₂) {u v : Fin 4 → ℝ} (hu0 : mink u u = 0) (hv0 : mink v v = 0)
    {X Y₀ U V : Z2} (hXY : det2 X Y₀ = 1) (hU : det2 X U ≠ 0) (hV : det2 X V ≠ 0)
    (hu : ht ℓ u = (det2 X U : ℝ) ^ 2) (hv : ht ℓ v = (det2 X V : ℝ) ^ 2)
    (huv : -mink u v = (det2 U V : ℝ) ^ 2) :
    ‖chart ℓ e₁ e₂ u - chart ℓ e₁ e₂ v‖ ^ 2 = (fanCoord X Y₀ U - fanCoord X Y₀ V) ^ 2 := by
  have hU' : (det2 X U : ℝ) ≠ 0 := by exact_mod_cast hU
  have hV' : (det2 X V : ℝ) ≠ 0 := by exact_mod_cast hV
  have e := hF.neg_mink_chart hu0 hv0 (by rw [hu]; positivity) (by rw [hv]; positivity)
  rw [huv, hu, hv, det2_fan hXY hU hV] at e
  have hp : (det2 X U : ℝ) ^ 2 * (det2 X V : ℝ) ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hp
  linear_combination -e

variable {N : Net} {R : RivinWitness N}

theorem TFace.dev_null (G : TFace R) (W : Z2) : mink (G.dev W) (G.dev W) = 0 := by
  have := G.faceData.devR_null (castR W)
  rwa [devR_cast] at this

/-- `-⟨D W, a⟩ = det2 A W ²` and the same at the other two vertices. -/
theorem TFace.neg_mink_dev (G : TFace R) (W : Z2) :
    -mink (G.dev W) G.vecs.1 = (det2 G.pts.1 W : ℝ) ^ 2 ∧ -mink (G.dev W) G.vecs.2.1 = (det2 G.pts.2.1 W : ℝ) ^ 2 ∧
      -mink (G.dev W) G.vecs.2.2 = (det2 G.pts.2.2 W : ℝ) ^ 2 := by
  have ha := G.faceData.mink_devR_a (castR W)
  have hb := G.faceData.mink_devR_b (castR W)
  have hc := G.faceData.mink_devR_c (castR W)
  rw [devR_cast, detR_cast] at ha hb hc
  exact ⟨ha, hb, hc⟩

/-- **The chart of a developed Farey point.** For a placed face `G` at `x` (frame at `vec x`), a Farey point `W`
off `X` develops to height `det2 X W ²` at the point of the line `z_B z_C` with parameter
`(s W − s B) / (s C − s B)`. -/
theorem chart_dev (G : TFace R) (hF : CuspFrame G.vecs.1 m e₁ e₂) {X Y₀ : Z2} (hXY : det2 X Y₀ = 1)
    (hGX : PEq G.pts.1 X) {W : Z2} (hW : det2 X W ≠ 0) :
    ht G.vecs.1 (G.dev W) = (det2 X W : ℝ) ^ 2 ∧
    chart G.vecs.1 e₁ e₂ (G.dev W) = chart G.vecs.1 e₁ e₂ G.vecs.2.1 +
      (((fanCoord X Y₀ W - fanCoord X Y₀ G.pts.2.1) / (fanCoord X Y₀ G.pts.2.2 - fanCoord X Y₀ G.pts.2.1) : ℝ) : ℂ) *
        (chart G.vecs.1 e₁ e₂ G.vecs.2.2 - chart G.vecs.1 e₁ e₂ G.vecs.2.1) := by
  obtain ⟨hB, hC, hlt⟩ := fan_face hXY G hGX
  have hd := G.faceData
  obtain ⟨da, db, dc⟩ := G.neg_mink_dev W
  have hht : ∀ v, ht G.vecs.1 v = -mink v G.vecs.1 := fun _ => rfl
  have hD : ht G.vecs.1 (G.dev W) = (det2 X W : ℝ) ^ 2 := by
    rw [hht, da]; exact sq_det2_peq hGX (PEq.refl W)
  have hBh : ht G.vecs.1 G.vecs.2.1 = (det2 X G.pts.2.1 : ℝ) ^ 2 := by
    rw [hht, mink_comm, hd.lab]; exact sq_det2_peq hGX (PEq.refl _)
  have hCh : ht G.vecs.1 G.vecs.2.2 = (det2 X G.pts.2.2 : ℝ) ^ 2 := by
    rw [hht, hd.lca]
    have := sq_det2_peq (PEq.refl G.pts.2.2) hGX
    rw [this, det2_comm]; push_cast; ring
  have sq_swap : ∀ U V : Z2, (det2 U V : ℝ) ^ 2 = (det2 V U : ℝ) ^ 2 := fun U V => by
    rw [det2_comm U V]; push_cast; ring
  have d1 := fan_dist (Y₀ := Y₀) hF (G.dev_null W) hd.nb hXY hW hB hD hBh (by rw [db, sq_swap])
  have d2 := fan_dist (Y₀ := Y₀) hF (G.dev_null W) hd.nc hXY hW hC hD hCh (by rw [dc, sq_swap])
  have d3 := fan_dist (Y₀ := Y₀) hF hd.nc hd.nb hXY hC hB hCh hBh (by rw [mink_comm, hd.lbc, sq_swap])
  refine ⟨hD, seg_of_dist ?_ ?_⟩
  · rw [d1, d3, div_pow]; field_simp [sub_ne_zero.2 hlt.ne]
  · rw [d2, d3]; field_simp [sub_ne_zero.2 hlt.ne]; ring

/-! ## The arm comparison at a given face -/

/-- The tail of `arm`: at a placed face whose opposite arc holds `W`. -/
theorem arm_at (hH : HingeCmp R) (F : TFace R) {W : Z2} (hW : Primitive W)
    (hFW : side F.pts.2.1 F.pts.2.2 W ≤ 0) (q : Fin N.V) :
    -mink (R.vec (R.lab W)) (R.vec q) ≤ -mink (F.dev W) (R.vec q) := by
  obtain ⟨c1, c2, c3⟩ := F.ccw
  rcases hFW.lt_or_eq with hlt | heq
  · have hp : F.rot.pts.1 = F.pts.2.1 ∧ F.rot.pts.2.1 = F.pts.2.2 := by rw [F.pts_rot]; exact ⟨rfl, rfl⟩
    have e : side F.pts.2.1 F.pts.2.2 F.pts.1 =
        det2 F.pts.1 F.pts.2.1 * det2 F.pts.2.2 F.pts.1 * det2 F.pts.2.1 F.pts.2.2 := by
      simp only [side, det2]; ring
    have hGX : 0 < side F.rot.pts.1 F.rot.pts.2.1 F.pts.1 := by
      rw [hp.1, hp.2, e]; exact mul_pos (mul_pos c1 c3) c2
    have hGW : side F.rot.pts.1 F.rot.pts.2.1 W < 0 := by rw [hp.1, hp.2]; exact hlt
    obtain ⟨F', hle, hX', hW', -⟩ := cross_edge hH F.rot hGX hGW
    have h1 := walk hH hW _ F' le_rfl hX' hW' q
    have h2 := hle q
    rw [F.dev_rot'] at h2
    exact h1.trans h2
  · rw [side_eq] at heq
    have hprod : det2 F.pts.2.1 W * det2 F.pts.2.2 W = 0 := by
      rcases mul_eq_zero.1 heq with h | h
      · exact neg_eq_zero.1 h
      · exact absurd h c2.ne'
    rcases mul_eq_zero.1 hprod with h | h
    · have hr : F.rot.rot.pts.2.2 = F.pts.2.1 := by rw [F.pts_rot_rot]
      rw [← hr] at h
      have := vertex_le F.rot.rot hW h q
      rwa [F.rot.dev_rot', F.dev_rot'] at this
    · exact vertex_le F hW h q

/-! ## Labels along `Y₀ + j X` -/

theorem det2_line (X Y₀ : Z2) (j : ℤ) : det2 X (Y₀ + j • X) = det2 X Y₀ := by
  simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem primitive_of_det2 {X W : Z2} (h : det2 X W = 1) : Primitive W := by
  rw [primitive_iff]
  exact ⟨-X 1, X 0, by simp only [det2] at h; linarith⟩

/-- Consecutive points of the line `Y₀ + j X` read a link arc at `lab X`. -/
theorem arc_line (hN : N.ClosedOriented) {X Y₀ : Z2} (hXY : det2 X Y₀ = 1) (j : ℕ) :
    (R.lab (Y₀ + (j : ℤ) • X), R.lab (Y₀ + ((j + 1 : ℕ) : ℤ) • X)) ∈ N.linkArcs (R.lab X) := by
  have h1 : det2 X (Y₀ + (j : ℤ) • X) = 1 := by rw [det2_line, hXY]
  have hf := R.farey.tri _ _ h1
  have e : -X - (Y₀ + (j : ℤ) • X) = -(Y₀ + ((j + 1 : ℕ) : ℤ) • X) := by
    push_cast; rw [add_smul, one_smul]; abel
  rw [e, R.farey.neg] at hf
  rw [mem_linkArcs_iff hN]
  rcases hf with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- The labels along `Y₀ + j X` follow the link of `lab X`. -/
theorem lab_line (hN : N.ClosedOriented) {X Y₀ : Z2} (hXY : det2 X Y₀ = 1) (j : ℕ) :
    R.lab (Y₀ + (j : ℤ) • X) = N.linkIter (R.lab X) (R.lab Y₀) j := by
  induction j with
  | zero => simp [Net.linkIter]
  | succ j ih => rw [← linkNext_eq_of_mem hN (arc_line hN hXY j), ih]; rfl

/-- A Farey neighbour of `X` labelled `y`, for a net edge `x y`. -/
theorem exists_Y0_lab (hN : N.ClosedOriented) {X : Z2} (hX : Primitive X) {y : Fin N.V}
    (hL : N.linkCycleB (R.lab X) = true) (hxy : (R.lab X, y) ∈ N.dedges) :
    ∃ Y₀ : Z2, det2 X Y₀ = 1 ∧ R.lab Y₀ = y := by
  obtain ⟨Y₁, hY₁⟩ := exists_Y0 hX
  obtain ⟨z, hz⟩ := exists_linkArcs_of_dedge hN hxy
  have h0 := arc_line (R := R) hN hY₁ 0
  simp only [Nat.cast_zero, zero_smul, add_zero] at h0
  obtain ⟨k, -, hk⟩ := exists_iterate_eq_of_linkCycleB hN hL h0 hz
  refine ⟨Y₁ + (k : ℤ) • X, by rw [det2_line, hY₁], ?_⟩
  rw [lab_line hN hY₁, linkIter_eq_iterate, hk]

/-- Along the line from a neighbour labelled `y`, the label returns to `y` only every `deg x` steps. -/
theorem lab_line_ne (hN : N.ClosedOriented) {X Y₀ : Z2} (hXY : det2 X Y₀ = 1)
    (hL : N.linkCycleB (R.lab X) = true) {j : ℕ} (hj : j % N.deg (R.lab X) ≠ 0) :
    R.lab (Y₀ + (j : ℤ) • X) ≠ R.lab Y₀ := by
  have h0 := arc_line (R := R) hN hXY 0
  simp only [Nat.cast_zero, zero_smul, add_zero] at h0
  obtain ⟨hp, hne⟩ := linkIter_exact_period hN hL h0
  rw [length_linkArcs hN] at hp hne
  rw [lab_line hN hXY, linkIter_eq_iterate]
  have hper : Function.IsPeriodicPt (N.linkNext (R.lab X)) (N.deg (R.lab X)) (R.lab Y₀) := by
    rw [linkIter_eq_iterate] at hp; exact hp
  rw [← hper.iterate_mod_apply, ← linkIter_eq_iterate]
  have hpos : 0 < N.deg (R.lab X) := by rw [← length_linkArcs hN]; exact List.length_pos_of_mem h0
  exact hne _ (Nat.pos_of_ne_zero hj) (Nat.mod_lt _ hpos)

/-! ## Faces at `x` in the chart at `x` -/

section Faces

variable {x : Fin N.V}

theorem ht_pos (R : RivinWitness N) {v : Fin N.V} (hv : v ≠ x) : 0 < ht (R.vec x) (R.vec v) :=
  neg_mink_pos R hv

theorem TFace.frame (G : TFace R) (hG : G.labs.1 = x) (hF : CuspFrame (R.vec x) m e₁ e₂) :
    CuspFrame G.vecs.1 m e₁ e₂ := by
  simp only [TFace.vecs, hG]; exact hF

theorem TFace.labs_ne (G : TFace R) : G.labs.1 ≠ G.labs.2.1 ∧ G.labs.2.1 ≠ G.labs.2.2 ∧ G.labs.2.2 ≠ G.labs.1 :=
  ne_of_mem_linkArcs R.closed G.arc_mem

theorem TFace.heights (G : TFace R) {X : Z2} (hGX : PEq G.pts.1 X) :
    ht G.vecs.1 G.vecs.2.1 = (det2 X G.pts.2.1 : ℝ) ^ 2 ∧ ht G.vecs.1 G.vecs.2.2 = (det2 X G.pts.2.2 : ℝ) ^ 2 := by
  have hd := G.faceData
  refine ⟨?_, ?_⟩
  · show -mink G.vecs.2.1 G.vecs.1 = _
    rw [mink_comm, hd.lab]; exact sq_det2_peq hGX (PEq.refl _)
  · show -mink G.vecs.2.2 G.vecs.1 = _
    rw [hd.lca]
    have := sq_det2_peq (PEq.refl G.pts.2.2) hGX
    rw [this, det2_comm]; push_cast; ring

/-- The side of `Q_x` across a placed face at `X` has length the drop of the fan coordinate. -/
theorem side_len (G : TFace R) (hF : CuspFrame G.vecs.1 m e₁ e₂) {X Y₀ : Z2} (hXY : det2 X Y₀ = 1)
    (hGX : PEq G.pts.1 X) :
    ‖chart G.vecs.1 e₁ e₂ G.vecs.2.2 - chart G.vecs.1 e₁ e₂ G.vecs.2.1‖ =
      fanCoord X Y₀ G.pts.2.1 - fanCoord X Y₀ G.pts.2.2 := by
  obtain ⟨hB, hC, hlt⟩ := fan_face hXY G hGX
  have hd := G.faceData
  obtain ⟨hBh, hCh⟩ := G.heights hGX
  have d := fan_dist (Y₀ := Y₀) hF hd.nc hd.nb hXY hC hB hCh hBh (by
    rw [mink_comm, hd.lbc, det2_comm G.pts.2.1 G.pts.2.2]; push_cast; ring)
  have e : ‖chart G.vecs.1 e₁ e₂ G.vecs.2.2 - chart G.vecs.1 e₁ e₂ G.vecs.2.1‖ ^ 2 =
      (fanCoord X Y₀ G.pts.2.1 - fanCoord X Y₀ G.pts.2.2) ^ 2 := by rw [d]; ring
  calc _ = Real.sqrt (‖chart G.vecs.1 e₁ e₂ G.vecs.2.2 - chart G.vecs.1 e₁ e₂ G.vecs.2.1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := by rw [e]; exact Real.sqrt_sq (sub_pos.2 hlt).le

variable (hF : CuspFrame (R.vec x) m e₁ e₂)
include hF

/-- Every vertex `v ≠ x` is on the closed left of each side of `Q_x` (support). -/
theorem face_orient (hP : PolyhedronFaces R.T R.vec) (G : TFace R) (hG : G.labs.1 = x) {v : Fin N.V}
    (hv : v ≠ x) : 0 ≤ orient (chart (R.vec x) e₁ e₂ (R.vec G.labs.2.1)) (chart (R.vec x) e₁ e₂ (R.vec G.labs.2.2))
      (chart (R.vec x) e₁ e₂ (R.vec v)) := by
  obtain ⟨n1, -, n3⟩ := G.labs_ne
  rw [hG] at n1 n3
  have h := G.support hP v
  simp only [TFace.vecs, hG] at h
  exact (hF.det4_nonneg_iff (ht_pos R n1.symm) (ht_pos R n3) (ht_pos R hv)).1 h

/-- `y` is strictly left of each side of `Q_x` (the interior lemma). -/
theorem face_orient_y (hP : PolyhedronFaces R.T R.vec) (G : TFace R) (hG : G.labs.1 = x) {y : Fin N.V}
    (hyx : y ≠ x) (hq : -mink (R.vec x) (R.vec y) < 1) :
    0 < orient (chart (R.vec x) e₁ e₂ (R.vec G.labs.2.1)) (chart (R.vec x) e₁ e₂ (R.vec G.labs.2.2))
      (chart (R.vec x) e₁ e₂ (R.vec y)) := by
  obtain ⟨n1, -, n3⟩ := G.labs_ne
  rw [hG] at n1 n3
  have h := inside hP G (by rw [hG]; exact hyx) (by rw [hG]; exact hq)
  simp only [TFace.vecs, hG] at h
  exact (hF.det4_pos_iff (ht_pos R n1.symm) (ht_pos R n3) (ht_pos R hyx)).1 h

theorem chart_inj {u v : Fin N.V} (hu : u ≠ x) (hv : v ≠ x)
    (h : chart (R.vec x) e₁ e₂ (R.vec u) = chart (R.vec x) e₁ e₂ (R.vec v)) : u = v := by
  by_contra hne
  have e := hF.neg_mink_chart (R.null u) (R.null v) (ht_pos R hu).ne' (ht_pos R hv).ne'
  rw [h, sub_self, norm_zero] at e
  exact R.distinct u v hne (by simp at e; linarith)

end Faces

theorem chart_smul_m (hF : CuspFrame ℓ m e₁ e₂) (q : ℝ) : chart ℓ e₁ e₂ (q • m) = 0 := by
  simp only [chart, mink_smul_l, hF.m1, hF.m2, mul_zero, zero_div]; rfl

/-! ## The start face -/

theorem fanCoord_neg (X Y₀ Z : Z2) : fanCoord (-X) (-Y₀) Z = fanCoord X Y₀ Z := by
  simp only [fanCoord, det2_neg_left, Int.cast_neg, neg_div_neg_eq]

/-- Moving the base point to `-X` with `Y₀`. -/
theorem transport {X X' Y₀ : Z2} (h : PEq X' X) (hXY : det2 X Y₀ = 1) :
    ∃ Y', det2 X' Y' = 1 ∧ R.lab Y' = R.lab Y₀ ∧ ∀ Z, fanCoord X' Y' Z = fanCoord X Y₀ Z := by
  rcases h with rfl | rfl
  · exact ⟨Y₀, hXY, rfl, fun _ => rfl⟩
  · refine ⟨-Y₀, by rw [det2_neg_left, det2_neg_right, neg_neg, hXY], R.farey.neg _, fun Z => fanCoord_neg _ _ Z⟩

/-- A face of `T` at every vertex of nonzero degree (its cusp length is its degree). -/
theorem exists_face_at (x : Fin N.V) (hx : N.deg x ≠ 0) : ∃ G : TFace R, G.labs.1 = x := by
  by_contra h
  push Not at h
  have h0 : cuspLen R.T R.lift x = 0 := by
    rw [cuspLen_eq]
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    rcases hr : (tnet R).rotAt x t with _ | e
    · exact cornerAt_none hr _
    · exfalso
      rcases rotAt_eq_some hr with rfl | rfl | rfl
      · exact h ⟨_, ht, 0, 1, IsDeck.one _⟩ rfl
      · exact h ⟨_, ht, 1, 1, IsDeck.one _⟩ rfl
      · exact h ⟨_, ht, 2, 1, IsDeck.one _⟩ rfl
  rw [R.cusp] at h0
  exact hx (by exact_mod_cast h0)

/-- **The start** (fix 5): a placed face `F₀` at `x` and a Farey neighbour `Y₀` of its first point labelled `y`,
with the fan coordinate `0` of `Y₀` in `(b 1, b 0]`. -/
theorem exists_start (hN : N.ClosedOriented) {x y : Fin N.V} (hL : N.linkCycleB x = true)
    (hxy : (x, y) ∈ N.dedges) (hdeg : N.deg x ≠ 0) :
    ∃ (F₀ : TFace R) (Y₀ : Z2), F₀.labs.1 = x ∧ det2 F₀.pts.1 Y₀ = 1 ∧ R.lab Y₀ = y ∧
      fanB F₀ Y₀ 1 < 0 ∧ 0 ≤ fanB F₀ Y₀ 0 := by
  obtain ⟨G, hG⟩ := exists_face_at (R := R) x hdeg
  have hlX : R.lab G.pts.1 = x := G.lab_pts.1.trans hG
  obtain ⟨Y₀, hY, hlY⟩ := exists_Y0_lab hN G.primitive.1 (by rw [hlX]; exact hL) (by rw [hlX]; exact hxy)
  obtain ⟨F, hFX, hFW⟩ := fan G hY (by rw [hY]; norm_num)
  obtain ⟨hB, hC, hlt⟩ := fan_face hY F hFX
  have hFx : F.labs.1 = x := by rw [← F.lab_pts.1, hFX.lab R.farey.neg, hlX]
  have h0 : fanCoord G.pts.1 Y₀ Y₀ = 0 := by
    simp only [fanCoord, show det2 Y₀ Y₀ = 0 by simp [det2]; ring, Int.cast_zero, zero_div]
  have hs := side_fan hY hB hC (show det2 G.pts.1 Y₀ ≠ 0 by rw [hY]; norm_num)
  rw [h0] at hs
  have hs' : (side F.pts.2.1 F.pts.2.2 Y₀ : ℝ) ≤ 0 := by exact_mod_cast hFW
  have hP2 : 0 < ((det2 G.pts.1 F.pts.2.1 : ℝ) * det2 G.pts.1 F.pts.2.2 * det2 G.pts.1 Y₀) ^ 2 := by
    have : ((det2 G.pts.1 F.pts.2.1 : ℝ) * det2 G.pts.1 F.pts.2.2 * det2 G.pts.1 Y₀) ≠ 0 := by
      rw [hY]; push_cast
      exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hB) (by exact_mod_cast hC)) one_ne_zero
    positivity
  set sB := fanCoord G.pts.1 Y₀ F.pts.2.1
  set sC := fanCoord G.pts.1 Y₀ F.pts.2.2
  have hprod : (0 - sB) * (sC - 0) * (sC - sB) ≤ 0 := by
    rw [hs] at hs'; by_contra hc; push Not at hc; nlinarith
  have hC0 : sC ≤ 0 := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos (mul_pos (show 0 < sB by linarith) hc) (sub_pos.2 hlt)]
  have hB0 : 0 ≤ sB := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos (mul_pos_of_neg_of_neg hc (show sC < 0 by linarith)) (sub_pos.2 hlt)]
  rcases hC0.lt_or_eq with hneg | hzero
  · obtain ⟨Y', h1, h2, h3⟩ := transport (R := R) hFX hY
    refine ⟨F, Y', hFx, h1, h2.trans hlY, ?_, ?_⟩
    · rw [fanB_succ, h3]; exact hneg
    · show 0 ≤ fanCoord F.pts.1 Y' F.pts.2.1; rw [h3]; exact hB0
  · have hTX : PEq F.turn.pts.1 G.pts.1 := F.turn_spec.1.trans hFX
    obtain ⟨Y', h1, h2, h3⟩ := transport (R := R) hTX hY
    have hT2 : fanCoord G.pts.1 Y₀ F.turn.pts.2.1 = 0 := by rw [fanCoord_peq _ _ F.turn_spec.2]; exact hzero
    refine ⟨F.turn, Y', by rw [F.turn_labs.1, hFx], h1, h2.trans hlY, ?_, ?_⟩
    · rw [fanB_succ, h3, ← hT2]; exact (fan_face hY F.turn hTX).2.2
    · show 0 ≤ fanCoord F.turn.pts.1 Y' F.turn.pts.2.1; rw [h3, hT2]

/-! ## Integer positions -/

/-- `ρ`: the product of `|det2 X B_r|` over one period. -/
noncomputable def rhoF (F₀ : TFace R) : ℕ :=
  ∏ r ∈ Finset.range (nper R F₀.labs.1), (det2 F₀.pts.1 (fseq F₀ r).pts.2.1).natAbs

/-- The sample positions (fix 5): `κ j = −(ρ / d_r) a_r + 6 ρ ⌊j / n⌋`, `r = j % n`; this is `−ρ b j`. -/
noncomputable def kpos (F₀ : TFace R) (Y₀ : Z2) (j : ℕ) : ℤ :=
  -((rhoF F₀ : ℤ) / det2 F₀.pts.1 (fseq F₀ (j % nper R F₀.labs.1)).pts.2.1) *
      det2 Y₀ (fseq F₀ (j % nper R F₀.labs.1)).pts.2.1 +
    6 * (rhoF F₀ : ℤ) * ((j / nper R F₀.labs.1 : ℕ) : ℤ)

section Positions

variable (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
include hXY

theorem fanB_period_mul (r q : ℕ) :
    fanB F₀ Y₀ (r + nper R F₀.labs.1 * q) = fanB F₀ Y₀ r - q * N.deg F₀.labs.1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show r + nper R F₀.labs.1 * (q + 1) = (r + nper R F₀.labs.1 * q) + nper R F₀.labs.1 by ring,
      fanB_period F₀ hXY, ih]
    push_cast; ring

theorem rhoF_pos : 0 < rhoF F₀ :=
  Finset.prod_pos fun r _ => Int.natAbs_pos.2 (fan_face hXY _ (fseq_X F₀ r)).1

theorem kpos_eq (hdeg : N.deg F₀.labs.1 = 6) (j : ℕ) :
    (kpos F₀ Y₀ j : ℝ) = -(rhoF F₀ : ℝ) * fanB F₀ Y₀ j := by
  have hr : j % nper R F₀.labs.1 < nper R F₀.labs.1 := Nat.mod_lt _ (nper_pos F₀)
  have hd0 := (fan_face hXY _ (fseq_X F₀ (j % nper R F₀.labs.1))).1
  have hdvd : det2 F₀.pts.1 (fseq F₀ (j % nper R F₀.labs.1)).pts.2.1 ∣ (rhoF F₀ : ℤ) :=
    Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hr)))
  have hj : fanB F₀ Y₀ j = fanB F₀ Y₀ (j % nper R F₀.labs.1) - (j / nper R F₀.labs.1 : ℕ) * 6 := by
    conv_lhs => rw [← Nat.mod_add_div j (nper R F₀.labs.1)]
    rw [fanB_period_mul F₀ hXY, hdeg]; push_cast; ring
  have hd0' : (det2 F₀.pts.1 (fseq F₀ (j % nper R F₀.labs.1)).pts.2.1 : ℝ) ≠ 0 := by exact_mod_cast hd0
  rw [hj, kpos, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_div hdvd hd0']
  generalize j / nper R F₀.labs.1 = qq
  simp only [fanB, fanCoord]
  push_cast
  field_simp
  ring

end Positions

/-! ## The cusp polygon -/

/-- **The cusp polygon `Q_x`** (spec §5, fixes 5–7). For a pair `x, y` with `x y` a net edge, `deg x = 6`,
`q = -⟨x, y⟩ < 1` least among `-⟨u, y⟩`, and a cusp frame at `x` with second null vector `q⁻¹ y` (so `z_y = 0`):
a convex polygon around `0` with six unit marks, the five off `y` at radius `≥ 1`, whose corners are chart points
of vertices `v ≠ x` and which contains the chart point of every vertex `v ≠ x`. -/
theorem cusp_polygon_H (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hH : HingeCmp R) {x y : Fin N.V} (hyx : y ≠ x)
    (hxy : (x, y) ∈ N.dedges) (hL : N.linkCycleB x = true) (hdeg : N.deg x = 6)
    (hq : -mink (R.vec x) (R.vec y) < 1)
    (hmin : ∀ u, u ≠ y → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec y))
    (hF : CuspFrame (R.vec x) ((-mink (R.vec x) (R.vec y))⁻¹ • R.vec y) e₁ e₂) :
    ∃ (b : ℕ → ℂ) (M : ℕ) (idx : ℕ → ℕ), ConvexAround b M ∧ Marks b M idx ∧
      (∀ k, IsCorner b M k → ∃ v, v ≠ x ∧ b k = chart (R.vec x) e₁ e₂ (R.vec v)) ∧
      ∀ v, v ≠ x → Contains b M (chart (R.vec x) e₁ e₂ (R.vec v)) := by
  have hq0 : 0 < -mink (R.vec x) (R.vec y) := neg_mink_pos R hyx.symm
  have hy0 : chart (R.vec x) e₁ e₂ (R.vec y) = 0 := by
    have := chart_smul_m hF (-mink (R.vec x) (R.vec y))
    rwa [smul_inv_smul₀ hq0.ne'] at this
  have hyh : ht (R.vec x) (R.vec y) = -mink (R.vec x) (R.vec y) := by simp only [ht]; rw [mink_comm]
  obtain ⟨F₀, Y₀, hx, hXY, hlY, hb1, hb0⟩ := exists_start (R := R) hN hL hxy (by omega)
  have hlX : R.lab F₀.pts.1 = x := F₀.lab_pts.1.trans hx
  subst hx
  have hρ := rhoF_pos F₀ hXY
  have hκ := kpos_eq F₀ hXY hdeg
  have hGx : ∀ j, (fseq F₀ j).labs.1 = F₀.labs.1 := fseq_x F₀
  have hv22 : ∀ j, (fseq F₀ j).labs.2.2 = ell F₀ (j + 1) := fseq_far F₀
  set c : ℕ → ℂ := fun j => chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ j)) with hc
  have hcont : ∀ j v, v ≠ F₀.labs.1 → 0 ≤ orient (c j) (c (j + 1)) (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec v)) := by
    intro j v hv
    have := face_orient hF hP (fseq F₀ j) (hGx j) hv
    rwa [hv22] at this
  have hd : SampleData c (kpos F₀ Y₀) (nper R F₀.labs.1) (6 * rhoF F₀) :=
    { pos := nper_pos F₀
      mono := fun j => by
        have h3 := fanB_lt F₀ hXY j
        have : (kpos F₀ Y₀ j : ℝ) < kpos F₀ Y₀ (j + 1) := by
          rw [hκ, hκ]; have : (0 : ℝ) < rhoF F₀ := by exact_mod_cast hρ
          nlinarith
        exact_mod_cast this
      start := by
        have : (kpos F₀ Y₀ 0 : ℝ) ≤ 0 := by
          rw [hκ]; have : (0 : ℝ) < rhoF F₀ := by exact_mod_cast hρ
          nlinarith
        exact_mod_cast this
      kper := fun j => by
        have : (kpos F₀ Y₀ (j + nper R F₀.labs.1) : ℝ) = kpos F₀ Y₀ j + ((6 * rhoF F₀ : ℕ) : ℤ) := by
          rw [hκ, hκ, fanB_period F₀ hXY, hdeg]; push_cast; ring
        exact_mod_cast this
      cper := fun j => by simp only [hc]; rw [ell_period]
      cv := fun j i => hcont j _ (ell_ne_x F₀ i).symm
      inside := fun j => by
        rw [← hy0]
        have := face_orient_y hF hP (fseq F₀ j) (hGx j) hyx hq
        rwa [hv22] at this
      inj := fun j j' hj hj' h =>
        ell_inj F₀ hj hj' (chart_inj hF (ell_ne_x F₀ j).symm (ell_ne_x F₀ j').symm h) }
  have hρR : (0 : ℝ) < rhoF F₀ := by exact_mod_cast hρ
  -- the sides of `Q_x`: length = drop of the fan coordinate
  have hlen : ∀ j, ‖c (j + 1) - c j‖ = ((kpos F₀ Y₀ (j + 1) - kpos F₀ Y₀ j : ℤ) : ℝ) * (1 / rhoF F₀) := by
    intro j
    have := side_len (fseq F₀ j) ((fseq F₀ j).frame (hGx j) hF) hXY (fseq_X F₀ j)
    simp only [TFace.vecs, hGx, hv22] at this
    change ‖chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ (j + 1))) -
      chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (fseq F₀ j).labs.2.1)‖ = _
    rw [this, ← fanB_succ F₀ j]
    change fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1) = _
    push_cast; rw [hκ, hκ]; field_simp; ring
  have hstep := hd.step_len hlen
  refine ⟨sample c (kpos F₀ Y₀), 6 * rhoF F₀, fun j => rhoF F₀ * j, hd.convexAround, ?_, ?_, ?_⟩
  · refine ⟨fun a b h => (Nat.mul_lt_mul_left hρ).2 h, fun j => by ring, fun j => ?_, fun j hj => ?_⟩
    · simp only [arcLen, hstep, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [show rhoF F₀ * (j + 1) - rhoF F₀ * j = rhoF F₀ by rw [Nat.mul_succ]; omega]
      field_simp
    · -- the mark at `ρ j` is the development of `Y₀ + j X`, labelled `linkIter x y j ≠ y` (fix 6)
      show 1 ≤ ‖sample c (kpos F₀ Y₀) (rhoF F₀ * j)‖
      set k := rhoF F₀ * j with hk
      obtain ⟨s1, s2⟩ := hd.sideOf_spec k
      set j' := sideOf (kpos F₀ Y₀) k with hj'
      set W : Z2 := Y₀ + (j : ℤ) • F₀.pts.1 with hW
      have hW1 : det2 F₀.pts.1 W = 1 := by rw [hW, det2_line, hXY]
      have hW0 : det2 F₀.pts.1 W ≠ 0 := by rw [hW1]; norm_num
      have hsW : fanCoord F₀.pts.1 Y₀ W = -(j : ℝ) := by
        have e : det2 Y₀ W = -(j : ℤ) * det2 F₀.pts.1 Y₀ := by
          simp only [hW, det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        simp only [fanCoord, hW1, e, hXY]; push_cast; ring
      have r1 : (kpos F₀ Y₀ j' : ℝ) ≤ (k : ℝ) := by exact_mod_cast s1
      have r2 : (k : ℝ) < kpos F₀ Y₀ (j' + 1) := by exact_mod_cast s2
      have hkR : (k : ℝ) = rhoF F₀ * j := by rw [hk]; push_cast; ring
      rw [hκ, hkR] at r1 r2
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
      have hlab : R.lab W ≠ y := by
        rw [← hlY]
        exact lab_line_ne hN hXY (by rw [hlX]; exact hL) (by rw [hlX, hdeg]; exact hj)
      have hm := hmin _ hlab
      obtain ⟨hDh, hDc⟩ := chart_dev (fseq F₀ j') ((fseq F₀ j').frame (hGx j') hF) hXY (fseq_X F₀ j') hW0
      simp only [TFace.vecs, hGx, hv22] at hDh hDc
      rw [hW1] at hDh
      have htp : tpar (kpos F₀ Y₀) j' k = (fanCoord F₀.pts.1 Y₀ W - fanCoord F₀.pts.1 Y₀ (fseq F₀ j').pts.2.1) /
          (fanCoord F₀.pts.1 Y₀ (fseq F₀ j').pts.2.2 - fanCoord F₀.pts.1 Y₀ (fseq F₀ j').pts.2.1) := by
        have hden : fanB F₀ Y₀ (j' + 1) - fanB F₀ Y₀ j' ≠ 0 := by linarith
        have hden' : fanB F₀ Y₀ j' - fanB F₀ Y₀ (j' + 1) ≠ 0 := by linarith
        simp only [tpar]; push_cast
        rw [hκ, hκ, hkR, hsW, ← eB, ← eC]
        have hρr : (0 : ℝ) < rhoF F₀ := by exact_mod_cast hρ
        have hden2 : -(rhoF F₀ : ℝ) * fanB F₀ Y₀ (j' + 1) - -(rhoF F₀ : ℝ) * fanB F₀ Y₀ j' ≠ 0 := by
          have : -(rhoF F₀ : ℝ) * fanB F₀ Y₀ (j' + 1) - -(rhoF F₀ : ℝ) * fanB F₀ Y₀ j' =
            -(rhoF F₀ : ℝ) * (fanB F₀ Y₀ (j' + 1) - fanB F₀ Y₀ j') := by ring
          rw [this]; exact mul_ne_zero (by linarith) hden
        rw [div_eq_div_iff hden2 hden]
        ring
      have hsamp : sample c (kpos F₀ Y₀) k = chart (R.vec F₀.labs.1) e₁ e₂ ((fseq F₀ j').dev W) := by
        rw [SampleData.sample_def, ← hj', htp, hDc]; rfl
      have e := hF.neg_mink_chart ((fseq F₀ j').dev_null W) (R.null y) (by rw [hDh]; norm_num)
        (by rw [hyh]; exact hq0.ne')
      rw [hDh, hyh, hy0, sub_zero, ← hsamp] at e
      push_cast at e
      have h1 : 1 ≤ ‖sample c (kpos F₀ Y₀) k‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg (sample c (kpos F₀ Y₀) k)]
  · intro k hk
    obtain ⟨j, hj⟩ := hd.isCorner_sample hk
    exact ⟨ell F₀ j, (ell_ne_x F₀ j).symm, hj⟩
  · intro v hv k
    obtain ⟨j, -, h⟩ := hd.step k
    rw [h]
    exact mul_nonneg (one_div_pos.2 (hd.delta_pos j)).le (hcont j v hv)

theorem cusp_polygon (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) {x y : Fin N.V} (hyx : y ≠ x)
    (hxy : (x, y) ∈ N.dedges) (hL : N.linkCycleB x = true) (hdeg : N.deg x = 6)
    (hq : -mink (R.vec x) (R.vec y) < 1)
    (hmin : ∀ u, u ≠ y → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec y))
    (hF : CuspFrame (R.vec x) ((-mink (R.vec x) (R.vec y))⁻¹ • R.vec y) e₁ e₂) :
    ∃ (b : ℕ → ℂ) (M : ℕ) (idx : ℕ → ℕ), ConvexAround b M ∧ Marks b M idx ∧
      (∀ k, IsCorner b M k → ∃ v, v ≠ x ∧ b k = chart (R.vec x) e₁ e₂ (R.vec v)) ∧
      ∀ v, v ≠ x → Contains b M (chart (R.vec x) e₁ e₂ (R.vec v)) :=
  cusp_polygon_H hN hP (hingeCmp_of_poly hP) hyx hxy hL hdeg hq hmin hF

end IdealPrime
