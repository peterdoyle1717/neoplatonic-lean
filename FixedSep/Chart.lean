import FixedSep.ChartInv

/-!
# The vertex charts and the complex atlas (blueprint node B1c, part 1, §§1.3–1.4)

G1 spec `notes/g1-specs/2026-10-17-fixedsep-charts.md` (round 1 APPROVE WITH FIXES, fixes in its
§7). The chart at `v` is `starChart v` on the flat ball of radius `√3/2` about `v`, onto the disc
of radius `(√3/2)^{6/d}`, `d = deg v`, with inverse `chartInv`. Two charts overlap only at the
ends of an edge, where the transition is `ζ ↦ c' (1 − (ζ c)^{d_v/6})^{6/d_w}`, holomorphic on the
overlap. So the flat surface is a complex manifold (`instChartedSpace`, `instIsManifold`).
-/

set_option autoImplicit false

open scoped ENNReal Real Manifold
open Complex

namespace FixedSep

open Net

variable {N : Net}

/-! ## The fields of the vertex chart -/

theorem continuous_pt : Continuous (fun p : N.FlatPt => p.pt) :=
  (LipschitzWith.of_edist_le (f := fun p : N.FlatPt => p.pt)
    fun p q => edist_le_flatEDist p.pt q.pt).continuous

theorem continuous_devPt (v : Fin N.V) (k : ℕ) : Continuous (N.devPt v k) := by
  unfold Net.devPt
  fun_prop

theorem re_nonneg_of_mem_stdTri {u : ℂ} (hu : u ∈ stdTri) : 0 ≤ u.re := by
  obtain ⟨h1, h2, -⟩ := mem_stdTri_iff.1 hu
  by_contra hneg
  push Not at hneg
  have h3 : 0 < √3 := by positivity
  nlinarith

theorem coneExp_le_two {v : Fin N.V} (h3 : 3 ≤ N.deg v) : N.coneExp v ≤ 2 := by
  have hd : (3 : ℝ) ≤ N.deg v := by exact_mod_cast h3
  unfold Net.coneExp
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem coneExp_inv (v : Fin N.V) : (N.coneExp v)⁻¹ = (N.deg v : ℝ) / 6 := by
  unfold Net.coneExp
  rw [inv_div]

/-- The chart maps the flat ball of radius `√3/2` about `v` into the disc of radius
`(√3/2)^{6/d}`. -/
theorem starChart_mem_ball (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (h3 : 3 ≤ N.deg v) {p : N.FlatPt} (hp : edist (N.vtxPt hN v) p < ENNReal.ofReal (√3 / 2)) :
    ‖N.starChart v p‖ < (√3 / 2) ^ N.coneExp v := by
  obtain ⟨k, hk, hx, -⟩ := mem_star_of_edist_lt hN hL hp
  have hlt : ‖N.devPt v k p.pt‖ < √3 / 2 := by
    rw [edist_vtxPt_eq hN hL hx] at hp
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hp
  unfold Net.starChart
  rw [starChartAmb_eq hN hL h3 hk hx, norm_sectorVal]
  exact Real.rpow_lt_rpow (norm_nonneg _) hlt (coneExp_pos hN hL)

/-- The inverse maps the disc into the flat ball. -/
theorem chartInv_mem_eball (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (h3 : 3 ≤ N.deg v) {ζ : ℂ} (hζ : ‖ζ‖ < (√3 / 2) ^ N.coneExp v) :
    edist (N.vtxPt hN v) (N.chartInv hN v ζ) < ENNReal.ofReal (√3 / 2) := by
  obtain ⟨-, -, -, hnu, hlt⟩ := chartInvAmb_spec h3 hζ
  have hmem := chartInvAmb_mem h3 hζ
  rw [← chartInv_pt hN hL h3 hζ] at hmem
  rw [edist_vtxPt_eq hN hL hmem, chartInv_pt hN hL h3 hζ]
  unfold Net.chartInvAmb
  rw [devPt_faceMap hN hL, hnu]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt

/-- The inverse undoes the chart on the flat ball. -/
theorem chartInv_starChart (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (h3 : 3 ≤ N.deg v) {p : N.FlatPt} (hp : edist (N.vtxPt hN v) p < ENNReal.ofReal (√3 / 2)) :
    N.chartInv hN v (N.starChart v p) = p := by
  obtain ⟨k, hk, hx, -⟩ := mem_star_of_edist_lt hN hL hp
  have hζ := starChart_mem_ball hN hL h3 hp
  have hsc : N.starChart v p = N.sectorVal v k p.pt := starChartAmb_eq hN hL h3 hk hx
  have hsec : N.starChart v p ∈ N.chartSector v k := by
    show N.starChart v p * cexp (-(↑(2 * π * k / N.deg v) * I)) ∈ sec (2 * π / N.deg v)
    rw [hsc, sectorVal_mul_exp_neg]
    exact cpow_coneExp_mem_sec hN hL h3 (devPt_mem_stdTri hN hL hx)
  apply FlatPt.ext
  rw [chartInv_pt hN hL h3 hζ, chartInvAmb_eq hN hL h3 hk hsec, hsc, sectorVal_mul_exp_neg]
  have hcast : ((N.deg v : ℂ) / 6) = (((N.coneExp v)⁻¹ : ℝ) : ℂ) := by
    rw [coneExp_inv]
    push_cast
    ring
  have hc := coneExp_pos hN hL
  have hc2 := coneExp_le_two h3
  obtain ⟨h0, h1⟩ := arg_mem_of_mem_stdTri (devPt_mem_stdTri hN hL hx)
  have hπ := Real.pi_pos
  rw [hcast, cpow_cpow_inv hc (by nlinarith) (by nlinarith), faceMap_devPt hN hL hx]

/-- The chart undoes the inverse on the disc. -/
theorem starChart_chartInv (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (h3 : 3 ≤ N.deg v) {ζ : ℂ} (hζ : ‖ζ‖ < (√3 / 2) ^ N.coneExp v) :
    N.starChart v (N.chartInv hN v ζ) = ζ := by
  obtain ⟨hid, hζi, -, -, -⟩ := chartInvAmb_spec h3 hζ
  have hmem := chartInvAmb_mem h3 hζ
  unfold Net.starChart
  rw [chartInv_pt hN hL h3 hζ, starChartAmb_eq hN hL h3 hid hmem]
  unfold Net.sectorVal
  have hdev : N.devPt v (N.chartIdx v ζ) (N.chartInvAmb v ζ) =
      (ζ * cexp (-(↑(2 * π * N.chartIdx v ζ / N.deg v) * I))) ^ ((N.deg v : ℂ) / 6) :=
    devPt_faceMap hN hL _ _
  rw [hdev]
  have hsec : ζ * cexp (-(↑(2 * π * N.chartIdx v ζ / N.deg v) * I)) ∈ sec (2 * π / N.deg v) :=
    hζi
  generalize N.chartIdx v ζ = i at hsec ⊢
  have hd : (3 : ℝ) ≤ N.deg v := by exact_mod_cast h3
  have hd0 : (0 : ℝ) < N.deg v := by linarith
  have hπ := Real.pi_pos
  obtain ⟨h0, h1⟩ := arg_mem_of_mem_sec (by positivity) hsec
  have hc : ((N.deg v : ℂ) / 6) = (((N.deg v : ℝ) / 6 : ℝ) : ℂ) := by push_cast; ring
  have hc' : (N.coneExp v : ℂ) = ((((N.deg v : ℝ) / 6)⁻¹ : ℝ) : ℂ) := by
    rw [← coneExp_inv, inv_inv]
  have hc0 : (0 : ℝ) < (N.deg v : ℝ) / 6 := by positivity
  have hb : arg (ζ * cexp (-(↑(2 * π * i / N.deg v) * I))) * ((N.deg v : ℝ) / 6) ≤ π := by
    calc arg (ζ * cexp (-(↑(2 * π * i / N.deg v) * I))) * ((N.deg v : ℝ) / 6)
        ≤ 2 * π / N.deg v * ((N.deg v : ℝ) / 6) := mul_le_mul_of_nonneg_right h1 hc0.le
      _ = π / 3 := by field_simp; ring
      _ ≤ π := by linarith
  rw [hc, hc', cpow_cpow_inv hc0 (by nlinarith) hb, mul_left_comm, ← exp_add, add_neg_cancel,
    exp_zero, mul_one]

/-- The chart is continuous on the flat ball: on each face at `v` it is the chart of that face. -/
theorem continuousOn_starChart (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (h3 : 3 ≤ N.deg v) :
    ContinuousOn (N.starChart v) (Metric.eball (N.vtxPt hN v) (ENNReal.ofReal (√3 / 2))) := by
  have hcov : Metric.eball (N.vtxPt hN v) (ENNReal.ofReal (√3 / 2)) ⊆
      ⋃ k : Fin (N.deg v), {p : N.FlatPt | p.pt ∈ N.faceSet (N.starFace v k)} := by
    intro p hp
    rw [Metric.mem_eball, edist_comm] at hp
    obtain ⟨k, hk, hx, -⟩ := mem_star_of_edist_lt hN hL hp
    exact Set.mem_iUnion.2 ⟨⟨k, hk⟩, hx⟩
  refine ContinuousOn.mono ?_ hcov
  refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) (fun k => ?_) (fun k => ?_)
  · exact (isCompact_faceSet _).isClosed.preimage continuous_pt
  · have heq : Set.EqOn (N.starChart v) (fun p => N.sectorVal v k p.pt)
        {p : N.FlatPt | p.pt ∈ N.faceSet (N.starFace v k)} :=
      fun p hp => starChartAmb_eq hN hL h3 k.2 hp
    refine ContinuousOn.congr ?_ heq
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have hz : 0 ≤ (N.devPt v k p.pt).re ∨ (N.devPt v k p.pt).im ≠ 0 :=
      Or.inl (re_nonneg_of_mem_stdTri (devPt_mem_stdTri hN hL hp))
    have hw : 0 < ((N.coneExp v : ℂ)).re := by
      rw [ofReal_re]
      exact coneExp_pos hN hL
    have hpow : ContinuousAt (fun p : N.FlatPt => N.devPt v k p.pt ^ (N.coneExp v : ℂ)) p :=
      ContinuousAt.comp (g := fun z : ℂ => z ^ (N.coneExp v : ℂ))
        (f := fun p : N.FlatPt => N.devPt v k p.pt) (continuousAt_cpow_const_of_re_pos hz hw)
        ((continuous_devPt v k).comp continuous_pt).continuousAt
    exact continuousAt_const.mul hpow

/-- A point of a sector with `0 < α < π` has nonnegative real part or nonzero imaginary part. -/
theorem re_nonneg_or_im_ne_of_mem_sec {α : ℝ} (hα0 : 0 < α) (hαπ : α < π) {a : ℂ}
    (ha : a ∈ sec α) : 0 ≤ a.re ∨ a.im ≠ 0 := by
  by_cases him : a.im = 0
  · left
    have h2 := ha.2
    rw [him, zero_mul] at h2
    have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
    nlinarith
  · exact Or.inr him

theorem isClosed_chartSector (v : Fin N.V) (k : ℕ) : IsClosed (N.chartSector v k) :=
  (isClosed_sec _).preimage (continuous_id.mul continuous_const)

/-- The inverse is continuous on the disc: on each closed sector it is the inverse formula of
one face. -/
theorem continuousOn_chartInv (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (h3 : 3 ≤ N.deg v) :
    ContinuousOn (N.chartInv hN v) (Metric.ball 0 ((√3 / 2) ^ N.coneExp v)) := by
  have hind : Topology.IsInducing (fun p : N.FlatPt => p.pt) :=
    Topology.IsEmbedding.subtypeVal.isInducing.comp (N.toSurface).isInducing
  rw [hind.continuousOn_iff]
  refine ContinuousOn.congr (f := N.chartInvAmb v) ?_
    (fun ζ hζ => chartInv_pt hN hL h3 (mem_ball_zero_iff.1 hζ))
  have hcov : Metric.ball (0 : ℂ) ((√3 / 2) ^ N.coneExp v) ⊆
      ⋃ k : Fin (N.deg v), N.chartSector v k := by
    intro ζ _
    obtain ⟨k, hk, hζ⟩ := exists_chartSector h3 ζ
    exact Set.mem_iUnion.2 ⟨⟨k, hk⟩, hζ⟩
  refine ContinuousOn.mono ?_ hcov
  refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
    (fun k => isClosed_chartSector v k) (fun k => ?_)
  have heq : Set.EqOn (N.chartInvAmb v) (fun ζ => N.faceMap (N.starFace v k)
      ((ζ * cexp (-(↑(2 * π * (k : ℕ) / N.deg v) * I))) ^ ((N.deg v : ℂ) / 6)))
      (N.chartSector v k) :=
    fun ζ hζ => chartInvAmb_eq hN hL h3 k.2 hζ
  refine ContinuousOn.congr ?_ heq
  intro ζ hζ
  apply ContinuousAt.continuousWithinAt
  have hd : (3 : ℝ) ≤ N.deg v := by exact_mod_cast h3
  have hd0 : (0 : ℝ) < N.deg v := by linarith
  have hπ := Real.pi_pos
  have hz := re_nonneg_or_im_ne_of_mem_sec (α := 2 * π / N.deg v) (by positivity)
    (by rw [div_lt_iff₀ hd0]; nlinarith) hζ
  have hw : 0 < ((N.deg v : ℂ) / 6).re := by
    rw [show ((N.deg v : ℂ) / 6) = (((N.deg v : ℝ) / 6 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
    positivity
  have hpow : ContinuousAt (fun ζ : ℂ =>
      (ζ * cexp (-(↑(2 * π * (k : ℕ) / N.deg v) * I))) ^ ((N.deg v : ℂ) / 6)) ζ :=
    ContinuousAt.comp (g := fun z : ℂ => z ^ ((N.deg v : ℂ) / 6))
      (f := fun ζ : ℂ => ζ * cexp (-(↑(2 * π * (k : ℕ) / N.deg v) * I)))
      (continuousAt_cpow_const_of_re_pos hz hw) (continuous_id.mul continuous_const).continuousAt
  exact (continuous_faceMap _).continuousAt.comp hpow

end FixedSep

namespace Net

/-- **The chart at the vertex `v`**: the flat ball of radius `√3/2` about `v` onto the disc of
radius `(√3/2)^{6/d}`. -/
noncomputable def vertexChart (N : Net) (h : N.IsTriSurface) (v : Fin N.V) :
    OpenPartialHomeomorph N.FlatPt ℂ where
  toFun := N.starChart v
  invFun := N.chartInv h.1 v
  source := Metric.eball (N.vtxPt h.1 v) (ENNReal.ofReal (√3 / 2))
  target := Metric.ball 0 ((√3 / 2) ^ N.coneExp v)
  map_source' := fun p hp => by
    rw [Metric.mem_eball, edist_comm] at hp
    exact mem_ball_zero_iff.2 (FixedSep.starChart_mem_ball h.1 (h.2.1 v) (h.2.2 v) hp)
  map_target' := fun ζ hζ => by
    rw [Metric.mem_eball, edist_comm]
    exact FixedSep.chartInv_mem_eball h.1 (h.2.1 v) (h.2.2 v) (mem_ball_zero_iff.1 hζ)
  left_inv' := fun p hp => by
    rw [Metric.mem_eball, edist_comm] at hp
    exact FixedSep.chartInv_starChart h.1 (h.2.1 v) (h.2.2 v) hp
  right_inv' := fun ζ hζ =>
    FixedSep.starChart_chartInv h.1 (h.2.1 v) (h.2.2 v) (mem_ball_zero_iff.1 hζ)
  open_source := Metric.isOpen_eball
  open_target := Metric.isOpen_ball
  continuousOn_toFun := FixedSep.continuousOn_starChart h.1 (h.2.1 v) (h.2.2 v)
  continuousOn_invFun := FixedSep.continuousOn_chartInv h.1 (h.2.1 v) (h.2.2 v)

end Net

namespace FixedSep

open Net

variable {N : Net}

/-! ## Exports (fix 6) and covering -/

theorem vertexChart_source (h : N.IsTriSurface) (v : Fin N.V) :
    (N.vertexChart h v).source = Metric.eball (N.vtxPt h.1 v) (ENNReal.ofReal (√3 / 2)) := rfl

theorem vertexChart_target (h : N.IsTriSurface) (v : Fin N.V) :
    (N.vertexChart h v).target = Metric.ball 0 ((√3 / 2) ^ N.coneExp v) := rfl

theorem vertexChart_coe (h : N.IsTriSurface) (v : Fin N.V) :
    ⇑(N.vertexChart h v) = N.starChart v := rfl

theorem vertexChart_symm_coe (h : N.IsTriSurface) (v : Fin N.V) :
    ⇑(N.vertexChart h v).symm = N.chartInv h.1 v := rfl

theorem mem_vertexChart_source {h : N.IsTriSurface} {v : Fin N.V} {p : N.FlatPt} :
    p ∈ (N.vertexChart h v).source ↔ edist (N.vtxPt h.1 v) p < ENNReal.ofReal (√3 / 2) := by
  rw [vertexChart_source, Metric.mem_eball, edist_comm]

/-- The radial identity in the chart: `‖starChart v p‖ = r(p)^{6/d}`, `r(p)` the flat distance
from `v`. -/
theorem norm_starChart (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (h3 : 3 ≤ N.deg v) {p : N.FlatPt} (hp : edist (N.vtxPt hN v) p < ENNReal.ofReal (√3 / 2)) :
    ‖N.starChart v p‖ = (edist (N.vtxPt hN v) p).toReal ^ N.coneExp v := by
  obtain ⟨k, hk, hx, -⟩ := mem_star_of_edist_lt hN hL hp
  unfold Net.starChart
  rw [starChartAmb_eq hN hL h3 hk hx, norm_sectorVal, edist_vtxPt_eq hN hL hx,
    ENNReal.toReal_ofReal (norm_nonneg _)]

theorem norm_vertexChart (h : N.IsTriSurface) {v : Fin N.V} {p : N.FlatPt}
    (hp : p ∈ (N.vertexChart h v).source) :
    ‖N.vertexChart h v p‖ = (edist (N.vtxPt h.1 v) p).toReal ^ N.coneExp v :=
  norm_starChart h.1 (h.2.1 v) (h.2.2 v) (mem_vertexChart_source.1 hp)

theorem vertexChart_eq_zero_iff (h : N.IsTriSurface) {v : Fin N.V} {p : N.FlatPt}
    (hp : p ∈ (N.vertexChart h v).source) : N.vertexChart h v p = 0 ↔ p = N.vtxPt h.1 v := by
  have hne : edist (N.vtxPt h.1 v) p ≠ ⊤ := ne_top_of_lt (mem_vertexChart_source.1 hp)
  rw [← norm_eq_zero, norm_vertexChart h hp,
    Real.rpow_eq_zero_iff_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_eq_zero_iff,
    edist_eq_zero]
  constructor
  · rintro ⟨h0 | h0, -⟩
    · exact h0.symm
    · exact absurd h0 hne
  · rintro rfl
    exact ⟨Or.inl rfl, (coneExp_pos h.1 (h.2.1 v)).ne'⟩

/-- **Covering.** Every point lies in the source of some vertex chart (`1/√3 < √3/2`). -/
theorem exists_near_vtx (h : N.IsTriSurface) (p : N.FlatPt) :
    ∃ v, p ∈ (N.vertexChart h v).source := by
  obtain ⟨v, hv⟩ := exists_vtx_edist_le h.1 p
  refine ⟨v, mem_vertexChart_source.2 (hv.trans_lt ?_)⟩
  have h3 : 0 < √3 := by positivity
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), div_lt_div_iff₀ h3 (by norm_num)]
  nlinarith

/-! ## Overlaps -/

/-- Two faces with the same vertices, read from different corners. -/
theorem faceSet_rot (a b c : Fin N.V) : N.faceSet (a, b, c) = N.faceSet (b, c, a) := by
  have hv : verts (N := N) (a, b, c) = verts (b, c, a) := by
    ext j
    simp only [verts, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [faceSet_eq, faceSet_eq, hv]

/-- Across the edge `vw` (`w = v_{m+1}`, `v = w_{i+1}`): `w_{i+2} = v_m`. -/
theorem lv_add_two_of_edge (hN : N.ClosedOriented) {v w : Fin N.V} (hLv : N.linkCycleB v = true)
    (hLw : N.linkCycleB w = true) {m i : ℕ} (hmw : N.lv v (m + 1) = w)
    (hiv : N.lv w (i + 1) = v) : N.lv w (i + 1 + 1) = N.lv v m := by
  have harc : (v, N.lv v m) ∈ N.linkArcs w := by
    have h1 := lv_arc hN hLv m
    rw [hmw] at h1
    exact (mem_linkArcs_rotate hN).1 ((mem_linkArcs_rotate hN).1 h1)
  have h1 := lv_arc hN hLw (i + 1)
  rw [hiv] at h1
  exact linkArcs_start_unique hN h1 harc

/-- A point near both `v` and `w` lies in one of the two faces at the edge `v v_{m+1}`, for the
index `m` with `v_{m+1} = w`. -/
theorem mem_rhombus (h : N.IsTriSurface) {v w : Fin N.V} {m : ℕ} (hm : m < N.deg v)
    (hmw : N.lv v (m + 1) = w) {p : N.FlatPt} (hv : p ∈ (N.vertexChart h v).source)
    (hw : p ∈ (N.vertexChart h w).source) :
    p.pt ∈ N.faceSet (N.starFace v m) ∨ p.pt ∈ N.faceSet (N.starFace v (m + 1)) := by
  have hN := h.1
  have hL := h.2.1 v
  obtain ⟨k, hk, hx, -⟩ := mem_star_of_edist_lt hN hL (mem_vertexChart_source.1 hv)
  obtain ⟨-, -, -, hpw⟩ := mem_star_of_edist_lt hN (h.2.1 w) (mem_vertexChart_source.1 hw)
  have hvw : v ≠ w := by
    rw [← hmw]
    exact (lv_ne hN hL m).2.2.symm
  by_cases h1 : w = N.lv v (k + 1)
  · left
    have hkm : k = m := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' 1
      ((lv_eq_lv_iff hN hL (k + 1) (m + 1)).1 (by rw [← h1, hmw]))) hk hm
    rw [← hkm]
    exact hx
  by_cases h2 : w = N.lv v k
  · right
    have hmod : k % N.deg v = (m + 1) % N.deg v :=
      (lv_eq_lv_iff hN hL k (m + 1)).1 (by rw [← h2, hmw])
    rw [starFace_mod hN hL (m + 1), ← hmod, ← starFace_mod hN hL]
    exact hx
  · exact absurd (coord_eq_zero hx hvw.symm h2 h1) hpw.ne'

/-- **Overlaps.** Two vertex charts overlap only at the ends of an edge. -/
theorem adj_of_mem_source (h : N.IsTriSurface) {v w : Fin N.V} (hvw : v ≠ w) {p : N.FlatPt}
    (hv : p ∈ (N.vertexChart h v).source) (hw : p ∈ (N.vertexChart h w).source) :
    ∃ m < N.deg v, N.lv v (m + 1) = w ∧
      (p.pt ∈ N.faceSet (N.starFace v m) ∨ p.pt ∈ N.faceSet (N.starFace v (m + 1))) := by
  have hN := h.1
  have hL := h.2.1 v
  obtain ⟨k, hk, hx, -⟩ := mem_star_of_edist_lt hN hL (mem_vertexChart_source.1 hv)
  obtain ⟨-, -, -, hpw⟩ := mem_star_of_edist_lt hN (h.2.1 w) (mem_vertexChart_source.1 hw)
  have hd := deg_pos hN hL
  have key : ∃ m < N.deg v, N.lv v (m + 1) = w := by
    by_cases h1 : w = N.lv v (k + 1)
    · exact ⟨k, hk, h1.symm⟩
    by_cases h2 : w = N.lv v k
    · obtain ⟨m, hm, -, hm1⟩ := exists_lv_of_mem hN hL (lv_arc hN hL (k + N.deg v - 1))
      refine ⟨m, hm, ?_⟩
      rw [hm1, show k + N.deg v - 1 + 1 = N.deg v + k by omega, lv_deg_add hN hL, h2]
    · exact absurd (coord_eq_zero hx hvw.symm h2 h1) hpw.ne'
  obtain ⟨m, hm, hmw⟩ := key
  exact ⟨m, hm, hmw, mem_rhombus h hm hmw hv hw⟩

theorem ω₆_mul_self : ω₆ * ω₆ = ω₆ - 1 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [mul_re, sub_re, one_re, ω₆]
    linear_combination (-1 / 4 : ℝ) * h3
  · simp only [mul_im, sub_im, one_im, ω₆]
    ring

/-- **The rhombus, face `m + 1`.** With `u` the developed position at `v` in face `m + 1`
(`w = v_{m+1}`, `v = w_{i+1}`): the chart at `v` is `e^{iθ_v(m+1)} u^{6/d_v}` and the chart at
`w` is `e^{iθ_w(i+1)} (1 − u)^{6/d_w}`, with `Re u > 0` and `Re (1 − u) > 0`. -/
theorem rhombus_chart_succ (h : N.IsTriSurface) {v w : Fin N.V} {m : ℕ}
    (hmw : N.lv v (m + 1) = w) {i : ℕ} (hiv : N.lv w (i + 1) = v) {p : N.FlatPt}
    (hpv : 0 < p.pt v) (hpw : 0 < p.pt w) (hx : p.pt ∈ N.faceSet (N.starFace v (m + 1))) :
    ∃ U : ℂ, 0 < U.re ∧ 0 < (1 - U).re ∧
      N.starChart v p = cexp (↑(2 * π * ↑(m + 1) / N.deg v) * I) * U ^ (N.coneExp v : ℂ) ∧
      N.starChart w p =
        cexp (↑(2 * π * ↑(i + 1) / N.deg w) * I) * (1 - U) ^ (N.coneExp w : ℂ) := by
  obtain ⟨hN, hL, h3⟩ := h
  have hwa : N.lv w i = N.lv v (m + 1 + 1) := (lv_add_two_of_edge hN (hL w) (hL v) hiv hmw).symm
  have hx' : p.pt ∈ N.faceSet (N.starFace w i) := by
    unfold Net.starFace at hx ⊢
    rw [hwa, hiv]
    rw [hmw] at hx
    rw [← faceSet_rot]
    exact hx
  have hsum := sum_coords_starFace hN (hL v) hx
  rw [hmw] at hsum
  have hs2 : 0 < √2 := by positivity
  have hsumR : √2 * p.pt v + √2 * p.pt w + √2 * p.pt (N.lv v (m + 1 + 1)) = 1 := by
    rw [← mul_add, ← mul_add, hsum, mul_inv_cancel₀ hs2.ne']
  have hsumC : ((√2 * p.pt v : ℝ) : ℂ) + ((√2 * p.pt w : ℝ) : ℂ) +
      ((√2 * p.pt (N.lv v (m + 1 + 1)) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hsumR
  have ha0 : 0 ≤ p.pt (N.lv v (m + 1 + 1)) := coord_nonneg hx _
  have hre : (N.devPt v (m + 1) p.pt).re =
      √2 * p.pt w + √2 * p.pt (N.lv v (m + 1 + 1)) * (1 / 2) := by
    unfold Net.devPt
    rw [hmw]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, ω₆, zero_mul, sub_zero]
  have hU : 0 < (N.devPt v (m + 1) p.pt).re := by
    rw [hre]
    have := mul_pos hs2 hpw
    have := mul_nonneg hs2.le ha0
    linarith
  have hU1 : 0 < (1 - N.devPt v (m + 1) p.pt).re := by
    rw [sub_re, one_re, hre]
    have := mul_pos hs2 hpv
    have := mul_nonneg hs2.le ha0
    linarith
  have hdevw : N.devPt w i p.pt = (1 - N.devPt v (m + 1) p.pt) * ω₆ := by
    unfold Net.devPt
    rw [hwa, hiv, hmw]
    linear_combination ((√2 * p.pt (N.lv v (m + 1 + 1)) : ℝ) : ℂ) * ω₆_mul_self + ω₆ * hsumC
  refine ⟨N.devPt v (m + 1) p.pt, hU, hU1, ?_, ?_⟩
  · unfold Net.starChart
    rw [starChartAmb_eq_of_mem hN (hL v) (h3 v) (m + 1) hx]
    rfl
  · unfold Net.starChart
    rw [starChartAmb_eq_of_mem hN (hL w) (h3 w) i hx']
    unfold Net.sectorVal
    have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hU1))
    have hπ := Real.pi_pos
    rw [hdevw, ω₆_eq, cpow_mul_exp _ (by linarith) (by linarith)]
    have hdw : (0 : ℝ) < N.deg w := by exact_mod_cast deg_pos hN (hL w)
    have hθ : 2 * π * (i : ℕ) / N.deg w + N.coneExp w * (π / 3) =
        2 * π * ((i + 1 : ℕ) : ℝ) / N.deg w := by
      unfold Net.coneExp
      push_cast
      field_simp
      ring
    rw [mul_left_comm, ← exp_add, ← add_mul, ← ofReal_add, hθ, mul_comm]

/-- **The rhombus.** Near the edge `vw`, the two charts are `e^{iθ_v(m+1)} u^{6/d_v}` and
`e^{iθ_w(i+1)} (1 − u)^{6/d_w}` for one `u` with `Re u > 0`, `Re (1 − u) > 0`. -/
theorem rhombus_chart (h : N.IsTriSurface) {v w : Fin N.V} {m : ℕ}
    (hmw : N.lv v (m + 1) = w) {i : ℕ} (hiv : N.lv w (i + 1) = v) {p : N.FlatPt}
    (hpv : 0 < p.pt v) (hpw : 0 < p.pt w)
    (hp : p.pt ∈ N.faceSet (N.starFace v m) ∨ p.pt ∈ N.faceSet (N.starFace v (m + 1))) :
    ∃ U : ℂ, 0 < U.re ∧ 0 < (1 - U).re ∧
      N.starChart v p = cexp (↑(2 * π * ↑(m + 1) / N.deg v) * I) * U ^ (N.coneExp v : ℂ) ∧
      N.starChart w p =
        cexp (↑(2 * π * ↑(i + 1) / N.deg w) * I) * (1 - U) ^ (N.coneExp w : ℂ) := by
  rcases hp with hx | hx
  · have hwb := lv_add_two_of_edge h.1 (h.2.1 v) (h.2.1 w) hmw hiv
    have hx' : p.pt ∈ N.faceSet (N.starFace w (i + 1)) := by
      unfold Net.starFace at hx ⊢
      rw [hiv, hwb]
      rw [hmw] at hx
      rw [← faceSet_rot, ← faceSet_rot]
      exact hx
    obtain ⟨U, h1, h2, h3, h4⟩ := rhombus_chart_succ h hiv hmw hpw hpv hx'
    refine ⟨1 - U, h2, by rwa [sub_sub_cancel], h4, ?_⟩
    rw [sub_sub_cancel]
    exact h3
  · exact rhombus_chart_succ h hmw hiv hpv hpw hx

/-! ## Transitions -/

/-- The transition map between adjacent vertex charts. -/
noncomputable def transFun (c c' : ℂ) (a b : ℝ) (ζ : ℂ) : ℂ :=
  c' * (1 - (ζ * c) ^ (a : ℂ)) ^ (b : ℂ)

theorem transFun_differentiableOn (c c' : ℂ) (a b : ℝ) :
    DifferentiableOn ℂ (transFun c c' a b)
      {ζ | ζ * c ∈ slitPlane ∧ 1 - (ζ * c) ^ (a : ℂ) ∈ slitPlane} := by
  intro ζ hζ
  apply DifferentiableAt.differentiableWithinAt
  unfold transFun
  apply DifferentiableAt.const_mul
  have h1 : DifferentiableAt ℂ (fun y : ℂ => 1 - (y * c) ^ (a : ℂ)) ζ :=
    ((differentiableAt_id.mul_const c).cpow_const hζ.1).const_sub 1
  exact h1.cpow_const hζ.2

/-- **The transition formula** near the edge `vw`: the chart at `w` is
`c' (1 − (ζ c)^{d_v/6})^{6/d_w}` of the chart `ζ` at `v`, `c = e^{−iθ_v(m+1)}`,
`c' = e^{iθ_w(i+1)}`, with both powers taken in the slit plane. -/
theorem starChart_eq_transFun (h : N.IsTriSurface) {v w : Fin N.V} {m : ℕ} (hm : m < N.deg v)
    (hmw : N.lv v (m + 1) = w) {i : ℕ} (hiv : N.lv w (i + 1) = v) {p : N.FlatPt}
    (hv : p ∈ (N.vertexChart h v).source) (hw : p ∈ (N.vertexChart h w).source) :
    N.starChart v p * cexp (-(↑(2 * π * ↑(m + 1) / N.deg v) * I)) ∈ slitPlane ∧
      1 - (N.starChart v p * cexp (-(↑(2 * π * ↑(m + 1) / N.deg v) * I))) ^
        (((N.deg v : ℝ) / 6 : ℝ) : ℂ) ∈ slitPlane ∧
      N.starChart w p = transFun (cexp (-(↑(2 * π * ↑(m + 1) / N.deg v) * I)))
        (cexp (↑(2 * π * ↑(i + 1) / N.deg w) * I)) ((N.deg v : ℝ) / 6) (N.coneExp w)
        (N.starChart v p) := by
  obtain ⟨-, -, -, hpv⟩ := mem_star_of_edist_lt h.1 (h.2.1 v) (mem_vertexChart_source.1 hv)
  obtain ⟨-, -, -, hpw⟩ := mem_star_of_edist_lt h.1 (h.2.1 w) (mem_vertexChart_source.1 hw)
  obtain ⟨U, hU, hU1, hcv, hcw⟩ := rhombus_chart h hmw hiv hpv hpw (mem_rhombus h hm hmw hv hw)
  have hsv : N.starChart v p * cexp (-(↑(2 * π * ↑(m + 1) / N.deg v) * I)) =
      U ^ (N.coneExp v : ℂ) := by
    rw [hcv, mul_comm (cexp _) _, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have hU0 : U ≠ 0 := by
    rintro rfl
    simp at hU
  have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hU))
  have hc := coneExp_pos h.1 (h.2.1 v)
  have hc2 := coneExp_le_two (h.2.2 v)
  have hπ := Real.pi_pos
  have hlo : -π < arg U * N.coneExp v := by nlinarith
  have hhi : arg U * N.coneExp v < π := by nlinarith
  have hinv : (U ^ (N.coneExp v : ℂ)) ^ ((((N.deg v : ℝ) / 6 : ℝ) : ℂ)) = U := by
    rw [← coneExp_inv]
    exact cpow_cpow_inv hc hlo hhi.le
  refine ⟨?_, ?_, ?_⟩
  · have hr : 0 < ‖U‖ ^ N.coneExp v := Real.rpow_pos_of_pos (norm_pos_iff.2 hU0) _
    rw [hsv, mem_slitPlane_iff_arg, cpow_ofReal_eq_polar, arg_polar hr (by linarith) (by linarith)]
    exact ⟨by linarith, mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _)⟩
  · rw [hsv, hinv]
    exact mem_slitPlane_iff.2 (Or.inl hU1)
  · rw [hcw]
    unfold transFun
    rw [hsv, hinv]

/-- **The transitions are holomorphic.** -/
theorem transition_differentiableOn (h : N.IsTriSurface) (v w : Fin N.V) :
    DifferentiableOn ℂ (↑((N.vertexChart h v).symm ≫ₕ N.vertexChart h w))
      ((N.vertexChart h v).symm ≫ₕ N.vertexChart h w).source := by
  rcases eq_or_ne v w with rfl | hvw
  · refine differentiableOn_id.congr fun ζ hζ => ?_
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hζ
    exact (N.vertexChart h v).right_inv hζ.1
  rcases Set.eq_empty_or_nonempty ((N.vertexChart h v).symm ≫ₕ N.vertexChart h w).source with
    hE | ⟨ζ₀, hζ₀⟩
  · rw [hE]
    exact differentiableOn_empty
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hζ₀
  obtain ⟨m, hm, hmw, -⟩ :=
    adj_of_mem_source h hvw ((N.vertexChart h v).map_target hζ₀.1) hζ₀.2
  have harc : (w, N.lv v (m + 1 + 1)) ∈ N.linkArcs v := by
    rw [← hmw]
    exact lv_arc h.1 (h.2.1 v) (m + 1)
  obtain ⟨i, -, -, hiv⟩ := exists_lv_of_mem h.1 (h.2.1 w) ((mem_linkArcs_rotate h.1).1 harc)
  have key : ∀ ζ ∈ ((N.vertexChart h v).symm ≫ₕ N.vertexChart h w).source,
      ζ * cexp (-(↑(2 * π * ↑(m + 1) / N.deg v) * I)) ∈ slitPlane ∧
      1 - (ζ * cexp (-(↑(2 * π * ↑(m + 1) / N.deg v) * I))) ^ (((N.deg v : ℝ) / 6 : ℝ) : ℂ) ∈
        slitPlane ∧
      N.starChart w ((N.vertexChart h v).symm ζ) =
        transFun (cexp (-(↑(2 * π * ↑(m + 1) / N.deg v) * I)))
          (cexp (↑(2 * π * ↑(i + 1) / N.deg w) * I)) ((N.deg v : ℝ) / 6) (N.coneExp w) ζ := by
    intro ζ hζ
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hζ
    have hζp : N.starChart v ((N.vertexChart h v).symm ζ) = ζ :=
      (N.vertexChart h v).right_inv hζ.1
    have := starChart_eq_transFun h hm hmw hiv ((N.vertexChart h v).map_target hζ.1) hζ.2
    rw [hζp] at this
    exact this
  refine ((transFun_differentiableOn (cexp (-(↑(2 * π * ↑(m + 1) / N.deg v) * I)))
    (cexp (↑(2 * π * ↑(i + 1) / N.deg w) * I)) ((N.deg v : ℝ) / 6) (N.coneExp w)).mono
    fun ζ hζ => ⟨(key ζ hζ).1, (key ζ hζ).2.1⟩).congr fun ζ hζ => ?_
  exact (key ζ hζ).2.2

end FixedSep

/-! ## The complex atlas -/

open scoped ContDiff

namespace Net

variable {N : Net}

/-- A vertex whose chart contains `p`. -/
noncomputable def nearVtx (N : Net) (h : N.IsTriSurface) (p : N.FlatPt) : Fin N.V :=
  (FixedSep.exists_near_vtx h p).choose

/-- **The vertex charts form an atlas** of the flat surface. -/
noncomputable instance instChartedSpace [hF : Fact N.IsTriSurface] : ChartedSpace ℂ N.FlatPt where
  atlas := Set.range (N.vertexChart hF.out)
  chartAt p := N.vertexChart hF.out (N.nearVtx hF.out p)
  mem_chart_source p := (FixedSep.exists_near_vtx hF.out p).choose_spec
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- **The flat surface is a complex manifold**: the transitions are holomorphic. -/
instance instIsManifold [hF : Fact N.IsTriSurface] : IsManifold 𝓘(ℂ) ω N.FlatPt := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨v, rfl⟩ := he
  obtain ⟨w, rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
    Set.inter_univ, Set.preimage_id_eq, Function.id_comp, Function.comp_id, id_eq]
  exact (FixedSep.transition_differentiableOn hF.out v w).contDiffOn
    (OpenPartialHomeomorph.open_source _)

end Net
