import FixedSep.BlendLoad
import FixedSep.BulkSum

/-!
# E1c, packet 5, part 2: the collar on the net about a cone point

Part 1's blend on the net about a cone point `o` of degree `d`, with `K = s/50`, `R = √K ≥ 338` and `r` the flat
distance from `o`. The weight is `χ = clamp((3R − r)/R, 0, 1)` (`collarChi`): `1` on `r ≤ 2R`, `0` on `r ≥ 3R`,
varying by at most `1/R` on a face. The inner row `Q = collarRow` is packet 4's `coneRow N o (q + c) L` for a corner
row `q`, with `c = collarConst` making `Q − qOut` vanish at the collar point `(0, L₁, 0)`. The trial is
`blendRow qOut Q χ` (fixed-base (16)); the references are `blendRef α (angle Q) (meanBlend χ)`, `α` the chord angles
of `f`; the loads are part 1's (fixed-base (22)). On each face meeting `r ≤ 3R + 1`, both face sums are `π`, the
trial's sines are at least `min(τ, 3/32)`, and its angles are within `32 (2η + G/R) + 64η + 2ε` of the references,
where `η = collarEta` (packet 4's `matchEta`), `G = (L₂ − L₁ + d L₂) η` and `ε = collarEps s = 6144/ρ²`,
`ρ = (2R − 9 − √3)/3`. Core faces (every corner at `r ≤ 2R`) carry `Q`'s angles, their own references. Band faces
take part 1's `blendRef_face_bounds` at `q = qOut`: `qOut`'s angles are within `ε` of `α` (`face_sum_le`), and
`ε ≤ 1/8` once `R ≥ 338`, so with `α`'s sines at least `1/4` its sines are at least `1/8`; packet 4's bounds give
`Q − qOut` (`band_match`). Within `r ≤ 3R + 1` the references' defect is the load. The loads vanish off
`2R − 1 < r < 3R + 1`, sum to zero, satisfy `|B_v| ≤ (4/R)(64η + ε)`, and have dual size at most `√(3 L₂) Σ|B|/τ'`
against every row of sine margin `τ'` (part 1's `dualLe_rootPaths`, with paths to `o` of at most `L₂` edges).

The math desk's note 1 on E1c's plan: E1c's departures from fixed-base §4 make the cones' share of `e`
`O(K^{−1/4} log³K)`, not the proof's `K^{−1/2} log³K`, so the Lean proof gives `e → 0`, not the proof's rate.

* `collarWeight`, `collarWeight_mem_Icc`, `collarWeight_eq_one`, `collarWeight_eq_zero`, `lt_of_collarWeight_ne_zero`,
  `lt_of_collarWeight_ne_one`, `abs_collarWeight_sub_le`, `collarChi`: the weight;
* `ofReal_toReal_edist`, `edist_faceVertex_le_one`, `abs_toReal_edist_sub_le_one`, `abs_collarChi_sub_le`: flat
  distances on a face;
* `level_le_coneNbr_add_one`, `corner_coneFace_cases`, `exists_label_face`: a face near `o` as a face at a label;
* `le_edist_cone`, `qOut_face`, `sum_chordAngle_of_flatSep`: `qOut` and the chord angles near `o`;
* `collarConst`, `corner_coneFace_level`, `band_match`: the matching on a band face;
* `collarRow`, `collarEta`, `collarEps`, `collar_L_facts`, `collarEta_nonneg`, `sin_collarRow`,
  `angleExcess_collarRow`: the inner row near `o`;
* `collarTrial`, `collarRef`, `collarLoad`, `collar_face`: the trial, the references and the loads on a face;
* `collarLoad_eq_zero`, `collar_defect`, `collar_face_sums`, `abs_collarLoad_le`: the loads at a vertex;
* `sum_collarLoad`, `exists_path_collar`, `dualLe_collarLoad`: the zero sum and the path dual bound.
-/

set_option autoImplicit false

namespace FixedSep.Collar

noncomputable section

open FixedSep Net Set BlendLoad ConeNet OuterFan Matching NetDiscs CornerRow ConeLab
open scoped Real ENNReal

variable {N : Net}

/-! ## The weight -/

/-- The collar weight at flat distance `r`: `clamp((3R − r)/R, 0, 1)` (fixed-base's `χ`). -/
def collarWeight (R r : ℝ) : ℝ := min 1 (max 0 ((3 * R - r) / R))

theorem collarWeight_mem_Icc (R r : ℝ) : collarWeight R r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem collarWeight_eq_one {R r : ℝ} (hR : 0 < R) (hr : r ≤ 2 * R) : collarWeight R r = 1 := by
  have h : 1 ≤ (3 * R - r) / R := by rw [le_div_iff₀ hR]; linarith
  exact min_eq_left (le_max_of_le_right h)

theorem collarWeight_eq_zero {R r : ℝ} (hR : 0 < R) (hr : 3 * R ≤ r) : collarWeight R r = 0 := by
  have h : (3 * R - r) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le
  unfold collarWeight
  rw [max_eq_left h, min_eq_right zero_le_one]

theorem lt_of_collarWeight_ne_zero {R r : ℝ} (hR : 0 < R) (h : collarWeight R r ≠ 0) : r < 3 * R :=
  lt_of_not_ge fun hc => h (collarWeight_eq_zero hR hc)

theorem lt_of_collarWeight_ne_one {R r : ℝ} (hR : 0 < R) (h : collarWeight R r ≠ 1) : 2 * R < r :=
  lt_of_not_ge fun hc => h (collarWeight_eq_one hR hc)

theorem abs_collarWeight_sub_le {R : ℝ} (hR : 0 < R) (r r' : ℝ) :
    |collarWeight R r - collarWeight R r'| ≤ |r - r'| / R := by
  have hc : ∀ t t' : ℝ, |min 1 (max 0 t) - min 1 (max 0 t')| ≤ |t - t'| := by
    intro t t'
    have h1 := le_abs_self (t - t')
    have h2 := neg_abs_le (t - t')
    rw [abs_le]
    constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith
  have e : (3 * R - r) / R - (3 * R - r') / R = -(r - r') / R := by ring
  calc |collarWeight R r - collarWeight R r'| ≤ |(3 * R - r) / R - (3 * R - r') / R| := hc _ _
    _ = |r - r'| / R := by rw [e, abs_div, abs_neg, abs_of_pos hR]

/-- The collar weight on the net about `o`, from the flat distance `r` to `o`. -/
def collarChi (N : Net) (hN : N.ClosedOriented) (o : Fin N.V) (R : ℝ) (x : Fin N.V) : ℝ :=
  collarWeight R (edist (N.vtxPt hN o) (N.vtxPt hN x)).toReal

/-! ## Flat distances on a face -/

theorem ofReal_toReal_edist (hP : N.IsPrimeSixNet) (x y : Fin N.V) :
    ENNReal.ofReal (edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 y)).toReal = edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 y) :=
  ENNReal.ofReal_toReal (Net.FlatPt.edist_ne_top (isPrimeSixNet_parts hP).2.1 _ _)

theorem edist_faceVertex_le_one (hP : N.IsPrimeSixNet) {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces)
    (a b : Fin 3) : edist (N.vtxPt hP.1 (N.faceVertex g a)) (N.vtxPt hP.1 (N.faceVertex g b)) ≤ 1 := by
  have hd : ∀ x y : Fin N.V, (x, y) ∈ N.dedges →
      edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 y) ≤ 1 ∧ edist (N.vtxPt hP.1 y) (N.vtxPt hP.1 x) ≤ 1 := by
    intro x y h
    have hxy : N.graph.Adj x y :=
      (graph_adj_iff_adjB N x y).2 ⟨fst_ne_snd_of_mem_dedges hP.1 h, (adjB_of_dedge h).1⟩
    exact ⟨edist_vtxPt_le_one hP hxy, edist_vtxPt_le_one hP hxy.symm⟩
  have h1 := hd g.1 g.2.1 (List.mem_flatMap.2 ⟨g, hg, by simp⟩)
  have h2 := hd g.2.1 g.2.2 (List.mem_flatMap.2 ⟨g, hg, by simp⟩)
  have h3 := hd g.2.2 g.1 (List.mem_flatMap.2 ⟨g, hg, by simp⟩)
  fin_cases a <;> fin_cases b <;> simp [Net.faceVertex] <;> tauto

theorem abs_toReal_edist_sub_le_one (hP : N.IsPrimeSixNet) (o : Fin N.V) {g : Fin N.V × Fin N.V × Fin N.V}
    (hg : g ∈ N.faces) (a b : Fin 3) :
    |(edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a))).toReal -
      (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g b))).toReal| ≤ 1 := by
  have hC := (isPrimeSixNet_parts hP).2.1
  have key : ∀ a b : Fin 3, (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a))).toReal ≤
      (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g b))).toReal + 1 := by
    intro a b
    have t := (edist_triangle (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g b))
      (N.vtxPt hP.1 (N.faceVertex g a))).trans (add_le_add le_rfl (edist_faceVertex_le_one hP hg b a))
    have t' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨Net.FlatPt.edist_ne_top hC _ _, ENNReal.one_ne_top⟩) t
    rwa [ENNReal.toReal_add (Net.FlatPt.edist_ne_top hC _ _) ENNReal.one_ne_top, ENNReal.toReal_one] at t'
  have := key a b
  have := key b a
  rw [abs_le]
  constructor <;> linarith

theorem abs_collarChi_sub_le (hP : N.IsPrimeSixNet) (o : Fin N.V) {R : ℝ} (hR : 0 < R)
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) (a b : Fin 3) :
    |collarChi N hP.1 o R (N.faceVertex g a) - collarChi N hP.1 o R (N.faceVertex g b)| ≤ 1 / R :=
  (abs_collarWeight_sub_le hR _ _).trans
    (div_le_div_of_nonneg_right (abs_toReal_edist_sub_le_one hP o hg a b) hR.le)

/-! ## Labels on a face near `o` -/

theorem level_le_coneNbr_add_one (d : ℕ) (j : Fin 6) {P : ConeLabel} (ha : 1 ≤ P.2.1) :
    P.2.1 + P.2.2 ≤ (coneNbr d j P).2.1 + (coneNbr d j P).2.2 + 1 := by
  obtain ⟨k, a, b⟩ := P
  dsimp only at ha
  fin_cases j <;> simp only [coneNbr] <;> (try split_ifs) <;> (try simp) <;> omega

theorem corner_coneFace_cases (d : ℕ) (P : ConeLabel) (j : Fin 6) (i : Fin 3) :
    corner (coneFace d P j) i = P ∨ corner (coneFace d P j) i = coneNbr d j P ∨
      corner (coneFace d P j) i = coneNbr d (j + 1) P := by
  fin_cases i <;> simp [coneFace, corner]

/-- **A face near `o` from one label**: a face of `N` with a corner at flat distance `r ∈ (0, 3R + 1]` from the cone
point `o`, `R = √(s/50)`, is face `j` at a label `P` of that corner, off the apex, with `coneR P = r`. -/
theorem exists_label_face (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {a : Fin 3}
    (h0 : 0 < (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a))).toReal)
    (h3 : (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a))).toReal ≤ 3 * √(s / 50) + 1) :
    ∃ P : ConeLabel, ∃ j : Fin 6, 1 ≤ P.2.1 ∧
      coneR P = (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a))).toReal ∧
      ∀ i, N.faceVertex g (i + a) = coneLab N o (corner (coneFace (N.deg o) P j) i) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨hcone, hret, -⟩ := outer_hyps_of_flatSep hP hV hU hs hsep hfar ho
  have hRR : √(s / 50) * √(s / 50) = s / 50 := Real.mul_self_sqrt (by linarith)
  have hR81 : 81 ≤ √(s / 50) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith)
  have hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) < ENNReal.ofReal (3 * √(s / 50) + 2) := by
    rw [← ofReal_toReal_edist hP]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hr : 3 * √(s / 50) + 2 + 1 + √3 / 3 ≤ 2 * (s / 50) - 162 + 1 + √3 / 3 := by nlinarith
  obtain ⟨P, -, hP0, hPx, hPe⟩ := exists_coneLab_of_edist h hcone hret hr hx
  have hPr : coneR P = (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a))).toReal := by
    have hc0 : 0 ≤ coneR P := norm_nonneg _
    rw [hPe, ENNReal.toReal_ofReal hc0]
  have ha : 1 ≤ P.2.1 := by
    rcases hP0 with h00 | h1
    · exfalso
      have e : coneR P = 0 := by simp [coneR, h00, latPt]
      linarith
    · exact h1
  have hl := level_le_coneR P
  have hs3 : (1 : ℝ) ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hl0 : (0 : ℝ) ≤ ((P.2.1 + P.2.2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlev : ((P.2.1 + P.2.2 : ℕ) : ℝ) ≤ 2 * coneR P := le_trans (le_mul_of_one_le_right hl0 hs3) hl
  have hM : ((P.2.1 + P.2.2 : ℕ) : ℝ) + 1 < 2 * (s / 50) - 162 + 1 + √3 / 3 := by
    nlinarith [hlev, hPr, h3, hR81, hRR]
  obtain ⟨j, hj⟩ := exists_coneFace_of_faceVertex h hcone hret ha hM hg hPx.symm
  exact ⟨P, j, ha, hPr, hj⟩

/-! ## `qOut` on a face away from the core -/

/-- Cone points other than `o` are far from the vertices near `o`. -/
theorem le_edist_cone (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s) {o : Fin N.V}
    (ho : N.deg o ≠ 6) {x : Fin N.V} {r d : ℝ} (hr : 0 ≤ r) (hd0 : 0 ≤ d) (hrd : r + d ≤ s)
    (hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal r)
    (hd : ENNReal.ofReal d ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x)) {c : Fin N.V} (hc : N.deg c ≠ 6) :
    ENNReal.ofReal d ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c) := by
  by_cases hco : c = o
  · rw [hco, edist_comm]
    exact hd
  by_contra hlt
  push Not at hlt
  have e : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 c) < ENNReal.ofReal (r + d) := by
    rw [ENNReal.ofReal_add hr hd0]
    exact (edist_triangle _ _ _).trans_lt
      (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx) hx hlt)
  exact hc (NetDiscs.hconeM_of_flatSep hP hsep hrd o ho c hco e)

/-- **`qOut` on a face away from the core**: on a face of `N` whose corners are all at flat distance more than
`2R − 1` from the cone point `o` and one of them at most `3R + 1`, `R = √(s/50) ≥ 338`, `qOut`'s angles are within
`6144/ρ²` of `f`'s chord angles, `ρ = (2R − 9 − √3)/3` (`face_sum_le`, its discs from `bulk_hyps_of_flatSep` at
distance `2R − 1` from the cone points), and their sines are at least `1/8` (`f`'s chord sines are at least `1/4`,
`sin_chordAngle_of_flatSep`, and `6144/ρ² ≤ 1/8`). -/
theorem qOut_face (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) (hR : 338 ≤ √(s / 50)) {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces)
    (hlo : ∀ k, ENNReal.ofReal (2 * √(s / 50) - 1) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g k)))
    {a : Fin 3}
    (hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1))
    (j : Fin 3) :
    |N.angle (DiscBound.qOut hP.1 f) g j - chordAngle (fun v => f (N.vtxPt hP.1 v)) g j| ≤
        6144 / ((2 * √(s / 50) - 9 - √3) / 3) ^ 2 ∧
      1 / 8 ≤ Real.sin (N.angle (DiscBound.qOut hP.1 f) g j) := by
  set R := √(s / 50) with hRdef
  have hRR : R * R = s / 50 := Real.mul_self_sqrt (by linarith)
  have h3 : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3' : 0 < √3 := by positivity
  set ρ := (2 * R - 9 - √3) / 3 with hρdef
  have hρ : 221.75 ≤ ρ := by rw [hρdef]; linarith
  obtain ⟨h6h, -, -, hcones⟩ := NetDiscs.net_discs hP hs hsep hfar
  obtain ⟨-, -, hoh⟩ := hcones o ho
  -- every corner within `3R + 2` of `o`
  have hcor : ∀ k, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g k)) ≤ ENNReal.ofReal (3 * R + 2) := by
    intro k
    calc edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g k))
        ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) +
          edist (N.vtxPt hP.1 (N.faceVertex g a)) (N.vtxPt hP.1 (N.faceVertex g k)) := edist_triangle _ _ _
      _ ≤ ENNReal.ofReal (3 * R + 1) + ENNReal.ofReal 1 := by
          rw [ENNReal.ofReal_one]; exact add_le_add hx (edist_faceVertex_le_one hP hg a k)
      _ = ENNReal.ofReal (3 * R + 2) := by rw [← ENNReal.ofReal_add (by linarith) zero_le_one]; ring_nf
  -- the discs at each corner
  have hbulk : ∀ k, N.deg (N.faceVertex g k) = 6 ∧
      (∀ v : Fin N.V, edist (N.vtxPt hP.1 (N.faceVertex g k)) (N.vtxPt hP.1 v) <
        ENNReal.ofReal (ρ + 1 + √3 / 3) → N.deg v = 6) ∧
      ∀ k₀ : ℕ, Set.InjOn (LatChart.latChart hP.1 (LatDev.devLabel N (N.faceVertex g k) k₀))
        (Metric.ball 0 (ρ + 1 + √3 / 3)) := by
    intro k
    refine NetDiscs.bulk_hyps_of_flatSep hP hsep (d := 2 * R - 1) (fun c hc => ?_) (by linarith) ?_
    · exact le_edist_cone hP hsep ho (by linarith) (by linarith) (by nlinarith) (hcor k) (hlo k).le hc
    · rw [le_min_iff]
      constructor
      · rw [hρdef]; linarith
      · rw [hρdef]; nlinarith
  -- the hub is far from every corner
  have hhub : ∀ k, ENNReal.ofReal ((134 + √3) / 3) ≤ edist (N.vtxPt hP.1 (N.faceVertex g k)) (N.vtxPt hP.1 h₀) := by
    intro k
    by_contra hlt
    push Not at hlt
    have e : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 h₀) < ENNReal.ofReal (3 * R + 2 + (134 + √3) / 3) := by
      rw [ENNReal.ofReal_add (by linarith) (by positivity)]
      exact (edist_triangle _ _ _).trans_lt
        (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcor k)) (hcor k) hlt)
    have e' : ENNReal.ofReal (3 * R + 2 + (134 + √3) / 3) ≤ ENNReal.ofReal (2 * (s / 50) - 162 + 1 + √3 / 3) :=
      ENNReal.ofReal_le_ofReal (by nlinarith)
    exact absurd (hoh.trans_lt (e.trans_le e')) (lt_irrefl _)
  have hsum := BulkSum.face_sum_le hU h6h hg (by linarith) (fun k => (hbulk k).2.1)
    (fun k => ⟨0, (hbulk k).2.2 0⟩) hhub
  have hsq : (N.angle (DiscBound.qOut hP.1 f) g j - chordAngle (fun v => f (N.vtxPt hP.1 v)) g j) ^ 2 ≤
      (6144 / ρ ^ 2) ^ 2 := by
    have e : (6144 / ρ ^ 2) ^ 2 = 37748736 / ρ ^ 4 := by rw [div_pow, ← pow_mul]; norm_num
    rw [e]
    refine le_trans ?_ hsum
    exact Finset.single_le_sum (f := fun i =>
      (N.angle (DiscBound.qOut hP.1 f) g i - chordAngle (fun v => f (N.vtxPt hP.1 v)) g i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have habs := abs_le_of_sq_le_sq hsq (by positivity)
  refine ⟨habs, ?_⟩
  have hsin := sin_chordAngle_of_flatSep hP hV hU hs hsep hfar ho hx hg rfl j
  have hε : 6144 / ρ ^ 2 ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (pow_pos (by linarith) 2) (by norm_num)]
    nlinarith
  have hss := Real.abs_sin_sub_sin_le (N.angle (DiscBound.qOut hP.1 f) g j)
    (chordAngle (fun v => f (N.vtxPt hP.1 v)) g j)
  rw [abs_le] at hss
  linarith [hss.1, habs]

/-! ## Face sums near `o` -/

/-- **`f`'s chord angles sum to `π`** on a face with a corner within `3R + 1` of the cone point `o`: the corner ratios
at corners `0` and `1` have positive imaginary parts (`chordAngle_range_of_flatSep`), so the three chord sides are
positive, and the chord sine at corner `0` is positive (`sin_chordAngle_of_flatSep`), so the sides are strict. -/
theorem sum_chordAngle_of_flatSep (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s)
    (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {x : Fin N.V}
    (hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal (3 * √(s / 50) + 1))
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {a : Fin 3} (hga : N.faceVertex g a = x) :
    ∑ j, chordAngle (fun v => f (N.vtxPt hP.1 v)) g j = π := by
  have h0 := (chordAngle_range_of_flatSep hP hV hU hs hsep hfar ho hx hg hga 0).1
  have h1 := (chordAngle_range_of_flatSep hP hV hU hs hsep hfar ho hx hg hga 1).1
  have hsin := sin_chordAngle_of_flatSep hP hV hU hs hsep hfar ho hx hg hga 0
  set F : Fin N.V → ℂ := fun v => f (N.vtxPt hP.1 v) with hF
  have e0 : cornerRatio F g 0 = (F g.2.2 - F g.1) / (F g.2.1 - F g.1) := rfl
  have e1 : cornerRatio F g 1 = (F g.1 - F g.2.1) / (F g.2.2 - F g.2.1) := rfl
  rw [e0] at h0
  rw [e1] at h1
  obtain ⟨ha0, hb0⟩ := Seam.ne_zero_of_im_div_pos h0
  obtain ⟨ha1, -⟩ := Seam.ne_zero_of_im_div_pos h1
  have ec : chordAngle F g 0 = triAngle ‖F g.2.1 - F g.2.2‖ ‖F g.2.2 - F g.1‖ ‖F g.1 - F g.2.1‖ := rfl
  have hT : TriStrict ‖F g.2.1 - F g.2.2‖ ‖F g.2.2 - F g.1‖ ‖F g.1 - F g.2.1‖ :=
    triStrict_of_sin_pos (norm_pos_iff.2 (sub_ne_zero.2 (sub_ne_zero.1 ha1).symm)) (norm_pos_iff.2 hb0)
      (norm_pos_iff.2 (sub_ne_zero.2 (sub_ne_zero.1 ha0).symm)) (by rw [← ec]; linarith)
  rw [Fin.sum_univ_three]
  exact chordAngle_sum F g hT

/-! ## The matching on a band face -/

/-- The constant that makes the inner row `q + c` meet `qo` at the collar point `(0, L₁, 0)`. -/
def collarConst (N : Net) (o : Fin N.V) (qo : Fin N.V → ℝ) (q : ConeLabel → ℝ) (L₁ : ℕ) : ℝ :=
  qo (coneLab N o (0, L₁, 0)) - q (0, L₁, 0)

/-- The corners of face `j` at a label `P` off the apex, of level at least `2`, are off the apex, and their levels are
within `1` of `P`'s. -/
theorem corner_coneFace_level {d : ℕ} {P : ConeLabel} (ha : 1 ≤ P.2.1) (hl : 2 ≤ P.2.1 + P.2.2) (j : Fin 6)
    (i : Fin 3) :
    1 ≤ (corner (coneFace d P j) i).2.1 ∧
      P.2.1 + P.2.2 ≤ (corner (coneFace d P j) i).2.1 + (corner (coneFace d P j) i).2.2 + 1 ∧
      (corner (coneFace d P j) i).2.1 + (corner (coneFace d P j) i).2.2 ≤ P.2.1 + P.2.2 + 1 := by
  rcases corner_coneFace_cases d P j i with e | e | e <;> rw [e]
  · exact ⟨ha, by omega, by omega⟩
  · exact ⟨one_le_coneNbr ha hl j, level_le_coneNbr_add_one d j ha, coneNbr_level_le d j P⟩
  · exact ⟨one_le_coneNbr ha hl (j + 1), level_le_coneNbr_add_one d (j + 1) ha, coneNbr_level_le d (j + 1) P⟩

/-- **The matching on a band face**: at a face of `N` that is face `j` at a label `P` off the apex of level in
`[L₁ + 1, L₂ − 1]`, the difference `coneRow (q + c) L − qOut`, `c = collarConst`, changes by at most `2 matchEta`
between corners (`match_of_flatSep`'s edge bound, through `P`) and is at most `(L₂ − L₁ + d L₂) matchEta` at each
corner (its value bound against `(0, L₁, 0)`, where the difference vanishes). -/
theorem band_match (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {q : ConeLabel → ℝ} (hq : IsCornerRow (N.deg o) q) {C r₁ : ℝ} (hC : 0 ≤ C)
    (htail : ∀ P : ConeLabel, 1 ≤ P.2.1 → r₁ ≤ coneR P → ∀ j : Fin 6,
      |cornerDev (N.deg o) q (coneNbr (N.deg o) j P) - cornerDev (N.deg o) q P| ≤
        C * Real.log (coneR P) ^ 3 / coneR P ^ 2)
    {L₁ L₂ L : ℕ} (hL₁ : 2 ≤ L₁) (hr₁ : r₁ ≤ √3 / 2 * L₁) (hL : L₂ + 1 < L)
    (hLM : 2 * (L : ℝ) ≤ 2 * (s / 50) - 162 + 1 + √3 / 3)
    (hT : 0 < (2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o - (L₂ : ℝ) ^ N.coneExp o / N.coneExp o -
      ((L₂ : ℝ) + 1) ^ (N.coneExp o - 1))
    {g : Fin N.V × Fin N.V × Fin N.V} {a : Fin 3} {P : ConeLabel} {j : Fin 6} (ha : 1 ≤ P.2.1)
    (hP1 : L₁ + 1 ≤ P.2.1 + P.2.2) (hP2 : P.2.1 + P.2.2 + 1 ≤ L₂)
    (hface : ∀ i, N.faceVertex g (i + a) = coneLab N o (corner (coneFace (N.deg o) P j) i)) :
    (∀ i k : Fin 3,
      |(coneRow N o (fun x => q x + collarConst N o (DiscBound.qOut hP.1 f) q L₁) L (N.faceVertex g i) -
          DiscBound.qOut hP.1 f (N.faceVertex g i)) -
        (coneRow N o (fun x => q x + collarConst N o (DiscBound.qOut hP.1 f) q L₁) L (N.faceVertex g k) -
          DiscBound.qOut hP.1 f (N.faceVertex g k))| ≤
        2 * matchEta (N.deg o) C ((2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o) L₁ L₂) ∧
      ∀ i : Fin 3,
        |coneRow N o (fun x => q x + collarConst N o (DiscBound.qOut hP.1 f) q L₁) L (N.faceVertex g i) -
            DiscBound.qOut hP.1 f (N.faceVertex g i)| ≤
          ((L₂ - L₁ + N.deg o * L₂ : ℕ) : ℝ) *
            matchEta (N.deg o) C ((2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o) L₁ L₂ := by
  set c := collarConst N o (DiscBound.qOut hP.1 f) q L₁ with hc
  set η := matchEta (N.deg o) C ((2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o) L₁ L₂ with hη
  set G : Fin N.V → ℝ := fun x => coneRow N o (fun x => q x + c) L x - DiscBound.qOut hP.1 f x with hG
  obtain ⟨hedge, hval⟩ := match_of_flatSep hP hV hU hs hsep hfar ho hq hC htail c hL₁ hr₁ hL hLM hT
  have hl2 : 2 ≤ P.2.1 + P.2.2 := by omega
  have hfv : ∀ i, N.faceVertex g i = coneLab N o (corner (coneFace (N.deg o) P j) (i - a)) := fun i => by
    rw [← hface (i - a), sub_add_cancel]
  -- each corner is within `η` of `P`
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hedge P ha (by omega) (by omega) 0)
  have hcP : ∀ i, |G (coneLab N o (corner (coneFace (N.deg o) P j) i)) - G (coneLab N o P)| ≤ η := by
    intro i
    rcases corner_coneFace_cases (N.deg o) P j i with e | e | e <;> rw [e]
    · simp [hη0]
    · exact hedge P ha (by omega) (by omega) j
    · exact hedge P ha (by omega) (by omega) (j + 1)
  refine ⟨fun i k => ?_, fun i => ?_⟩
  · change |G (N.faceVertex g i) - G (N.faceVertex g k)| ≤ 2 * η
    rw [hfv i, hfv k]
    have h1 := hcP (i - a)
    have h2 := hcP (k - a)
    rw [abs_sub_comm] at h2
    calc _ ≤ _ := abs_sub_le _ (G (coneLab N o P)) _
      _ ≤ η + η := add_le_add h1 h2
      _ = 2 * η := by ring
  · change |G (N.faceVertex g i)| ≤ _
    obtain ⟨hcone, hret, -⟩ := outer_hyps_of_flatSep hP hV hU hs hsep hfar ho
    have h := isTriSurface_of_isPrimeSixNet hP
    have hP0 : G (coneLab N o (0, L₁, 0)) = 0 := by
      have e := coneRow_coneLab h hcone hret (hq.add_const c) hLM (P := (0, L₁, 0)) (Or.inr (by dsimp; omega))
        (by dsimp; omega)
      show coneRow N o (fun x => q x + c) L (coneLab N o (0, L₁, 0)) -
        DiscBound.qOut hP.1 f (coneLab N o (0, L₁, 0)) = 0
      rw [e, hc, collarConst]
      ring
    rw [hfv i]
    obtain ⟨h1, h2, h3⟩ := corner_coneFace_level (d := N.deg o) ha hl2 j (i - a)
    have hv : |G (coneLab N o (corner (coneFace (N.deg o) P j) (i - a))) - G (coneLab N o (0, L₁, 0))| ≤
        ((L₂ - L₁ + N.deg o * L₂ : ℕ) : ℝ) * η :=
      hval _ (0, L₁, 0) h1 (by dsimp; omega) (by omega) (by omega) (by dsimp; omega) (by dsimp; omega)
    rw [hP0, sub_zero] at hv
    exact hv

/-! ## The collar on a face near `o` -/

/-- The inner row on the net about the cone point `o`: the corner row `q` plus `collarConst`, carried to the net by the
labels of level below `L` (`coneRow`). -/
def collarRow (N : Net) (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (o : Fin N.V) (q : ConeLabel → ℝ) (L₁ L : ℕ) :
    Fin N.V → ℝ :=
  coneRow N o (fun x => q x + collarConst N o (DiscBound.qOut hN f) q L₁) L

/-- The matching's edge bound about `o` (`matchEta` at `match_of_flatSep`'s chart radius). -/
def collarEta (N : Net) (o : Fin N.V) (C s : ℝ) (L₁ L₂ : ℕ) : ℝ :=
  matchEta (N.deg o) C ((2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o) L₁ L₂

/-- `qOut`'s angles are within `collarEps s` of `f`'s chord angles on band faces (`qOut_face`). -/
def collarEps (s : ℝ) : ℝ := 6144 / ((2 * √(s / 50) - 9 - √3) / 3) ^ 2

/-- The bounds on `L` that the core lemmas take, from `L₂ + 1 < L`, `2(3R + 1)/√3 + 1 ≤ L₂` and `2L ≤ M`. -/
theorem collar_L_facts {s R : ℝ} (hR : 0 ≤ R) {L₂ L : ℕ} (hL : L₂ + 1 < L)
    (hL₂R : 2 * (3 * R + 1) / √3 + 1 ≤ L₂) (hLM : 2 * (L : ℝ) ≤ 2 * (s / 50) - 162 + 1 + √3 / 3) :
    2 * (2 * (L : ℝ) / √3 + 2) ≤ s ∧ 3 * R + 3 / 2 + 1 + √3 / 3 ≤ L ∧
      2 * (3 * R + 3 / 2) + 2 * √3 ≤ L * √3 := by
  have h3 : (1 : ℝ) ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have h3' : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hLL : (L₂ : ℝ) + 2 ≤ L := by exact_mod_cast (by omega : L₂ + 2 ≤ L)
  have hu : 2 * (3 * R + 1) / √3 * √3 = 2 * (3 * R + 1) := div_mul_cancel₀ _ (by positivity)
  have hLu : 2 * (3 * R + 1) / √3 + 3 ≤ L := by linarith
  have hu2 : 2 * (3 * R + 1) / 2 ≤ 2 * (3 * R + 1) / √3 :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) h3'.le
  have hdiv : 2 * (L : ℝ) / √3 ≤ 2 * L := div_le_self (by positivity) h3
  refine ⟨by linarith, by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_right hLu (Real.sqrt_nonneg 3)
  rw [add_mul, hu] at this
  linarith

/-- `matchEta` is nonnegative (`match_of_flatSep`'s edge bound at `(0, L₁, 0)`). -/
theorem collarEta_nonneg (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {q : ConeLabel → ℝ} (hq : IsCornerRow (N.deg o) q) {C r₁ : ℝ} (hC : 0 ≤ C)
    (htail : ∀ P : ConeLabel, 1 ≤ P.2.1 → r₁ ≤ coneR P → ∀ j : Fin 6,
      |cornerDev (N.deg o) q (coneNbr (N.deg o) j P) - cornerDev (N.deg o) q P| ≤
        C * Real.log (coneR P) ^ 3 / coneR P ^ 2)
    {L₁ L₂ L : ℕ} (hL₁ : 2 ≤ L₁) (hr₁ : r₁ ≤ √3 / 2 * L₁) (hL : L₂ + 1 < L)
    (hLM : 2 * (L : ℝ) ≤ 2 * (s / 50) - 162 + 1 + √3 / 3)
    (hT : 0 < (2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o - (L₂ : ℝ) ^ N.coneExp o / N.coneExp o -
      ((L₂ : ℝ) + 1) ^ (N.coneExp o - 1)) (hL₁₂ : L₁ ≤ L₂) :
    0 ≤ collarEta N o C s L₁ L₂ := by
  obtain ⟨hedge, -⟩ := match_of_flatSep hP hV hU hs hsep hfar ho hq hC htail 0 hL₁ hr₁ hL hLM hT
  exact (abs_nonneg _).trans (hedge (0, L₁, 0) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) 0)

/-- **The inner row's margin near `o`**: on every face with a corner within `3R + 1` of `o`, the inner row's angles
have sine at least the corner row's margin `τ` (`sin_angle_core_of_flatSep` at radius `3R + 3/2`). -/
theorem sin_collarRow (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {q : ConeLabel → ℝ} (hq : IsCornerRow (N.deg o) q) {τ : ℝ}
    (hτ : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, τ ≤ Real.sin (labAngle q (coneFace (N.deg o) P j) i))
    {L₁ L₂ L : ℕ} (hL : L₂ + 1 < L) (hL₂R : 2 * (3 * √(s / 50) + 1) / √3 + 1 ≤ L₂)
    (hLM : 2 * (L : ℝ) ≤ 2 * (s / 50) - 162 + 1 + √3 / 3) {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces)
    {a : Fin 3}
    (hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1))
    (i : Fin 3) : τ ≤ Real.sin (N.angle (collarRow N hP.1 f o q L₁ L) g i) := by
  obtain ⟨hLs, hr, hrL⟩ := collar_L_facts (Real.sqrt_nonneg _) hL hL₂R hLM
  obtain ⟨hcone, hret, -⟩ := outer_hyps_of_flatSep hP hV hU hs hsep hfar ho
  have h := isTriSurface_of_isPrimeSixNet hP
  refine sin_angle_core_of_flatSep hP hsep ho (fun P hP' j i => ?_)
    (fun P hPv hPL => coneRow_coneLab h hcone hret (hq.add_const _) hLM hPv hPL) hLs hr hrL
    (x := N.faceVertex g a) ?_ hg (a := a) rfl i
  · rw [labAngle_add_const]
    exact hτ P hP' j i
  · exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))

/-- **The inner row is flat near `o`**: its angle excess vanishes at every vertex within `3R + 1` of `o`
(`angleExcess_core_of_flatSep` at radius `3R + 3/2`). -/
theorem angleExcess_collarRow (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {q : ConeLabel → ℝ} (hq : IsCornerRow (N.deg o) q)
    {L₁ L₂ L : ℕ} (hL : L₂ + 1 < L) (hL₂R : 2 * (3 * √(s / 50) + 1) / √3 + 1 ≤ L₂)
    (hLM : 2 * (L : ℝ) ≤ 2 * (s / 50) - 162 + 1 + √3 / 3) {x : Fin N.V}
    (hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)) :
    N.angleExcess (collarRow N hP.1 f o q L₁ L) x = 0 := by
  obtain ⟨hLs, hr, hrL⟩ := collar_L_facts (Real.sqrt_nonneg _) hL hL₂R hLM
  obtain ⟨hcone, hret, -⟩ := outer_hyps_of_flatSep hP hV hU hs hsep hfar ho
  have h := isTriSurface_of_isPrimeSixNet hP
  have h3 : 0 ≤ √3 := Real.sqrt_nonneg 3
  refine angleExcess_core_of_flatSep hP hsep ho (hq.add_const _)
    (fun P hPv hPL => coneRow_coneLab h hcone hret (hq.add_const _) hLM hPv hPL) hLs hr (by linarith) ?_
  exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))

/-- The trial row about `o`: `qOut` blended into the inner row by the collar weight (fixed-base (16)). -/
def collarTrial (N : Net) (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (o : Fin N.V) (q : ConeLabel → ℝ) (L₁ L : ℕ)
    (R : ℝ) : Fin N.V → ℝ :=
  blendRow (DiscBound.qOut hN f) (collarRow N hN f o q L₁ L) (collarChi N hN o R)

/-- The references about `o`: `f`'s chord angles blended into the inner row's angles by the face means of the collar
weight (the plan's `α_out + θ_T d_T`). -/
def collarRef (N : Net) (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (o : Fin N.V) (q : ConeLabel → ℝ) (L₁ L : ℕ)
    (R : ℝ) : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ :=
  blendRef (chordAngle (fun v => f (N.vtxPt hN v))) (N.angle (collarRow N hN f o q L₁ L))
    (meanBlend N (collarChi N hN o R))

/-- The loads about `o` (fixed-base (22)). -/
def collarLoad (N : Net) (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (o : Fin N.V) (q : ConeLabel → ℝ) (L₁ L : ℕ)
    (R : ℝ) : Fin N.V → ℝ :=
  blendLoad N (chordAngle (fun v => f (N.vtxPt hN v))) (N.angle (collarRow N hN f o q L₁ L))
    (meanBlend N (collarChi N hN o R)) (collarChi N hN o R)

/-- **The collar on a face near `o`**: on a face of `N` with a corner within `3R + 1` of the cone point `o`,
`R = √(s/50) ≥ 338`, the inner row's angles and `f`'s chord angles each sum to `π`; the trial
(`blendRow qOut Q χ`, `Q = collarRow`, `χ = collarChi` at `R`) has sines at least `min τ (3/32)`; its angles are
within `32 (2η + G/R) + (64η + ε) + ε` of the references (`blendRef α (angle Q) (meanBlend χ)`, `α` the chord
angles), `η = collarEta`, `G = (L₂ − L₁ + d L₂) η`, `ε = collarEps s`; and each corner's term of the load is at most
`(2/(3R)) (64η + ε)`. Core faces (every corner within `2R`) carry `Q`'s angles, their own references; band faces take
`blendRef_face_bounds` at `q = qOut`, `τ = 1/8`, `κ = 1/R`. -/
theorem collar_face (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) (hR : 338 ≤ √(s / 50)) {q : ConeLabel → ℝ} (hq : IsCornerRow (N.deg o) q)
    {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, τ ≤ Real.sin (labAngle q (coneFace (N.deg o) P j) i))
    {C r₁ : ℝ} (hC : 0 ≤ C)
    (htail : ∀ P : ConeLabel, 1 ≤ P.2.1 → r₁ ≤ coneR P → ∀ j : Fin 6,
      |cornerDev (N.deg o) q (coneNbr (N.deg o) j P) - cornerDev (N.deg o) q P| ≤
        C * Real.log (coneR P) ^ 3 / coneR P ^ 2)
    {L₁ L₂ L : ℕ} (hL₁ : 2 ≤ L₁) (hr₁ : r₁ ≤ √3 / 2 * L₁) (hL : L₂ + 1 < L)
    (hLM : 2 * (L : ℝ) ≤ 2 * (s / 50) - 162 + 1 + √3 / 3)
    (hT : 0 < (2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o - (L₂ : ℝ) ^ N.coneExp o / N.coneExp o -
      ((L₂ : ℝ) + 1) ^ (N.coneExp o - 1))
    (hL₁R : (L₁ : ℝ) ≤ 2 * √(s / 50) - 1) (hL₂R : 2 * (3 * √(s / 50) + 1) / √3 + 1 ≤ L₂)
    (hsmall : 2 * collarEta N o C s L₁ L₂ +
      ((L₂ - L₁ + N.deg o * L₂ : ℕ) : ℝ) * collarEta N o C s L₁ L₂ / √(s / 50) ≤ 1 / 1024)
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {a : Fin 3}
    (hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1))
    (j : Fin 3) :
    ∑ i, N.angle (collarRow N hP.1 f o q L₁ L) g i = π ∧
      ∑ i, chordAngle (fun v => f (N.vtxPt hP.1 v)) g i = π ∧
      min τ (3 / 32) ≤ Real.sin (N.angle (collarTrial N hP.1 f o q L₁ L (√(s / 50))) g j) ∧
      |N.angle (collarTrial N hP.1 f o q L₁ L (√(s / 50))) g j - collarRef N hP.1 f o q L₁ L (√(s / 50)) g j| ≤
        32 * (2 * collarEta N o C s L₁ L₂ +
            ((L₂ - L₁ + N.deg o * L₂ : ℕ) : ℝ) * collarEta N o C s L₁ L₂ / √(s / 50)) +
          (64 * collarEta N o C s L₁ L₂ + collarEps s) + collarEps s ∧
      |meanBlend N (collarChi N hP.1 o (√(s / 50))) g - collarChi N hP.1 o (√(s / 50)) (N.faceVertex g j)| *
          |N.angle (collarRow N hP.1 f o q L₁ L) g j - chordAngle (fun v => f (N.vtxPt hP.1 v)) g j| ≤
        2 / (3 * √(s / 50)) * (64 * collarEta N o C s L₁ L₂ + collarEps s) := by
  unfold collarTrial collarRef
  set R := √(s / 50) with hRdef
  set Q := collarRow N hP.1 f o q L₁ L with hQdef
  set χ := collarChi N hP.1 o R with hχdef
  set η := collarEta N o C s L₁ L₂ with hηdef
  set ε := collarEps s with hεdef
  set G := ((L₂ - L₁ + N.deg o * L₂ : ℕ) : ℝ) * η with hGdef
  have hR0 : 0 < R := by linarith
  have hs3 : (1 : ℝ) ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hs3' : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hL₁₂ : L₁ ≤ L₂ := by
    have hu2 : 2 * (3 * R + 1) / 2 ≤ 2 * (3 * R + 1) / √3 :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hs3'.le
    have : (L₁ : ℝ) ≤ L₂ := by linarith
    exact_mod_cast this
  have hη0 : 0 ≤ η := collarEta_nonneg hP hV hU hs hsep hfar ho hq hC htail hL₁ hr₁ hL hLM hT hL₁₂
  have hε0 : 0 ≤ ε := by rw [hεdef, collarEps]; positivity
  have hG0 : 0 ≤ G / R := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hη0) hR0.le
  have hQτ : ∀ i, τ ≤ Real.sin (N.angle Q g i) := fun i =>
    sin_collarRow hP hV hU hs hsep hfar ho hq hτ hL hL₂R hLM hg hx i
  refine ⟨angle_sum (hτ0.trans_le (hQτ 0)), sum_chordAngle_of_flatSep hP hV hU hs hsep hfar ho hx hg rfl, ?_⟩
  have hχI : ∀ i, χ (N.faceVertex g i) ∈ Icc (0 : ℝ) 1 := fun i => collarWeight_mem_Icc _ _
  have hκ : ∀ i k, |χ (N.faceVertex g i) - χ (N.faceVertex g k)| ≤ 1 / R := fun i k =>
    abs_collarChi_sub_le hP o hR0 hg i k
  by_cases hcore : ∀ k, (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g k))).toReal ≤ 2 * R
  · -- a core face: `χ = 1` at every corner
    have h1 : ∀ k, χ (N.faceVertex g k) = 1 := fun k => collarWeight_eq_one hR0 (hcore k)
    have hθ : meanBlend N χ g = 1 := meanBlend_const h1
    have ht : N.angle (blendRow (DiscBound.qOut hP.1 f) Q χ) g j = N.angle Q g j := angle_blendRow_of_one h1 j
    have href : blendRef (chordAngle (fun v => f (N.vtxPt hP.1 v))) (N.angle Q) (meanBlend N χ) g j =
        N.angle Q g j := by
      simp only [blendRef, hθ]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [ht]
      exact (min_le_left _ _).trans (hQτ j)
    · rw [ht, href, sub_self, abs_zero]
      linarith
    · rw [hθ, h1 j, sub_self, abs_zero, zero_mul]
      have : 0 ≤ 2 / (3 * R) := by positivity
      exact mul_nonneg this (by linarith)
  · -- a band face: every corner beyond `2R − 1`
    push Not at hcore
    obtain ⟨k₀, hk₀⟩ := hcore
    have hgt : ∀ k, 2 * R - 1 < (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g k))).toReal := fun k => by
      have := abs_toReal_edist_sub_le_one hP o hg k₀ k
      rw [abs_le] at this
      linarith
    have h3 : (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a))).toReal ≤ 3 * R + 1 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    obtain ⟨P, j₀, ha, hPr, hface⟩ := exists_label_face hP hV hU hs hsep hfar ho hg (by linarith [hgt a]) h3
    have hl1 := coneR_le_level P
    have hl2 := level_le_coneR P
    have hP1 : L₁ + 1 ≤ P.2.1 + P.2.2 := by
      have : (L₁ : ℝ) < ((P.2.1 + P.2.2 : ℕ) : ℝ) := by linarith [hgt a]
      have := Nat.cast_lt.1 this
      omega
    have hP2 : P.2.1 + P.2.2 + 1 ≤ L₂ := by
      have hlv : ((P.2.1 + P.2.2 : ℕ) : ℝ) ≤ 2 * (3 * R + 1) / √3 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have : ((P.2.1 + P.2.2 + 1 : ℕ) : ℝ) ≤ L₂ := by
        rw [Nat.cast_add_one]
        linarith
      exact_mod_cast this
    obtain ⟨hη, hG⟩ := band_match hP hV hU hs hsep hfar ho hq hC htail hL₁ hr₁ hL hLM hT ha hP1 hP2 hface
    have hlo : ∀ k, ENNReal.ofReal (2 * R - 1) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g k)) :=
      fun k => by
        rw [← ofReal_toReal_edist hP]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hgt k])).2 (hgt k)
    have hqo := fun i => qOut_face hP hV hU hs hsep hfar ho hR hg hlo hx i
    have hsm : 2 * η + 1 / R * G ≤ (1 / 8) ^ 2 / 16 := by
      have e : 1 / R * G = G / R := by ring
      rw [e]
      norm_num
      linarith
    have hB := blendRef_face_bounds (q := DiscBound.qOut hP.1 f) (q' := Q) (χ := χ)
      (α := chordAngle (fun v => f (N.vtxPt hP.1 v))) (θbar := meanBlend N χ) (τ := 1 / 8) (by norm_num)
      (fun i => (hqo i).2) hη hG hχI hκ hsm (fun i => (hqo i).1) (meanBlend_mem_Icc hχI) j
    have hBR := blendRow_face_bounds (q := DiscBound.qOut hP.1 f) (q' := Q) (χ := χ) (τ := 1 / 8) (by norm_num)
      (fun i => (hqo i).2) hη hG hχI hκ hsm j
    refine ⟨?_, ?_, ?_⟩
    · refine (min_le_right _ _).trans ?_
      have := hBR.1
      linarith
    · have e : 4 / (1 / 8 : ℝ) * (2 * η + 1 / R * G) + (4 / (1 / 8) * (2 * η) + ε) + ε =
          32 * (2 * η + G / R) + (64 * η + ε) + ε := by ring
      rw [← e]
      exact hB.2.2
    · have hm := abs_meanBlend_sub_le hκ j
      have hd := hB.1
      calc _ ≤ 2 * (1 / R) / 3 * (4 / (1 / 8) * (2 * η) + ε) :=
            mul_le_mul hm hd (abs_nonneg _) (by positivity)
        _ = 2 / (3 * R) * (64 * η + ε) := by field_simp; ring

/-! ## The loads at a vertex -/

/-- **No load in the core or outside the collar**: the load vanishes at every vertex within `2R − 1` of `o`, where
`χ = 1` at every corner of every face at it, and at every vertex at least `3R + 1` from `o`, where `χ = 0` there. -/
theorem collarLoad_eq_zero (hP : N.IsPrimeSixNet) (f : N.FlatPt → ℂ) (o : Fin N.V) (q : ConeLabel → ℝ) (L₁ L : ℕ)
    {R : ℝ} (hR : 0 < R) {v : Fin N.V}
    (hv : (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v)).toReal ≤ 2 * R - 1 ∨
      3 * R + 1 ≤ (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v)).toReal) :
    collarLoad N hP.1 f o q L₁ L R v = 0 := by
  unfold collarLoad
  refine blendLoad_eq_zero fun g hg j hj => ?_
  have hd : ∀ k, |(edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g k))).toReal -
      (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v)).toReal| ≤ 1 := fun k => by
    rw [← hj]
    exact abs_toReal_edist_sub_le_one hP o hg k j
  rcases hv with hv | hv
  · have h1 : ∀ k, collarChi N hP.1 o R (N.faceVertex g k) = 1 := fun k => by
      have := hd k
      rw [abs_le] at this
      exact collarWeight_eq_one hR (by linarith)
    rw [meanBlend_const h1, ← hj, h1 j]
  · have h0 : ∀ k, collarChi N hP.1 o R (N.faceVertex g k) = 0 := fun k => by
      have := hd k
      rw [abs_le] at this
      exact collarWeight_eq_zero hR (by linarith)
    rw [meanBlend_const h0, ← hj, h0 j]

/-- **Defect = load near `o`**: at every vertex within `3R + 1` of `o`, `R = √(s/50)`, the references' corner sum minus
`2π` is the load, for every weight radius `R'` (`f`'s chord star and the inner row's star are `2π` there). -/
theorem collar_defect (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {q : ConeLabel → ℝ} (hq : IsCornerRow (N.deg o) q)
    {L₁ L₂ L : ℕ} (hL : L₂ + 1 < L) (hL₂R : 2 * (3 * √(s / 50) + 1) / √3 + 1 ≤ L₂)
    (hLM : 2 * (L : ℝ) ≤ 2 * (s / 50) - 162 + 1 + √3 / 3) (R' : ℝ) {v : Fin N.V}
    (hv : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)) :
    cornerStar N (collarRef N hP.1 f o q L₁ L R') v - 2 * π = collarLoad N hP.1 f o q L₁ L R' v := by
  have hβ := angleExcess_collarRow hP hV hU hs hsep hfar ho hq (L₁ := L₁) hL hL₂R hLM hv
  rw [angleExcess_eq_cornerStar, sub_eq_zero] at hβ
  unfold collarRef collarLoad
  exact refDefect_eq_blendLoad (chordStar_flat_of_flatSep hP hV hU hs hsep hfar ho hv) (Or.inr hβ)

/-- **The face sums near `o`**: on a face with a corner within `3R + 1` of `o`, the inner row's angles and `f`'s chord
angles each sum to `π`. -/
theorem collar_face_sums (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {q : ConeLabel → ℝ} (hq : IsCornerRow (N.deg o) q) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, τ ≤ Real.sin (labAngle q (coneFace (N.deg o) P j) i))
    {L₁ L₂ L : ℕ} (hL : L₂ + 1 < L) (hL₂R : 2 * (3 * √(s / 50) + 1) / √3 + 1 ≤ L₂)
    (hLM : 2 * (L : ℝ) ≤ 2 * (s / 50) - 162 + 1 + √3 / 3) {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces)
    {a : Fin 3}
    (hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)) :
    ∑ i, N.angle (collarRow N hP.1 f o q L₁ L) g i = π ∧ ∑ i, chordAngle (fun v => f (N.vtxPt hP.1 v)) g i = π :=
  ⟨angle_sum (hτ0.trans_le (sin_collarRow hP hV hU hs hsep hfar ho hq hτ hL hL₂R hLM hg hx 0)),
    sum_chordAngle_of_flatSep hP hV hU hs hsep hfar ho hx hg rfl⟩

/-- **The load's size** (the plan's `|B_i| ≤ (6/R) max|d_T|`): at every vertex `|B_v| ≤ (4/R)(64η + ε)`,
`R = √(s/50)`. Off `2R − 1 < r < 3R + 1` the load vanishes (`collarLoad_eq_zero`); there `v` has degree `6` and each
corner's term is at most `(2/(3R))(64η + ε)` (`collar_face`). -/
theorem abs_collarLoad_le (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) (hR : 338 ≤ √(s / 50)) {q : ConeLabel → ℝ} (hq : IsCornerRow (N.deg o) q)
    {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, τ ≤ Real.sin (labAngle q (coneFace (N.deg o) P j) i))
    {C r₁ : ℝ} (hC : 0 ≤ C)
    (htail : ∀ P : ConeLabel, 1 ≤ P.2.1 → r₁ ≤ coneR P → ∀ j : Fin 6,
      |cornerDev (N.deg o) q (coneNbr (N.deg o) j P) - cornerDev (N.deg o) q P| ≤
        C * Real.log (coneR P) ^ 3 / coneR P ^ 2)
    {L₁ L₂ L : ℕ} (hL₁ : 2 ≤ L₁) (hr₁ : r₁ ≤ √3 / 2 * L₁) (hL : L₂ + 1 < L)
    (hLM : 2 * (L : ℝ) ≤ 2 * (s / 50) - 162 + 1 + √3 / 3)
    (hT : 0 < (2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o - (L₂ : ℝ) ^ N.coneExp o / N.coneExp o -
      ((L₂ : ℝ) + 1) ^ (N.coneExp o - 1))
    (hL₁R : (L₁ : ℝ) ≤ 2 * √(s / 50) - 1) (hL₂R : 2 * (3 * √(s / 50) + 1) / √3 + 1 ≤ L₂)
    (hsmall : 2 * collarEta N o C s L₁ L₂ +
      ((L₂ - L₁ + N.deg o * L₂ : ℕ) : ℝ) * collarEta N o C s L₁ L₂ / √(s / 50) ≤ 1 / 1024) (v : Fin N.V) :
    |collarLoad N hP.1 f o q L₁ L (√(s / 50)) v| ≤
      4 / √(s / 50) * (64 * collarEta N o C s L₁ L₂ + collarEps s) := by
  have hR0 : 0 < √(s / 50) := by linarith
  have hs3 : (1 : ℝ) ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hs3' : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hL₁₂ : L₁ ≤ L₂ := by
    have hu2 : 2 * (3 * √(s / 50) + 1) / 2 ≤ 2 * (3 * √(s / 50) + 1) / √3 :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hs3'.le
    have : (L₁ : ℝ) ≤ L₂ := by linarith
    exact_mod_cast this
  have hη0 := collarEta_nonneg hP hV hU hs hsep hfar ho hq hC htail hL₁ hr₁ hL hLM hT hL₁₂
  have hε0 : 0 ≤ collarEps s := by unfold collarEps; positivity
  by_cases hv : (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v)).toReal ≤ 2 * √(s / 50) - 1 ∨
      3 * √(s / 50) + 1 ≤ (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v)).toReal
  · rw [collarLoad_eq_zero hP f o q L₁ L hR0 hv, abs_zero]
    positivity
  push Not at hv
  obtain ⟨hv1, hv2⟩ := hv
  have hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) ≤ ENNReal.ofReal (3 * √(s / 50) + 1) := by
    rw [← ofReal_toReal_edist hP]
    exact ENNReal.ofReal_le_ofReal hv2.le
  have hvo : v ≠ o := by
    rintro rfl
    rw [edist_self, ENNReal.toReal_zero] at hv1
    linarith
  have hdeg : N.deg v = 6 := by
    obtain ⟨hcone, -⟩ := outer_hyps_of_flatSep hP hV hU hs hsep hfar ho
    have hRR : √(s / 50) * √(s / 50) = s / 50 := Real.mul_self_sqrt (by linarith)
    refine hcone v hvo (hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).2 ?_))
    nlinarith
  have hB := abs_blendLoad_le (N := N) (α := chordAngle (fun v => f (N.vtxPt hP.1 v)))
    (β := N.angle (collarRow N hP.1 f o q L₁ L)) (θbar := meanBlend N (collarChi N hP.1 o (√(s / 50))))
    (χ := collarChi N hP.1 o (√(s / 50))) (v := v)
    (b := 2 / (3 * √(s / 50)) * (64 * collarEta N o C s L₁ L₂ + collarEps s)) fun g hg j hj => by
      have h := (collar_face hP hV hU hs hsep hfar ho hR hq hτ0 hτ hC htail hL₁ hr₁ hL hLM hT hL₁R hL₂R hsmall hg
        (a := j) (by rw [hj]; exact hx) j).2.2.2.2
      rw [hj] at h
      exact h
  rw [cornerStar_one (isTriSurface_of_isPrimeSixNet hP) v, hdeg] at hB
  unfold collarLoad
  calc _ ≤ _ := hB
    _ = _ := by push_cast; ring

/-! ## The zero sum and the path dual bound -/

/-- **The loads sum to zero** (fixed-base (23)): a face with `θ̄ ≠ 0` has a corner with `χ ≠ 0`, so within `3R` of
`o`, and its two face sums are `π`; at a vertex with `χ ≠ 0` both stars are `2π`. -/
theorem sum_collarLoad (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {q : ConeLabel → ℝ} (hq : IsCornerRow (N.deg o) q) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, τ ≤ Real.sin (labAngle q (coneFace (N.deg o) P j) i))
    {L₁ L₂ L : ℕ} (hL : L₂ + 1 < L) (hL₂R : 2 * (3 * √(s / 50) + 1) / √3 + 1 ≤ L₂)
    (hLM : 2 * (L : ℝ) ≤ 2 * (s / 50) - 162 + 1 + √3 / 3) :
    ∑ v, collarLoad N hP.1 f o q L₁ L (√(s / 50)) v = 0 := by
  have hR0 : 0 < √(s / 50) := Real.sqrt_pos.2 (by linarith)
  have hnear : ∀ x : Fin N.V, collarChi N hP.1 o (√(s / 50)) x ≠ 0 →
      edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal (3 * √(s / 50) + 1) := fun x hx => by
    have := lt_of_collarWeight_ne_zero hR0 hx
    rw [← ofReal_toReal_edist hP]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  unfold collarLoad
  refine sum_blendLoad (fun g hg => ?_) (fun v => ?_)
  · by_cases h0 : ∀ k, collarChi N hP.1 o (√(s / 50)) (N.faceVertex g k) = 0
    · exact Or.inl (meanBlend_const h0)
    · push Not at h0
      obtain ⟨k, hk⟩ := h0
      obtain ⟨h1, h2⟩ := collar_face_sums hP hV hU hs hsep hfar ho hq hτ0 hτ (L₁ := L₁) hL hL₂R hLM hg
        (hnear _ hk)
      exact Or.inr (h1.trans h2.symm)
  · by_cases h0 : collarChi N hP.1 o (√(s / 50)) v = 0
    · exact Or.inl h0
    · right
      have hv := hnear v h0
      have hβ := angleExcess_collarRow hP hV hU hs hsep hfar ho hq (L₁ := L₁) hL hL₂R hLM hv
      rw [angleExcess_eq_cornerStar, sub_eq_zero] at hβ
      exact hβ.trans (chordStar_flat_of_flatSep hP hV hU hs hsep hfar ho hv).symm

/-- **Paths to the apex**: a vertex at flat distance `r ∈ (0, 3R + 1]` from `o` is joined to `o` by a path of at most
`L₂` edges whose vertices before the last are distinct, consecutive vertices corners of a common face
(`exists_path_apex` from its label, whose level is at most `2r/√3`). -/
theorem exists_path_collar (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {L₂ : ℕ} (hL₂R : 2 * (3 * √(s / 50) + 1) / √3 + 1 ≤ L₂) {v : Fin N.V}
    (h0 : 0 < (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v)).toReal)
    (h3 : (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v)).toReal ≤ 3 * √(s / 50) + 1) :
    ∃ m ≤ L₂, ∃ w : ℕ → Fin N.V, w 0 = v ∧ w m = o ∧ (∀ i < m, ∀ j < m, w i = w j → i = j) ∧
      ∀ i < m, ∃ g ∈ N.faces, ∃ a b : Fin 3, N.faceVertex g a = w i ∧ N.faceVertex g b = w (i + 1) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨hcone, hret, -⟩ := outer_hyps_of_flatSep hP hV hU hs hsep hfar ho
  have hRR : √(s / 50) * √(s / 50) = s / 50 := Real.mul_self_sqrt (by linarith)
  have hR81 : 81 ≤ √(s / 50) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith)
  have hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal (3 * √(s / 50) + 2) := by
    rw [← ofReal_toReal_edist hP]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hr : 3 * √(s / 50) + 2 + 1 + √3 / 3 ≤ 2 * (s / 50) - 162 + 1 + √3 / 3 := by nlinarith
  obtain ⟨P, -, hP0, hPx, hPe⟩ := exists_coneLab_of_edist h hcone hret hr hx
  have hPr : coneR P = (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v)).toReal := by
    have hc0 : 0 ≤ coneR P := norm_nonneg _
    rw [hPe, ENNReal.toReal_ofReal hc0]
  have ha : 1 ≤ P.2.1 := by
    rcases hP0 with h00 | h1
    · exfalso
      have e : coneR P = 0 := by simp [coneR, h00, latPt]
      linarith
    · exact h1
  have hl := level_le_coneR P
  have hs3 : (1 : ℝ) ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hlv : ((P.2.1 + P.2.2 : ℕ) : ℝ) ≤ 2 * (3 * √(s / 50) + 1) / √3 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlev : P.2.1 + P.2.2 ≤ L₂ := by
    have : ((P.2.1 + P.2.2 : ℕ) : ℝ) ≤ L₂ := by linarith
    exact_mod_cast this
  have hl0 : (0 : ℝ) ≤ ((P.2.1 + P.2.2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlev2 : ((P.2.1 + P.2.2 : ℕ) : ℝ) ≤ 2 * coneR P := le_trans (le_mul_of_one_le_right hl0 hs3) hl
  have hM : 2 * ((P.2.1 + P.2.2 : ℕ) : ℝ) < 2 * (s / 50) - 162 + 1 + √3 / 3 := by
    nlinarith [hlev2, hPr, h3, hR81, hRR]
  obtain ⟨w, hw0, hwm, -, hinj, hadj⟩ := exists_path_apex h hcone hret ha hM
  exact ⟨P.2.1 + P.2.2, hlev, w, hw0.trans hPx, hwm, fun i hi j hj hij => hinj i (by omega) j (by omega) hij,
    fun i hi => hadj i (by omega)⟩

/-- **The path dual bound for the collar** (the plan's `|⟨B, φ⟩| ≤ ‖B‖₁ √(3(4R + 2)) √(energy φ)/τ`): for every row
with sine margin `τ'`, the load has dual size at most `√(3 L₂) Σ|B| / τ'` (`dualLe_rootPaths` with `n = L₂`, the zero
sum `sum_collarLoad`, and `exists_path_collar` on the load's support, `2R − 1 < r < 3R + 1`). -/
theorem dualLe_collarLoad (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {q : ConeLabel → ℝ} (hq : IsCornerRow (N.deg o) q) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, τ ≤ Real.sin (labAngle q (coneFace (N.deg o) P j) i))
    {L₁ L₂ L : ℕ} (hL : L₂ + 1 < L) (hL₂R : 2 * (3 * √(s / 50) + 1) / √3 + 1 ≤ L₂)
    (hLM : 2 * (L : ℝ) ≤ 2 * (s / 50) - 162 + 1 + √3 / 3) {q' : Fin N.V → ℝ} {free : Finset (Fin N.V)}
    {τ' : ℝ} (hτ' : 0 < τ') (hq' : N.SineMargin q' τ') :
    N.DualLe free q' (collarLoad N hP.1 f o q L₁ L (√(s / 50)))
      (√(3 * L₂) * (∑ v, |collarLoad N hP.1 f o q L₁ L (√(s / 50)) v|) / τ') := by
  have hR0 : 0 < √(s / 50) := Real.sqrt_pos.2 (by linarith)
  have hR81 : 81 ≤ √(s / 50) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith)
  refine dualLe_rootPaths hτ' hq' (sum_collarLoad hP hV hU hs hsep hfar ho hq hτ0 hτ hL hL₂R hLM) (o := o)
    (n := L₂) fun v hv => ?_
  have hsupp : 2 * √(s / 50) - 1 < (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v)).toReal ∧
      (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v)).toReal < 3 * √(s / 50) + 1 := by
    by_contra hc
    refine hv (collarLoad_eq_zero hP f o q L₁ L hR0 ?_)
    rcases not_and_or.1 hc with h | h
    · exact Or.inl (not_lt.1 h)
    · exact Or.inr (not_lt.1 h)
  exact exists_path_collar hP hV hU hs hsep hfar ho hL₂R (by linarith [hsupp.1]) hsupp.2.le

end

end FixedSep.Collar
