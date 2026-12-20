import FixedSep.NetTrialLong

/-!
# E4 packet 10: the margins

Part 10 of the E4-rest plan (`notes/e4-rest/PLAN.md` lines 97–100 and 181–189): (Mg), for packet 8a's trial `pieceTrial`
and packet 8b's `tubeTrial`. Every `μ ≤ 3/32` at most every cone row's sine margin is a sine margin of the trial; every
`γ ≤ 1/2` at most every cone row's gap bounds, by `π − γ`, the two angles opposite every edge at a vertex of degree six
other than `h₀` and the pins; and every pin's angles in the faces without `h₀` sum to a number in `[γ, π − γ]`. The
faces split three ways: a corner within `199` of `h₀` (the hub's (H1): sines, gap, pin sectors); a corner within
`3R + 1` of a cone point (`cone_assembly`'s sines; in the core the row's gap by `gap_core`, off the core the trial's
angles within `1/4` of `π/3` by `blendRow_face_bounds` against `qOut`); the rest (`qOut`'s angles within `√3/8` of `π/3`
by (U2), and for `tubeTrial` the deep band faces by Lemma P and the seam faces by `tube_net`'s sum). Off `h₀` and the
cones' cores, angles within `1/4` of `π/3` sum in pairs to at most `2π/3 + 1/2 ≤ π − 1/2`.

* `exists_face_rowAngle`, `rowAngle_starFace_congr`, `ne_hub_of_far`, `le_of_sum_map_le`: helpers;
* `qOut_face_bounds`: `qOut` on a face far from `h₀` and from every cone point;
* `coneTrial_ring`, `coneTrial_core_gap`: the cone trial beyond `2R − 2` of its cone point, and the gap in its core;
* `margins_of_pieces`: the margins of a row whose angles are the pieces';
* `margins_short`: for `pieceTrial`;
* `tube_deep_bounds`, `tubeTrial_rest`, `margins_long`: for `tubeTrial`.
-/

set_option autoImplicit false

namespace FixedSep.NetMargins

noncomputable section

open FixedSep Net Complex Set Fin.NatCast BlendLoad NetDiscs CornerRow ConeLab ConeAssembly HubNet FlatStars NetTrial
  NetTrialLong Seam LatChart LatDev LatBand ConeNet OuterFan Collar BulkSum ThinCyl FixedSep.SeamBand SeamLoad
open scoped Real

variable {N : Net}

/-! ## Helpers -/

/-- Corner `i` of the star face `starFace x m` is, for every row, the angle at some corner `j` of a face of `N` at
`x`. -/
theorem exists_face_rowAngle (hP : N.IsPrimeSixNet) (x : Fin N.V) (m : ℕ) (i : Fin 3) :
    ∃ g ∈ N.faces, (∃ a, N.faceVertex g a = x) ∧ ∃ j, ∀ q : Fin N.V → ℝ,
      rowAngle q (N.starFace x m) i = N.angle q g j := by
  obtain ⟨g, hg, r, hr⟩ := exists_face_starFace hP.1 ((isTriSurface_of_isPrimeSixNet hP).2.1 x) m
  refine ⟨g, hg, ⟨r, ?_⟩, i + r, fun q =>
    (TubeNet.rowAngle_rot (g := g) (F := N.starFace x m) (φ := id) (r := r) hr q i).symm⟩
  have h0 := hr 0
  rw [zero_add, corner_zero] at h0
  exact h0

/-- Two rows with the same angles on the faces at `x` have the same angles on the star faces of `x`. -/
theorem rowAngle_starFace_congr (hP : N.IsPrimeSixNet) {q q' : Fin N.V → ℝ} {x : Fin N.V}
    (h : ∀ g ∈ N.faces, (∃ a, N.faceVertex g a = x) → ∀ j, N.angle q g j = N.angle q' g j) (m : ℕ) (i : Fin 3) :
    rowAngle q (N.starFace x m) i = rowAngle q' (N.starFace x m) i := by
  obtain ⟨g, hg, hx, j, e⟩ := exists_face_rowAngle hP x m i
  rw [e q, e q']
  exact h g hg hx j

/-- More than `1` from `h₀`: neither `h₀` nor a pin. -/
theorem ne_hub_of_far (hP : N.IsPrimeSixNet) {h₀ x : Fin N.V} {r : ℝ} (hr : 1 < r)
    (hx : ENNReal.ofReal r ≤ edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 x)) : x ≠ h₀ ∧ N.adjB h₀ x = false := by
  refine ⟨fun e => ?_, ?_⟩
  · rw [e, edist_self, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hx
    linarith
  · cases hb : N.adjB h₀ x
    · rfl
    · have h1 := hx.trans (edist_pin_le hP hb)
      rw [ENNReal.ofReal_le_ofReal_iff zero_le_one] at h1
      linarith

/-- One term of a sum of nonnegative terms over a list is at most any bound on the sum. -/
theorem le_of_sum_map_le {ι : Type*} {l : List ι} {φ : ι → ℝ} {B : ℝ} (h0 : ∀ i, 0 ≤ φ i)
    (h : (l.map φ).sum ≤ B) {i : ι} (hi : i ∈ l) : φ i ≤ B :=
  (List.single_le_sum (fun y hy => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
    exact h0 k) _ (List.mem_map.2 ⟨i, hi, rfl⟩)).trans h

/-! ## `qOut` far from `h₀` and the cone points -/

/-- **`qOut` on a face far from `h₀` and the cones**: on a face of `N` with every corner at least `452 + √3` from every
cone point and at least `(134 + √3)/3` from `h₀`, with `C*` at least `ℓ ≥ 300 + 2√3/3`, `qOut`'s angles are within
`√3/8` of `π/3`, with sines at least `3√3/8`: (U2) at chart radius `131/3` (`exists_bulk_radius`, as `face_sum_le`
uses it) bounds `qOut`'s change along each edge by `3/64`, and `face_margin_persist` from the flat row. -/
theorem qOut_face_bounds (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ}
    (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s) (hs : 4 ≤ s) {ℓ : ℝ}
    (hℓ : 300 + 2 * √3 / 3 ≤ ℓ) (hmin : ∀ x k t, ShortClosing hP x k t → ℓ ≤ ‖latZ t‖)
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces)
    (hc : ∀ o, N.deg o ≠ 6 → ∀ a,
      ENNReal.ofReal (452 + √3) ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)))
    (hh : ∀ a, ENNReal.ofReal ((134 + √3) / 3) ≤ edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)))
    (j : Fin 3) :
    3 * √3 / 8 ≤ Real.sin (N.angle (DiscBound.qOut hP.1 f) g j) ∧
      |N.angle (DiscBound.qOut hP.1 f) g j - π / 3| ≤ √3 / 8 := by
  have hN := hP.1
  have h3 : (0 : ℝ) < √3 := by positivity
  have harc : ∀ j : Fin 3,
      (N.faceVertex g (j + 1), N.faceVertex g (j + 2)) ∈ N.linkArcs (N.faceVertex g j) := by
    obtain ⟨a, b, c⟩ := g
    obtain ⟨h0, h1, h2⟩ := face_arcs hN hg
    intro j
    fin_cases j
    exacts [h0, h1, h2]
  -- (U2) on the edge from corner `j` to corner `j + 1`, at chart radius `131/3`
  have hU2 : ∀ j, |DiscBound.qOut hP.1 f (N.faceVertex g (j + 1)) - DiscBound.qOut hP.1 f (N.faceVertex g j)| ≤
      3 / 64 := by
    intro j
    obtain ⟨ρ, hρ, hcone, hemb, -⟩ := exists_bulk_radius hP hsep hs hℓ hmin (x := N.faceVertex g j) le_rfl
      (fun c hc' => by rw [edist_comm]; exact hc c hc' j)
    have hle : (134 + √3) / 3 ≤ ρ + 1 + √3 / 3 := by linarith
    have h6 : N.deg (N.faceVertex g j) = 6 :=
      hcone _ (by rw [edist_self]; exact ENNReal.ofReal_pos.2 (by linarith))
    have h := DiscBound.abs_qOut_sub_le hU h6 (R := (134 + √3) / 3)
      (fun v hv => hcone v (hv.trans_le (ENNReal.ofReal_le_ofReal hle)))
      ((hemb 0).mono (Metric.ball_subset_ball hle)) (by rw [edist_comm]; exact hh j) (ρ := 131 / 3)
      (by norm_num) (le_of_eq (by ring)) (harc j)
    calc _ ≤ 2 / (131 / 3 - 1) := h
      _ = 3 / 64 := by norm_num
  have hB : ∀ j k : Fin 3,
      |DiscBound.qOut hP.1 f (N.faceVertex g j) - DiscBound.qOut hP.1 f (N.faceVertex g k)| ≤ 3 / 64 := by
    have h0 : |DiscBound.qOut hP.1 f (N.faceVertex g 1) - DiscBound.qOut hP.1 f (N.faceVertex g 0)| ≤ 3 / 64 := by
      simpa using hU2 0
    have h1 : |DiscBound.qOut hP.1 f (N.faceVertex g 2) - DiscBound.qOut hP.1 f (N.faceVertex g 1)| ≤ 3 / 64 := by
      simpa using hU2 1
    have h2 : |DiscBound.qOut hP.1 f (N.faceVertex g 0) - DiscBound.qOut hP.1 f (N.faceVertex g 2)| ≤ 3 / 64 := by
      simpa using hU2 2
    have h3' : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    intro j k
    rcases h3' j with rfl | rfl | rfl <;> rcases h3' k with rfl | rfl | rfl
    all_goals first
      | (rw [sub_self, abs_zero]; norm_num)
      | exact h0
      | exact h1
      | exact h2
      | (rw [abs_sub_comm]; first | exact h0 | exact h1 | exact h2)
  -- from the flat row, `q = 0`
  have hτ : (0 : ℝ) < √3 / 2 := by positivity
  have hf0 : ∀ j, √3 / 2 ≤ Real.sin (N.angle 0 g j) := fun j => (sin_angle_zero g j).ge
  have hBτ : (3 / 64 : ℝ) ≤ (√3 / 2) ^ 2 / 16 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨hsin, hang⟩ := face_margin_persist (N := N) (q := 0) (φ := DiscBound.qOut hP.1 f) (f := g) (s := 1) hτ
    hf0 hB hBτ ⟨zero_le_one, le_rfl⟩
  simp only [zero_add, one_smul] at hsin hang
  have hj := hang j
  rw [angle_zero] at hj
  have e : 4 / (√3 / 2) * 1 * (3 / 64) = √3 / 8 := by
    have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [mul_one, div_div_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff h3.ne' (by norm_num)]
    linarith
  exact ⟨by linarith [hsin j], hj.trans e.le⟩

/-! ## The cone trial off its core, and its core's gap -/

/-- **The cone trial beyond `2R − 2`**: on a face of `N` with a corner within `3R + 1` of the cone point `o` and every
corner at least `2R − 2` from it, `R = √(s/50)`, `s = 50 w²⁴`, the trial's angles are within `1/4` of `π/3`: the face is
a band face of the collar (`band_match`), `qOut`'s angles are within `√3/8` of `π/3` (`qOut_face_bounds`) and the blend
moves them by at most `(4/τ)(1/1024)`, `τ = 3√3/8` (`blendRow_face_bounds` with `cone_bounds`' smallness). -/
theorem coneTrial_ring (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {q : ConeLabel → ℝ} (hq : IsCornerRow (N.deg o) q) {C r₁ : ℝ} (hC : 0 ≤ C)
    (htail : ∀ P : ConeLabel, 1 ≤ P.2.1 → r₁ ≤ coneR P → ∀ j : Fin 6,
      |cornerDev (N.deg o) q (coneNbr (N.deg o) j P) - cornerDev (N.deg o) q P| ≤
        C * Real.log (coneR P) ^ 3 / coneR P ^ 2)
    {w : ℝ} (hs : s = 50 * w ^ 24) (hw : 2 ≤ w) (hwr : 2 * r₁ ≤ w) (hwC : 32768 * (2304 * C + 36) ≤ w)
    {ℓ : ℝ} (hℓ : 300 + 2 * √3 / 3 ≤ ℓ) (hmin : ∀ x k t, ShortClosing hP x k t → ℓ ≤ ‖latZ t‖)
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) {a : Fin 3}
    (ha : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1))
    (hlo : ∀ k, ENNReal.ofReal (2 * √(s / 50) - 2) ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g k)))
    (j : Fin 3) :
    |N.angle (coneTrial N hP.1 f o q s) g j - π / 3| ≤ 1 / 4 := by
  obtain ⟨hRw, hR, hsb, hε⟩ := cone_scale hs hw
  obtain ⟨hR4, -, hs2, hs8⟩ := net_scale hs hw
  have hR0 : 0 < √(s / 50) := by linarith
  have hs3 : (17 / 10 : ℝ) ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hs3' : √3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hd45 : N.deg o = 4 ∨ N.deg o = 5 := by
    rcases deg_mem hP hV o with h | h | h
    exacts [Or.inl h, Or.inr h, absurd h ho]
  have hd5 : N.deg o ≤ 5 := by rcases hd45 with h | h <;> omega
  obtain ⟨hL₁, hRL₁, hL₁R, hL₁₂, hL₂R, hL₂5, hLM⟩ := cone_levels hsb hR
  have hL₁lt : (⌈√(s / 50)⌉₊ : ℝ) < √(s / 50) + 1 := Nat.ceil_lt_add_one hR0.le
  -- the corners: beyond `2R − 2` and within `3R + 2` of `o`; so far from the other cone points and from `h₀`
  have hgt : ∀ k, 2 * √(s / 50) - 2 ≤ (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g k))).toReal := by
    intro k
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_toReal_edist hP]
    exact hlo k
  have h3 : (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a))).toReal ≤ 3 * √(s / 50) + 1 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have hnear : ∀ k, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g k)) ≤
      ENNReal.ofReal (3 * √(s / 50) + 2) :=
    corner_near hP hg (r := 3 * √(s / 50) + 1) (by linarith) (by linarith) ha
  have hqo : ∀ i, 3 * √3 / 8 ≤ Real.sin (N.angle (DiscBound.qOut hP.1 f) g i) ∧
      |N.angle (DiscBound.qOut hP.1 f) g i - π / 3| ≤ √3 / 8 := by
    refine qOut_face_bounds hP hU hsep (by linarith) hℓ hmin hg (fun c hc k => ?_) (fun k => ?_)
    · rw [edist_comm]
      exact le_edist_cone hP hsep ho (r := 3 * √(s / 50) + 2) (d := 452 + √3) (by linarith) (by linarith)
        (by linarith) (hnear k) ((ENNReal.ofReal_le_ofReal (by linarith)).trans (hlo k)) hc
    · by_contra hlt
      rw [not_le] at hlt
      have := cone_far_of_hub hP hfar (r := (134 + √3) / 3) (by linarith) (by linarith) hlt.le ho
      exact absurd (hnear k) (not_le.2 this)
  -- the levels, as in `cone_assembly`
  unfold coneTrial collarTrial
  generalize ⌈√(s / 50)⌉₊ = L₁ at hL₁ hRL₁ hL₁R hL₁₂ hL₁lt ⊢
  generalize ⌊8 * √(s / 50) / √3⌋₊ = L₂ at hL₁₂ hL₂R hL₂5 hLM ⊢
  have hL : L₂ + 1 < L₂ + 2 := by omega
  have hL₂1 : 1 ≤ L₂ := by
    have : (1 : ℝ) ≤ L₂ := by
      have : 0 ≤ 2 * (3 * √(s / 50) + 1) / √3 := by positivity
      linarith
    exact_mod_cast this
  have hη := matchEta_cone_le hd45 hC hw (L₁ := L₁) (L₂ := L₂) (by rw [← hRw]; exact hRL₁) hL₂1
    (by rw [← hRw]; exact hL₂5)
  have e162 : 2 * (s / 50) - 162 = 2 * w ^ 24 - 162 := by rw [hs]; ring
  have hT : 0 < (2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o - (L₂ : ℝ) ^ N.coneExp o / N.coneExp o -
      ((L₂ : ℝ) + 1) ^ (N.coneExp o - 1) := by
    unfold Net.coneExp
    rw [e162]
    exact hη.1
  have hη0 : 0 ≤ collarEta N o C s L₁ L₂ := by unfold collarEta Net.coneExp; rw [e162]; exact hη.2.1
  have hηle : collarEta N o C s L₁ L₂ ≤ (2304 * C + 36) / w ^ 21 := by
    unfold collarEta Net.coneExp; rw [e162]; exact hη.2.2
  obtain ⟨hr₁, hsmall, -⟩ := cone_bounds hd5 hs hw hwr hwC hRL₁ hL₂5 hη0 hηle hε
  -- the face is face `j₀` at a label `P` of corner `a`, between levels `L₁ + 1` and `L₂ − 1`
  obtain ⟨P, j₀, hPa, hPr, hface⟩ := exists_label_face hP hV hU hsb hsep hfar ho hg (by linarith [hgt a]) h3
  have hl1 := coneR_le_level P
  have hl2 := level_le_coneR P
  have hP1 : L₁ + 1 ≤ P.2.1 + P.2.2 := by
    have : (L₁ : ℝ) < ((P.2.1 + P.2.2 : ℕ) : ℝ) := by linarith [hgt a]
    have := Nat.cast_lt.1 this
    omega
  have hP2 : P.2.1 + P.2.2 + 1 ≤ L₂ := by
    have hlv : ((P.2.1 + P.2.2 : ℕ) : ℝ) ≤ 2 * (3 * √(s / 50) + 1) / √3 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have : ((P.2.1 + P.2.2 + 1 : ℕ) : ℝ) ≤ L₂ := by
      rw [Nat.cast_add_one]
      linarith
    exact_mod_cast this
  obtain ⟨hη', hG⟩ := band_match hP hV hU hsb hsep hfar ho hq hC htail hL₁ hr₁ hL hLM hT hPa hP1 hP2 hface
  -- the blend against `qOut`
  have hχI : ∀ i, collarChi N hP.1 o (√(s / 50)) (N.faceVertex g i) ∈ Icc (0 : ℝ) 1 := fun i =>
    collarWeight_mem_Icc _ _
  have hκ : ∀ i k, |collarChi N hP.1 o (√(s / 50)) (N.faceVertex g i) -
      collarChi N hP.1 o (√(s / 50)) (N.faceVertex g k)| ≤ 1 / √(s / 50) := fun i k =>
    abs_collarChi_sub_le hP o hR0 hg i k
  have e2 : 1 / √(s / 50) * (((L₂ - L₁ + N.deg o * L₂ : ℕ) : ℝ) * collarEta N o C s L₁ L₂) =
      ((L₂ - L₁ + N.deg o * L₂ : ℕ) : ℝ) * collarEta N o C s L₁ L₂ / √(s / 50) := by ring
  have hX : 2 * collarEta N o C s L₁ L₂ +
      1 / √(s / 50) * (((L₂ - L₁ + N.deg o * L₂ : ℕ) : ℝ) * collarEta N o C s L₁ L₂) ≤ 1 / 1024 := by
    rw [e2]
    exact hsmall
  have hX0 : 0 ≤ 2 * collarEta N o C s L₁ L₂ +
      1 / √(s / 50) * (((L₂ - L₁ + N.deg o * L₂ : ℕ) : ℝ) * collarEta N o C s L₁ L₂) :=
    add_nonneg (by linarith) (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hη0))
  have hsm : 2 * collarEta N o C s L₁ L₂ +
      1 / √(s / 50) * (((L₂ - L₁ + N.deg o * L₂ : ℕ) : ℝ) * collarEta N o C s L₁ L₂) ≤ (3 * √3 / 8) ^ 2 / 16 := by
    have e : (3 * √3 / 8) ^ 2 / 16 = 27 / 1024 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [e]
    linarith
  have hBR := blendRow_face_bounds (q := DiscBound.qOut hP.1 f) (q' := collarRow N hP.1 f o q L₁ (L₂ + 2))
    (χ := collarChi N hP.1 o (√(s / 50))) (τ := 3 * √3 / 8) (η := 2 * collarEta N o C s L₁ L₂)
    (G := ((L₂ - L₁ + N.deg o * L₂ : ℕ) : ℝ) * collarEta N o C s L₁ L₂) (κ := 1 / √(s / 50)) (by positivity)
    (fun i => (hqo i).1) hη' hG hχI hκ hsm j
  have h47 : 4 / (3 * √3 / 8) ≤ 7 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hd : |N.angle (blendRow (DiscBound.qOut hP.1 f) (collarRow N hP.1 f o q L₁ (L₂ + 2))
      (collarChi N hP.1 o (√(s / 50)))) g j - N.angle (DiscBound.qOut hP.1 f) g j| ≤ 7 / 1024 :=
    hBR.2.trans ((mul_le_mul h47 hX hX0 (by norm_num)).trans (by norm_num))
  have htri := abs_sub_le (N.angle (blendRow (DiscBound.qOut hP.1 f) (collarRow N hP.1 f o q L₁ (L₂ + 2))
      (collarChi N hP.1 o (√(s / 50)))) g j) (N.angle (DiscBound.qOut hP.1 f) g j) (π / 3)
  linarith [(hqo j).2]

/-- **The gap in the cone's core**: at a vertex `x ≠ o` within `2R − 1` of the cone point `o`, the trial's two angles
opposite each edge at `x` sum to at most `π − γ`, `γ` the row's gap: `gap_core` for the collar's inner row, which the
trial equals at every corner within `2R` of `o` (`collarWeight_eq_one`). -/
theorem coneTrial_core_gap (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s) (hR : 338 ≤ √(s / 50))
    (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {q : ConeLabel → ℝ} (hq : IsCornerRow (N.deg o) q) {γ : ℝ}
    (hγ : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j : Fin 6,
      labAngle q (coneFace (N.deg o) P j) 2 + labAngle q (coneFace (N.deg o) P (j + 5)) 1 ≤ π - γ)
    {x : Fin N.V} (hxo : x ≠ o)
    (hx : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal (2 * √(s / 50) - 1)) (m : ℕ) :
    rowAngle (coneTrial N hP.1 f o q s) (N.starFace x m) 2 +
      rowAngle (coneTrial N hP.1 f o q s) (N.starFace x (m + 5)) 1 ≤ π - γ := by
  have hT := isTriSurface_of_isPrimeSixNet hP
  have hR0 : 0 < √(s / 50) := by linarith
  have hRR : √(s / 50) * √(s / 50) = s / 50 := Real.mul_self_sqrt (by linarith)
  have hs3 : (1 : ℝ) ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  obtain ⟨hcone, hret, -⟩ := outer_hyps_of_flatSep hP hV hU hs hsep hfar ho
  obtain ⟨-, -, -, -, hL₂R, -, hLM⟩ := cone_levels hs hR
  -- `x` is the label of a point `P` off the apex, of level at most `L₂ − 1`
  have hx2 : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) < ENNReal.ofReal (2 * √(s / 50)) :=
    hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  obtain ⟨P, -, hP0, hPx, hPr⟩ := exists_coneLab_of_edist hT hcone hret (r := 2 * √(s / 50)) (by nlinarith) hx2
  have hP1 : 1 ≤ P.2.1 := by
    rcases hP0 with h00 | h1
    · have e : P = (P.1, 0, 0) := Prod.ext rfl h00
      rw [e, coneLab_apex] at hPx
      exact absurd hPx.symm hxo
    · exact h1
  have hc1 : coneR P ≤ 2 * √(s / 50) - 1 := by
    rw [hPr] at hx
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 hx
  have hPL : P.2.1 + P.2.2 + 1 < ⌊8 * √(s / 50) / √3⌋₊ + 2 := by
    have hlv : ((P.2.1 + P.2.2 : ℕ) : ℝ) ≤ 2 * (3 * √(s / 50) + 1) / √3 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [level_le_coneR P]
    have : ((P.2.1 + P.2.2 : ℕ) : ℝ) < (⌊8 * √(s / 50) / √3⌋₊ : ℝ) := by linarith
    have := Nat.cast_lt.1 this
    omega
  have hLM' : ((⌊8 * √(s / 50) / √3⌋₊ + 2 : ℕ) : ℝ) ≤ 2 * (s / 50) - 162 + 1 + √3 / 3 := by
    have := Nat.cast_nonneg (α := ℝ) (⌊8 * √(s / 50) / √3⌋₊ + 2)
    linarith
  -- `gap_core` for the inner row
  have hgap := gap_core hT hcone hret
    (q := fun y => q y + collarConst N o (DiscBound.qOut hP.1 f) q ⌈√(s / 50)⌉₊) (g := γ)
    (fun P' hP' j => by simp only [labAngle_add_const]; exact hγ P' hP' j)
    (Q := collarRow N hP.1 f o q ⌈√(s / 50)⌉₊ (⌊8 * √(s / 50) / √3⌋₊ + 2))
    (fun P' hP' hP'L => coneRow_coneLab hT hcone hret (hq.add_const _) hLM hP' hP'L) hLM' hP1 hPL m
  rw [hPx] at hgap
  -- the trial is the inner row at the star faces' corners, all within `2R` of `o`
  have hstar : ∀ (m' : ℕ) (i : Fin 3), coneTrial N hP.1 f o q s (corner (N.starFace x m') i) =
      collarRow N hP.1 f o q ⌈√(s / 50)⌉₊ (⌊8 * √(s / 50) / √3⌋₊ + 2) (corner (N.starFace x m') i) := by
    intro m' i
    obtain ⟨g, hg, r, hr⟩ := exists_face_starFace hP.1 (hT.2.1 x) m'
    have hgx : N.faceVertex g r = x := by
      have h0 := hr 0
      rw [zero_add, corner_zero] at h0
      exact h0
    rw [← hr i]
    have hd : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g (i + r))) ≤ ENNReal.ofReal (2 * √(s / 50)) :=
      corner_near hP hg (r := 2 * √(s / 50) - 1) (by linarith) (by linarith) (a := r) (by rw [hgx]; exact hx)
        (i + r)
    have hd' : (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g (i + r)))).toReal ≤ 2 * √(s / 50) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    have h1 : collarChi N hP.1 o (√(s / 50)) (N.faceVertex g (i + r)) = 1 := collarWeight_eq_one hR0 hd'
    simp only [coneTrial, collarTrial, blendRow, h1]
    ring
  rw [rowAngle_congr (hstar m) 2, rowAngle_congr (hstar (m + 5)) 1]
  exact hgap

/-! ## The margins from the pieces -/

/-- **The margins from the pieces**: a row `q` whose angles are the cone trial's on every face with a corner within
`3R + 1` of a cone point, the hub trial's on every face with a corner within `199` of `h₀`, and on the other faces
(every corner at least `(134 + √3)/3` from `h₀` and farther than `3R + 1` from every cone point) within `1/4` of `π/3`
with sines at least `9√3/32`, has sine margin `μ`, for every `μ ≤ 3/32` at most every cone row's margin; the two
angles opposite every edge at a vertex of degree six other than `h₀` and the pins sum to at most `π − γ`, for every
`γ ≤ 1/2` at most every cone row's gap; and every pin's angles in the faces without `h₀` sum to a number in
`[γ, π − γ]`. -/
theorem margins_of_pieces (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {ℓ : ℝ} (hℓ : 300 + 2 * √3 / 3 ≤ ℓ) (hmin : ∀ x k t, ShortClosing hP x k t → ℓ ≤ ‖latZ t‖)
    {μ γ : ℝ} (hμ : ∀ o, N.deg o ≠ 6 → μ ≤ τ (N.deg o)) (hμ3 : μ ≤ 3 / 32)
    (hγ : ∀ o, N.deg o ≠ 6 → ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j : Fin 6,
      labAngle (qr (N.deg o)) (coneFace (N.deg o) P j) 2 +
        labAngle (qr (N.deg o)) (coneFace (N.deg o) P (j + 5)) 1 ≤ π - γ)
    (hγ2 : γ ≤ 1 / 2) {q : Fin N.V → ℝ}
    (hc : ∀ o, N.deg o ≠ 6 → ∀ g ∈ N.faces,
      (∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)) →
      ∀ j, N.angle q g j = N.angle (coneTrial N hP.1 f o (qr (N.deg o)) s) g j)
    (hh : ∀ g ∈ N.faces, (∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal 199) →
      ∀ j, N.angle q g j = N.angle (hubTrial N hP.1 f h₀) g j)
    (hr : ∀ g ∈ N.faces,
      (∀ a, ENNReal.ofReal ((134 + √3) / 3) ≤ edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a))) →
      (∀ o, N.deg o ≠ 6 → ∀ a,
        ENNReal.ofReal (3 * √(s / 50) + 1) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a))) →
      ∀ j, 9 * √3 / 32 ≤ Real.sin (N.angle q g j) ∧ |N.angle q g j - π / 3| ≤ 1 / 4) :
    N.SineMargin q μ ∧
      (∀ x, x ≠ h₀ → N.adjB h₀ x = false → N.deg x = 6 → ∀ m : ℕ,
        rowAngle q (N.starFace x m) 2 + rowAngle q (N.starFace x (m + 5)) 1 ≤ π - γ) ∧
      ∀ p, N.adjB h₀ p = true →
        γ ≤ cornerStar N (fun g j => if ∃ a, N.faceVertex g a = h₀ then 0 else N.angle q g j) p ∧
          cornerStar N (fun g j => if ∃ a, N.faceVertex g a = h₀ then 0 else N.angle q g j) p ≤ π - γ := by
  obtain ⟨hR, hs', -, -⟩ := net_scale hs hw
  have hs3 : (1 : ℝ) ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hs3' : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨hub1, -, hub3, hub4, -, -, -⟩ := hub_assembly hP hU hs' hsep hfar
  refine ⟨?_, ?_, ?_⟩
  · -- the sine margin: the hub's (H1), `cone_assembly`'s sines, the rest's
    intro g hg j
    by_cases hA : ∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal 199
    · rw [hh g hg hA j]
      linarith [hub1 g hg hA j]
    by_cases hB : ∃ o, N.deg o ≠ 6 ∧
        ∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)
    · obtain ⟨o, ho, hB⟩ := hB
      obtain ⟨hq, hτ0, hτ, hC, htail, hwr, hwC⟩ := hrows o ho
      rw [hc o ho g hg hB j]
      exact (le_min (hμ o ho) hμ3).trans
        (((cone_assembly hP hV hU hsep hfar ho hq hτ0 hτ hC htail hs hw hwr hwC).2.2.1 g hg hB).2 j)
    push Not at hA hB
    have := (hr g hg (fun a => (ENNReal.ofReal_le_ofReal (by linarith)).trans (hA a).le) hB j).1
    linarith
  · -- the gap: the hub's (H1), the cone cores' `gap_core`, the rest's angles within `1/4` of `π/3`
    intro x hx0 hxp hx6 m
    by_cases hA : edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal 199
    · have hhx : ∀ g ∈ N.faces, (∃ a, N.faceVertex g a = x) → ∀ j,
          N.angle q g j = N.angle (hubTrial N hP.1 f h₀) g j := fun g hg ⟨a, ha⟩ =>
        hh g hg ⟨a, by rw [ha]; exact hA⟩
      rw [rowAngle_starFace_congr hP hhx m 2, rowAngle_starFace_congr hP hhx (m + 5) 1]
      exact (hub3 x hA hx0 hxp m).trans (by linarith)
    by_cases hB : ∃ o, N.deg o ≠ 6 ∧
        edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal (2 * √(s / 50) - 1)
    · obtain ⟨o, ho, hox⟩ := hB
      have hcx : ∀ g ∈ N.faces, (∃ a, N.faceVertex g a = x) → ∀ j,
          N.angle q g j = N.angle (coneTrial N hP.1 f o (qr (N.deg o)) s) g j := fun g hg ⟨a, ha⟩ =>
        hc o ho g hg ⟨a, by rw [ha]; exact hox.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
      rw [rowAngle_starFace_congr hP hcx m 2, rowAngle_starFace_congr hP hcx (m + 5) 1]
      exact coneTrial_core_gap hP hV hU hs' (by linarith) hsep hfar ho (hrows o ho).1 (hγ o ho)
        (by rintro rfl; exact ho hx6) hox m
    push Not at hA hB
    have hbd : ∀ g ∈ N.faces, (∃ a, N.faceVertex g a = x) → ∀ j, |N.angle q g j - π / 3| ≤ 1 / 4 := by
      rintro g hg ⟨a, hax⟩ j
      have hhub : ∀ b, ENNReal.ofReal ((134 + √3) / 3) ≤
          edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g b)) := fun b =>
        (ENNReal.ofReal_le_ofReal (by linarith)).trans (corner_far hP hg (r := 198) (by norm_num) (a := a)
          (by rw [hax, show (198 : ℝ) + 1 = 199 by norm_num]; exact hA.le) b)
      by_cases hC : ∃ o, N.deg o ≠ 6 ∧
          ∃ b, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g b)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)
      · obtain ⟨o, ho, b, hb⟩ := hC
        obtain ⟨hq, -, -, hC0, htail, hwr, hwC⟩ := hrows o ho
        rw [hc o ho g hg ⟨b, hb⟩ j]
        exact coneTrial_ring hP hV hU hsep hfar ho hq hC0 htail hs hw hwr hwC hℓ hmin hg hb
          (corner_far hP hg (r := 2 * √(s / 50) - 2) (by linarith) (a := a)
            (by rw [hax, show 2 * √(s / 50) - 2 + 1 = 2 * √(s / 50) - 1 by ring]; exact (hB o ho).le)) j
      · push Not at hC
        exact (hr g hg hhub hC j).2
    obtain ⟨g₁, hg₁, hx₁, j₁, e₁⟩ := exists_face_rowAngle hP x m 2
    obtain ⟨g₂, hg₂, hx₂, j₂, e₂⟩ := exists_face_rowAngle hP x (m + 5) 1
    rw [e₁ q, e₂ q]
    have b₁ := abs_le.1 (hbd g₁ hg₁ hx₁ j₁)
    have b₂ := abs_le.1 (hbd g₂ hg₂ hx₂ j₂)
    linarith [Real.pi_gt_three]
  · -- the pin sectors: the hub's (H1)
    intro p hp
    have e : cornerStar N (fun g j => if ∃ a, N.faceVertex g a = h₀ then 0 else N.angle q g j) p =
        cornerStar N (fun g j => if ∃ a, N.faceVertex g a = h₀ then 0 else N.angle (hubTrial N hP.1 f h₀) g j) p :=
      cornerStar_congr fun g hg j hj => by
        rw [hh g hg ⟨j, by rw [hj]; exact (edist_pin_le hP hp).trans (ENNReal.ofReal_le_ofReal (by norm_num))⟩ j]
    rw [e]
    have h4 := abs_le.1 (hub4 p hp)
    constructor <;> linarith [Real.pi_gt_three]

/-! ## The short case -/

/-- **(Mg) for `pieceTrial`** (`C*` not long, `ℓ` a lower bound for every short closing): the sine margin, the gap and
the pin sectors. -/
theorem margins_short (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {ℓ : ℝ} (hℓ : 300 + 2 * √3 / 3 ≤ ℓ) (hmin : ∀ x k t, ShortClosing hP x k t → ℓ ≤ ‖latZ t‖)
    {μ γ : ℝ} (hμ : ∀ o, N.deg o ≠ 6 → μ ≤ τ (N.deg o)) (hμ3 : μ ≤ 3 / 32)
    (hγ : ∀ o, N.deg o ≠ 6 → ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j : Fin 6,
      labAngle (qr (N.deg o)) (coneFace (N.deg o) P j) 2 +
        labAngle (qr (N.deg o)) (coneFace (N.deg o) P (j + 5)) 1 ≤ π - γ)
    (hγ2 : γ ≤ 1 / 2) :
    N.SineMargin (pieceTrial N hP.1 f h₀ qr s) μ ∧
      (∀ x, x ≠ h₀ → N.adjB h₀ x = false → N.deg x = 6 → ∀ m : ℕ,
        rowAngle (pieceTrial N hP.1 f h₀ qr s) (N.starFace x m) 2 +
          rowAngle (pieceTrial N hP.1 f h₀ qr s) (N.starFace x (m + 5)) 1 ≤ π - γ) ∧
      ∀ p, N.adjB h₀ p = true →
        γ ≤ cornerStar N (fun g j => if ∃ a, N.faceVertex g a = h₀ then 0
          else N.angle (pieceTrial N hP.1 f h₀ qr s) g j) p ∧
        cornerStar N (fun g j => if ∃ a, N.faceVertex g a = h₀ then 0
          else N.angle (pieceTrial N hP.1 f h₀ qr s) g j) p ≤ π - γ := by
  obtain ⟨hc, hh, hrest⟩ := net_pieces_short hP hV hU hsep hfar hrows hs hw
  obtain ⟨hR, hs', -, -⟩ := net_scale hs hw
  have hs3 : (1 : ℝ) ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hs3' : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine margins_of_pieces hP hV hU hsep hfar hrows hs hw hℓ hmin hμ hμ3 hγ hγ2
    (fun o ho g hg ha j => (hc o ho g hg ha j).1) (fun g hg ha j => (hh g hg ha j).1)
    fun g hg hhub hcone j => ?_
  rw [(hrest g hg (fun a => ne_hub_of_far hP (by linarith) (hhub a)) hcone j).1]
  have hq := qOut_face_bounds hP hU hsep (by linarith) hℓ hmin hg
    (fun o ho a => (ENNReal.ofReal_le_ofReal (by linarith)).trans (hcone o ho a).le) hhub j
  exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

/-! ## The long case -/

section Long

variable {hP : N.IsPrimeSixNet} {f : N.FlatPt → ℂ} {h₀ : Fin N.V} {s : ℝ} {t : TubeData N}

/-- **The deep band faces** (Lemma P): the chord angles of `devX A B` on a lattice face are within `1/5` of `π/3`, with
sines at least `3√3/8`, since `κ = 2π/ℓ ≤ 1/16`. -/
theorem tube_deep_bounds (ht : IsTube hP f h₀ s t) {F : LatFace} (hF : IsLatFace F) (j : Fin 3) :
    3 * √3 / 8 ≤ Real.sin (chordAngle (devX t.A t.B) F j) ∧ |chordAngle (devX t.A t.B) F j - π / 3| ≤ 1 / 5 := by
  obtain ⟨hε, hℓ, -⟩ := lemmaP_consts ht
  rw [chordAngle_devX_eq_rowAngle ht.modulus ht.sinh_pos hF j]
  obtain ⟨h1, h2⟩ := lemmaP_rowAngle hε hℓ ht.close hF j
  refine ⟨h2, h1.trans ?_⟩
  have hℓ0 : 0 < ellOf t.c.1 t.c.2 := by linarith [Real.pi_pos]
  have hκ0 : 0 ≤ kappaOf t.c.1 t.c.2 := by
    unfold kappaOf
    exact div_nonneg (by positivity) hℓ0.le
  have hκ : kappaOf t.c.1 t.c.2 ≤ 1 / 16 := by
    unfold kappaOf
    rw [div_le_iff₀ hℓ0]
    linarith
  have hk3 : kappaOf t.c.1 t.c.2 ^ 3 ≤ (1 / 16) ^ 3 := pow_le_pow_left₀ hκ0 hκ 3
  have hs3 : (17 / 10 : ℝ) ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have h4 : 4 / √3 ≤ 40 / 17 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc 4 / √3 * (kappaOf t.c.1 t.c.2 + kappaOf t.c.1 t.c.2 ^ 3) ≤ 40 / 17 * (1 / 16 + (1 / 16) ^ 3) :=
        mul_le_mul h4 (by linarith) (add_nonneg hκ0 (pow_nonneg hκ0 3)) (by norm_num)
    _ ≤ 1 / 5 := by norm_num

/-- **`tubeTrial` on the rest**: on a face with every corner at least `(134 + √3)/3` from `h₀` and farther than
`3R + 1` from every cone point, `tubeTrial`'s angles are within `1/4` of `π/3` with sines at least `9√3/32`: on a deep
band face off the seams the tube's chord angles (`tube_deep_bounds`); on one at a seam the seams' sines, and angles
within `1/100` of the same chord angles by `tube_net`'s sum; elsewhere `qOut`'s (`qOut_face_bounds`, `ℓ = |c|`). -/
theorem tubeTrial_rest (hV : 5 ≤ N.V) {Z : N.FlatPt ≃ₜ OnePoint ℂ} (hU : IsUniformizer hP h₀ Z f)
    (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) (ht : IsTube hP f h₀ s t) (hmin : ∀ x k u, ShortClosing hP x k u → ‖latZ t.c‖ ≤ ‖latZ u‖)
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces)
    (hhub : ∀ a, ENNReal.ofReal ((134 + √3) / 3) ≤ edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)))
    (hcone : ∀ o, N.deg o ≠ 6 → ∀ a,
      ENNReal.ofReal (3 * √(s / 50) + 1) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)))
    (j : Fin 3) :
    9 * √3 / 32 ≤ Real.sin (N.angle (tubeTrial N hP.1 f h₀ qr s t) g j) ∧
      |N.angle (tubeTrial N hP.1 f h₀ qr s t) g j - π / 3| ≤ 1 / 4 := by
  obtain ⟨-, -, h3, h4⟩ := net_pieces_long hV hU hsep hfar hrows hs hw ht
  obtain ⟨hR, hs', -, -⟩ := net_scale hs hw
  have hs3 : (17 / 10 : ℝ) ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hs3' : √3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hℓ := ht.ell
  by_cases hI : ∃ F ∈ bandFaces t.c t.Y, Deep2 t.c t.T t.Tf F ∧ ∃ r : Fin 3,
      ∀ i, N.faceVertex g (i + r) = bandLabel N t.x₀ t.k₀ t.c (corner F i)
  · obtain ⟨F, hF, hD, r, hFr⟩ := hI
    have hb := tube_deep_bounds ht hF.1 (j - r)
    by_cases hS : ∃ k, N.faceVertex g k ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) t.c t.T ∨
        N.faceVertex g k ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) (-t.c.1, -t.c.2) (1 - t.Tf)
    · -- at a seam: the seams' sines, and angles within `1/100` of the tube's chord angles
      refine ⟨(tubeTrial_seam_bounds ht qr).1 g hg hS j, ?_⟩
      have hle := le_of_sum_map_le (fun g' => by
          split_ifs
          exacts [Finset.sum_nonneg fun _ _ => sq_nonneg _, le_rfl])
        (tubeTrial_seam_bounds ht qr).2 hg
      rw [if_pos ⟨hS, F, hF, hD, r, hFr⟩] at hle
      have hsq := (Finset.single_le_sum (fun k _ => sq_nonneg (N.angle (tubeTrial N hP.1 f h₀ qr s t) g k -
        t.θ g k)) (Finset.mem_univ j)).trans hle
      have h5 : (4644 : ℝ) ^ 5 ≤ ‖latZ t.c‖ ^ 5 := pow_le_pow_left₀ (by norm_num) hℓ 5
      have hB : 10156800000 / ‖latZ t.c‖ ^ 5 ≤ 1 / 10000 := by
        rw [div_le_iff₀ (by positivity)]
        norm_num at h5 ⊢
        linarith
      have hθ := ht.θ_deep F hF hD g r hFr (j - r)
      rw [sub_add_cancel] at hθ
      rw [hθ] at hsq
      have hd : |N.angle (tubeTrial N hP.1 f h₀ qr s t) g j - chordAngle (devX t.A t.B) F (j - r)| ≤ 1 / 100 :=
        abs_le.2 ⟨by nlinarith, by nlinarith⟩
      have htri := abs_sub_le (N.angle (tubeTrial N hP.1 f h₀ qr s t) g j) (chordAngle (devX t.A t.B) F (j - r))
        (π / 3)
      linarith [hb.2]
    · -- deep and off the seams: the tube's chord angles
      push Not at hS
      have e := (h3 g hg hS F hF hD r hFr (j - r)).1
      rw [sub_add_cancel] at e
      rw [e]
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · -- no band image: `qOut`
    rw [(h4 g hg hI (fun a => ne_hub_of_far hP (by linarith) (hhub a)) hcone j).1]
    have hq := qOut_face_bounds hP hU hsep (by linarith) (ℓ := ‖latZ t.c‖) (by linarith) hmin hg
      (fun o ho a => (ENNReal.ofReal_le_ofReal (by linarith)).trans (hcone o ho a).le) hhub j
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

/-- **(Mg) for `tubeTrial`** (`C*` long, its tube `t`, `|c|` the shortest closing): the sine margin, the gap and the
pin sectors. -/
theorem margins_long (hV : 5 ≤ N.V) {Z : N.FlatPt ≃ₜ OnePoint ℂ} (hU : IsUniformizer hP h₀ Z f)
    (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) (ht : IsTube hP f h₀ s t) (hmin : ∀ x k u, ShortClosing hP x k u → ‖latZ t.c‖ ≤ ‖latZ u‖)
    {μ γ : ℝ} (hμ : ∀ o, N.deg o ≠ 6 → μ ≤ τ (N.deg o)) (hμ3 : μ ≤ 3 / 32)
    (hγ : ∀ o, N.deg o ≠ 6 → ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j : Fin 6,
      labAngle (qr (N.deg o)) (coneFace (N.deg o) P j) 2 +
        labAngle (qr (N.deg o)) (coneFace (N.deg o) P (j + 5)) 1 ≤ π - γ)
    (hγ2 : γ ≤ 1 / 2) :
    N.SineMargin (tubeTrial N hP.1 f h₀ qr s t) μ ∧
      (∀ x, x ≠ h₀ → N.adjB h₀ x = false → N.deg x = 6 → ∀ m : ℕ,
        rowAngle (tubeTrial N hP.1 f h₀ qr s t) (N.starFace x m) 2 +
          rowAngle (tubeTrial N hP.1 f h₀ qr s t) (N.starFace x (m + 5)) 1 ≤ π - γ) ∧
      ∀ p, N.adjB h₀ p = true →
        γ ≤ cornerStar N (fun g j => if ∃ a, N.faceVertex g a = h₀ then 0
          else N.angle (tubeTrial N hP.1 f h₀ qr s t) g j) p ∧
        cornerStar N (fun g j => if ∃ a, N.faceVertex g a = h₀ then 0
          else N.angle (tubeTrial N hP.1 f h₀ qr s t) g j) p ≤ π - γ := by
  obtain ⟨hc, hh, -, -⟩ := net_pieces_long hV hU hsep hfar hrows hs hw ht
  have hs3' : √3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact margins_of_pieces hP hV hU hsep hfar hrows hs hw (ℓ := ‖latZ t.c‖) (by linarith [ht.ell]) hmin hμ hμ3 hγ
    hγ2 (fun o ho g hg ha j => (hc o ho g hg ha j).1) (fun g hg ha j => (hh g hg ha j).1)
    (fun g hg hhub hcone j => tubeTrial_rest hV hU hsep hfar hrows hs hw ht hmin hg hhub hcone j)

end Long

end

end FixedSep.NetMargins
