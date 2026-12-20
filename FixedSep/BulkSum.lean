import FixedSep.ThinCyl
import FixedSep.VertexCount
import FixedSep.FaceCount

/-!
# E1a: the bulk sum

On faces whose corners lie at flat distance at least `D₀ ≥ 452 + √3` from the cone points and at least
`(134 + √3)/3` from the pole `h₀` of the uniformizer `f`, the angles of the trial `qOut` and the chord angles of `f`
differ by a sum of squares at most `57982058496 (4560 / D₀² + n / ℓ⁴)` (`bulk_sum_le`), where `n` is the number of
those corners with a short closing vector and `ℓ ≥ 300 + 2√3/3` is at most the length of every short closing vector.

Per face (`face_sum_le`): (U2) at chart radius `131/3` keeps the trial's corner values within `3/64`, so its sines are
at least `3√3/8` (`face_margin_persist` from the flat row); (U1) at chart radius `ρ ≥ 148` moves its log sides by at
most `288/ρ²` from the chord's; `triAngle_bounds_of_sides` then moves each angle by at most `6144/(√3 ρ²)`. Per vertex
(`exists_bulk_radius`): chart radius `(d − 8 − √3)/3 ≥ d/4` with no short closing vector, and
`min ((d − 8 − √3)/3) (ℓ/2 − 2 − √3/3)` with one, so `1/ρ⁴ ≤ 256 (1/d⁴ + 1/ℓ⁴)`. Each vertex is a corner of at most 6
faces (`corner_sum_le`), and B3's count over dyadic shells gives `Σ 1/d⁴ ≤ 4560 / D₀²` (`dyadic_sum_le`).
-/

set_option autoImplicit false

namespace FixedSep.BulkSum

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart LatDev LatBand ConeChart DiscBound Deck Sweep
  NetDiscs LongCyl ThinCyl VertexCount Topo
open scoped Real ENNReal

variable {N : Net}

/-! ## One face -/

/-- Each corner of a face sees the next two corners as an arc of its link. -/
theorem face_arcs (hN : N.ClosedOriented) {a b c : Fin N.V} (hT : (a, b, c) ∈ N.faces) :
    (b, c) ∈ N.linkArcs a ∧ (c, a) ∈ N.linkArcs b ∧ (a, b) ∈ N.linkArcs c :=
  ⟨(mem_linkArcs_iff hN).2 (Or.inl hT), (mem_linkArcs_iff hN).2 (Or.inr (Or.inl hT)),
    (mem_linkArcs_iff hN).2 (Or.inr (Or.inr hT))⟩

/-- **E1a on one face.** The corners of a face `T` carry embedded cone-free flat discs of chart radius `ρ ≥ 148`
(disc radius `ρ + 1 + √3/3`) and lie at flat distance at least `(134 + √3)/3` from the pole `h₀`. Then the angles of
the trial `qOut` and the chord angles of `f` differ by a sum of squares at most `37748736 / ρ⁴`. -/
theorem face_sum_le {hP : N.IsPrimeSixNet} {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ}
    (hU : IsUniformizer hP h₀ Z f) (h6h : N.deg h₀ = 6) {T : Fin N.V × Fin N.V × Fin N.V}
    (hT : T ∈ N.faces) {ρ : ℝ} (hρ : 148 ≤ ρ)
    (hcone : ∀ j : Fin 3, ∀ v : Fin N.V, edist (N.vtxPt hP.1 (N.faceVertex T j)) (N.vtxPt hP.1 v) <
      ENNReal.ofReal (ρ + 1 + √3 / 3) → N.deg v = 6)
    (hemb : ∀ j : Fin 3, ∃ k₀ : ℕ,
      Set.InjOn (latChart hP.1 (devLabel N (N.faceVertex T j) k₀)) (Metric.ball 0 (ρ + 1 + √3 / 3)))
    (hhub : ∀ j : Fin 3,
      ENNReal.ofReal ((134 + √3) / 3) ≤ edist (N.vtxPt hP.1 (N.faceVertex T j)) (N.vtxPt hP.1 h₀)) :
    ∑ j, (N.angle (qOut hP.1 f) T j - chordAngle (fun v => f (N.vtxPt hP.1 v)) T j) ^ 2 ≤
      37748736 / ρ ^ 4 := by
  have hN := hP.1
  have h3 : (0 : ℝ) < √3 := by positivity
  have hρ0 : 0 < ρ := by linarith
  have h6 : ∀ j, N.deg (N.faceVertex T j) = 6 := fun j =>
    hcone j _ (by rw [edist_self]; exact ENNReal.ofReal_pos.2 (by positivity))
  have hne : ∀ j, N.faceVertex T j ≠ h₀ := by
    intro j e
    have h := hhub j
    rw [e, edist_self, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
    linarith
  have harc : ∀ j : Fin 3,
      (N.faceVertex T (j + 1), N.faceVertex T (j + 2)) ∈ N.linkArcs (N.faceVertex T j) := by
    obtain ⟨a, b, c⟩ := T
    obtain ⟨h0, h1, h2⟩ := face_arcs hN hT
    intro j
    fin_cases j
    exacts [h0, h1, h2]
  -- (U1) on the edge from corner `j` to corner `j + 1`
  have hU1 : ∀ j, |surfQ hP.1 f (N.faceVertex T j) (N.faceVertex T (j + 1))| ≤ 288 / ρ ^ 2 := by
    intro j
    obtain ⟨k₀, hk⟩ := hemb j
    exact abs_surfQ_le hU (h6 j) h6h (hne j) (hcone j) hk (by linarith) le_rfl (harc j) (hne (j + 1))
  -- (U2) on the same edge, at chart radius `131/3`
  have hU2 : ∀ j, |qOut hP.1 f (N.faceVertex T (j + 1)) - qOut hP.1 f (N.faceVertex T j)| ≤ 3 / 64 := by
    intro j
    obtain ⟨k₀, hk⟩ := hemb j
    have hle : (134 + √3) / 3 ≤ ρ + 1 + √3 / 3 := by linarith
    have h := abs_qOut_sub_le hU (h6 j) (R := (134 + √3) / 3)
      (fun v hv => hcone j v (hv.trans_le (ENNReal.ofReal_le_ofReal hle)))
      (hk.mono (Metric.ball_subset_ball hle)) (hhub j) (ρ := 131 / 3) (by norm_num) (le_of_eq (by ring))
      (harc j)
    calc _ ≤ 2 / (131 / 3 - 1) := h
      _ = 3 / 64 := by norm_num
  have hB : ∀ j k : Fin 3,
      |qOut hP.1 f (N.faceVertex T j) - qOut hP.1 f (N.faceVertex T k)| ≤ 3 / 64 := by
    have h0 : |qOut hP.1 f (N.faceVertex T 1) - qOut hP.1 f (N.faceVertex T 0)| ≤ 3 / 64 := by
      simpa using hU2 0
    have h1 : |qOut hP.1 f (N.faceVertex T 2) - qOut hP.1 f (N.faceVertex T 1)| ≤ 3 / 64 := by
      simpa using hU2 1
    have h2 : |qOut hP.1 f (N.faceVertex T 0) - qOut hP.1 f (N.faceVertex T 2)| ≤ 3 / 64 := by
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
  -- the trial's sines, from the flat row
  have hτ : (0 : ℝ) < √3 / 2 := by positivity
  have hf0 : ∀ j, √3 / 2 ≤ Real.sin (N.angle 0 T j) := fun j => (sin_angle_zero T j).ge
  have hBτ : (3 / 64 : ℝ) ≤ (√3 / 2) ^ 2 / 16 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨hsin, -⟩ := face_margin_persist (N := N) (q := 0) (φ := qOut hP.1 f) (f := T) (s := 1) hτ hf0 hB
    hBτ ⟨zero_le_one, le_rfl⟩
  simp only [zero_add, one_smul] at hsin
  -- the chord sides are positive
  have hinj : ∀ x y : Fin N.V, x ≠ h₀ → y ≠ h₀ → x ≠ y →
      f (N.vtxPt hP.1 x) ≠ f (N.vtxPt hP.1 y) := by
    intro x y hx hy hxy e
    exact hxy (vtxPt_injective hN (eq_of_uniformizer_eq hU (fun e' => hx (vtxPt_injective hN e'))
      (fun e' => hy (vtxPt_injective hN e')) e))
  have hside' : ∀ i, 0 < chordSide (fun v => f (N.vtxPt hP.1 v)) T i := by
    have hd := (closedOriented_parts hN).2.2 T hT
    intro i
    have hdist : N.faceVertex T (i + 1) ≠ N.faceVertex T (i + 2) := by
      fin_cases i
      exacts [hd.2.1, hd.2.2, hd.1]
    exact norm_pos_iff.2 (sub_ne_zero.2 (hinj _ _ (hne _) (hne _) hdist))
  -- the log sides
  have hD : ∀ i, |Real.log (chordSide (fun v => f (N.vtxPt hP.1 v)) T i) -
      Real.log (N.side (qOut hP.1 f) T i)| ≤ 288 / ρ ^ 2 := by
    intro i
    have h := hU1 (i + 1)
    rw [show i + 1 + 1 = i + 2 by rw [add_assoc]; rfl] at h
    unfold surfQ at h
    unfold chordSide Net.side
    rw [Real.log_exp, norm_sub_rev]
    exact h
  have hρ2 : (21904 : ℝ) ≤ ρ ^ 2 := by nlinarith
  have hDτ : 2 * (288 / ρ ^ 2) ≤ (3 * √3 / 8) ^ 2 / 16 := by
    have e : (3 * √3 / 8) ^ 2 / 16 = 27 / 1024 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [e]
    calc 2 * (288 / ρ ^ 2) = 576 / ρ ^ 2 := by ring
      _ ≤ 576 / 21904 := by gcongr
      _ ≤ 27 / 1024 := by norm_num
  have hsin' : ∀ j, 3 * √3 / 8 ≤ Real.sin (FixedSep.triAngle (N.side (qOut hP.1 f) T j)
      (N.side (qOut hP.1 f) T (j + 1)) (N.side (qOut hP.1 f) T (j + 2))) := by
    intro j
    rw [← angle_eq_side]
    have := hsin j
    linarith
  have key := triAngle_bounds_of_sides (fun i => side_pos _ _ i) hside' (by positivity) hsin' hD hDτ
  have hc : (4 / (3 * √3 / 8) * (2 * (288 / ρ ^ 2))) ^ 2 = 12582912 / ρ ^ 4 := by
    have e : 4 / (3 * √3 / 8) * (2 * (288 / ρ ^ 2)) = 6144 / (√3 * ρ ^ 2) := by
      field_simp
      ring
    rw [e, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hterm : ∀ j, (N.angle (qOut hP.1 f) T j - chordAngle (fun v => f (N.vtxPt hP.1 v)) T j) ^ 2 ≤
      12582912 / ρ ^ 4 := by
    intro j
    have h := (key j).1
    rw [← chordAngle_eq_side, ← angle_eq_side] at h
    rw [← sq_abs, abs_sub_comm, ← hc]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  calc ∑ j, (N.angle (qOut hP.1 f) T j - chordAngle (fun v => f (N.vtxPt hP.1 v)) T j) ^ 2
      ≤ ∑ _j : Fin 3, 12582912 / ρ ^ 4 := Finset.sum_le_sum fun j _ => hterm j
    _ = 37748736 / ρ ^ 4 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-! ## Faces at a vertex -/

/-- **Each vertex is a corner of at most 6 faces**: a nonnegative function of the corners, summed over a set of
faces, is at most 6 times its sum over the vertices that are corners of those faces. -/
theorem corner_sum_le (hP : N.IsPrimeSixNet) {S : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hS : S ⊆ N.faces.toFinset) {g : Fin N.V → ℝ} (hg : ∀ v, 0 ≤ g v) :
    ∑ T ∈ S, ∑ j, g (N.faceVertex T j) ≤
      6 * ∑ v ∈ Finset.univ.filter (fun v => ∃ T ∈ S, IsCornerOf v T), g v := by
  have hN := hP.1
  have hM := (isPrimeSixNet_parts hP).2.2.2.2.2
  have h1 : ∀ T ∈ S, ∑ j, g (N.faceVertex T j) = ∑ v, if IsCornerOf v T then g v else 0 := by
    intro T hT
    have hT' : T ∈ N.faces := List.mem_toFinset.1 (hS hT)
    obtain ⟨a, b, c⟩ := T
    obtain ⟨hab, hbc, hca⟩ := (closedOriented_parts hN).2.2 _ hT'
    rw [← Finset.sum_filter]
    have e : Finset.univ.filter (fun v => IsCornerOf v (a, b, c)) = {a, b, c} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        IsCornerOf]
      tauto
    rw [e, Finset.sum_insert (by simp [hab, Ne.symm hca]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, Fin.sum_univ_three]
    show g a + g b + g c = g a + (g b + g c)
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  calc ∑ v, ((S.filter fun T => IsCornerOf v T).card : ℝ) * g v
      ≤ ∑ v, if (∃ T ∈ S, IsCornerOf v T) then 6 * g v else 0 := by
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with hv
        · have hc := Finset.card_le_card (Finset.filter_subset_filter (fun T => IsCornerOf v T) hS)
          rw [card_faces_at hN v] at hc
          have h6 : ((S.filter fun T => IsCornerOf v T).card : ℝ) ≤ 6 := by
            exact_mod_cast hc.trans ((deg_le_maxDeg v).trans hM)
          exact mul_le_mul_of_nonneg_right h6 (hg v)
        · have e : (S.filter fun T => IsCornerOf v T) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            exact fun T hT h => hv ⟨T, hT, h⟩
          simp [e]
    _ = 6 * ∑ v ∈ Finset.univ.filter (fun v => ∃ T ∈ S, IsCornerOf v T), g v := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> simp

/-! ## The dyadic sum -/

/-- **The dyadic sum** (B3's count over dyadic shells): if each vertex `v ∈ W` lies within flat distance `d v` of a
cone point and `1 ≤ D₀ ≤ d v`, then `Σ_{v ∈ W} 1/(d v)⁴ ≤ 4560 / D₀²`. -/
theorem dyadic_sum_le (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hs : 16 ≤ s) {W : Finset (Fin N.V)} {d : Fin N.V → ℝ} {D₀ : ℝ} (hD₀ : 1 ≤ D₀)
    (hd : ∀ v ∈ W, D₀ ≤ d v)
    (hnear : ∀ v ∈ W, ∃ c : Fin N.V, N.deg c ≠ 6 ∧
      edist (N.vtxPt hP.1 v) (N.vtxPt hP.1 c) ≤ ENNReal.ofReal (d v)) :
    ∑ v ∈ W, 1 / d v ^ 4 ≤ 4560 / D₀ ^ 2 := by
  classical
  simp only [one_div, ← inv_pow]
  have hD0 : 0 < D₀ := by linarith
  set k : Fin N.V → ℕ := fun v => Nat.log 2 ⌊d v / D₀⌋₊ with hk
  have hshell : ∀ v ∈ W, (2 : ℝ) ^ k v * D₀ ≤ d v ∧ d v < 2 ^ (k v + 1) * D₀ := by
    intro v hv
    have hx : 1 ≤ d v / D₀ := (one_le_div hD0).2 (hd v hv)
    have hfl : 1 ≤ ⌊d v / D₀⌋₊ := (Nat.one_le_floor_iff _).2 hx
    have h1 : 2 ^ k v ≤ ⌊d v / D₀⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h2 : ⌊d v / D₀⌋₊ < 2 ^ (k v + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    constructor
    · have : (2 : ℝ) ^ k v ≤ d v / D₀ := by
        calc (2 : ℝ) ^ k v = ((2 ^ k v : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (⌊d v / D₀⌋₊ : ℝ) := by exact_mod_cast h1
          _ ≤ d v / D₀ := Nat.floor_le (by linarith)
      rwa [le_div_iff₀ hD0] at this
    · have : d v / D₀ < 2 ^ (k v + 1) := by
        calc d v / D₀ < (⌊d v / D₀⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          _ ≤ ((2 ^ (k v + 1) : ℕ) : ℝ) := by exact_mod_cast h2
          _ = 2 ^ (k v + 1) := by push_cast; ring
      rwa [div_lt_iff₀ hD0] at this
  have hmaps : ∀ v ∈ W, k v ∈ Finset.range (W.sup k + 1) := fun v hv =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hv))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ i ∈ Finset.range (W.sup k + 1),
      ∑ v ∈ W with k v = i, (d v)⁻¹ ^ 4 ≤ 3420 / D₀ ^ 2 * (1 / 4 : ℝ) ^ i := by
    intro i _
    have hpos : (0 : ℝ) < 2 ^ i * D₀ := by positivity
    have hone : (1 : ℝ) ≤ 2 ^ i * D₀ := by
      have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      nlinarith
    have hcard : (((W.filter fun v => k v = i).card : ℕ) : ℝ) ≤ 380 * (2 ^ (i + 1) * D₀ + 1) ^ 2 := by
      have hsub : W.filter (fun v => k v = i) ⊆ Finset.univ.filter (fun x => ∃ c : Fin N.V, N.deg c ≠ 6 ∧
          edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c) ≤ ENNReal.ofReal (2 ^ (i + 1) * D₀)) := by
        intro v hv
        rw [Finset.mem_filter] at hv
        obtain ⟨c, hc, hcd⟩ := hnear v hv.1
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hc, hcd.trans (ENNReal.ofReal_le_ofReal ?_)⟩
        have := (hshell v hv.1).2
        rw [hv.2] at this
        exact this.le
      calc (((W.filter fun v => k v = i).card : ℕ) : ℝ)
          ≤ ((Finset.univ.filter (fun x => ∃ c : Fin N.V, N.deg c ≠ 6 ∧
              edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c) ≤ ENNReal.ofReal (2 ^ (i + 1) * D₀))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ 380 * (2 ^ (i + 1) * D₀ + 1) ^ 2 := card_le_dist_cone hP hV hsep hs (by positivity)
    have hterm : ∀ v ∈ W.filter (fun v => k v = i), (d v)⁻¹ ^ 4 ≤ ((2 : ℝ) ^ i * D₀)⁻¹ ^ 4 := by
      intro v hv
      rw [Finset.mem_filter] at hv
      have := (hshell v hv.1).1
      rw [hv.2] at this
      have hdv : 0 < d v := hpos.trans_le this
      exact pow_le_pow_left₀ (inv_nonneg.2 hdv.le) (inv_anti₀ hpos this) 4
    calc ∑ v ∈ W with k v = i, (d v)⁻¹ ^ 4
        ≤ ∑ v ∈ W with k v = i, ((2 : ℝ) ^ i * D₀)⁻¹ ^ 4 := Finset.sum_le_sum hterm
      _ = ((W.filter fun v => k v = i).card : ℝ) * ((2 : ℝ) ^ i * D₀)⁻¹ ^ 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 380 * (2 ^ (i + 1) * D₀ + 1) ^ 2 * ((2 : ℝ) ^ i * D₀)⁻¹ ^ 4 := by gcongr
      _ ≤ 380 * (3 * (2 ^ i * D₀)) ^ 2 * ((2 : ℝ) ^ i * D₀)⁻¹ ^ 4 := by
          gcongr
          rw [pow_succ]
          linarith
      _ = 3420 / D₀ ^ 2 * (1 / 4 : ℝ) ^ i := by
          have h2i : (2 : ℝ) ^ i ≠ 0 := by positivity
          have e4 : (1 / 4 : ℝ) ^ i = (((2 : ℝ) ^ i) ^ 2)⁻¹ := by
            rw [one_div, inv_pow]
            congr 1
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
          rw [e4]
          field_simp
          ring
  calc ∑ i ∈ Finset.range (W.sup k + 1), ∑ v ∈ W with k v = i, (d v)⁻¹ ^ 4
      ≤ ∑ i ∈ Finset.range (W.sup k + 1), 3420 / D₀ ^ 2 * (1 / 4 : ℝ) ^ i := Finset.sum_le_sum hfib
    _ = 3420 / D₀ ^ 2 * ∑ i ∈ Finset.range (W.sup k + 1), (1 / 4 : ℝ) ^ i := by rw [Finset.mul_sum]
    _ ≤ 3420 / D₀ ^ 2 * (4 / 3) := by
        gcongr
        have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := W.sup k + 1) (x := (1 / 4 : ℝ))
          (by norm_num) (by norm_num)
        rw [← Finset.range_eq_Ico] at h
        norm_num at h ⊢
        linarith
    _ = 4560 / D₀ ^ 2 := by ring

/-! ## The chart radius at a bulk vertex -/

open Classical in
/-- **The chart radius at a bulk vertex.** A vertex `x` at flat distance at least `d ≥ 452 + √3` from every cone
point has, in every frame, an embedded cone-free disc of chart radius `ρ ≥ 148` (disc radius `ρ + 1 + √3/3`) with
`1/ρ⁴ ≤ 256 (1/d⁴ + 1/ℓ⁴)`, and `1/ρ⁴ ≤ 256/d⁴` if `x` has no short closing vector, where every short closing vector
is at least `ℓ ≥ 300 + 2√3/3` long. The radius is `(d − 8 − √3)/3` without a short closing vector
(`injOn_or_cyl`), and `min ((d − 8 − √3)/3) (ℓ/2 − 2 − √3/3)` with one (`injOn_of_le_shortClosing`). -/
theorem exists_bulk_radius (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s) (hs : 4 ≤ s)
    {ℓ : ℝ} (hℓ : 300 + 2 * √3 / 3 ≤ ℓ) (hmin : ∀ x k t, ShortClosing hP x k t → ℓ ≤ ‖latZ t‖)
    {x : Fin N.V} {d : ℝ} (hd0 : 452 + √3 ≤ d)
    (hd : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal d ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c)) :
    ∃ ρ : ℝ, 148 ≤ ρ ∧
      (∀ v : Fin N.V, edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 v) < ENNReal.ofReal (ρ + 1 + √3 / 3) →
        N.deg v = 6) ∧
      (∀ k₀ : ℕ, Set.InjOn (latChart hP.1 (devLabel N x k₀)) (Metric.ball 0 (ρ + 1 + √3 / 3))) ∧
      1 / ρ ^ 4 ≤ 256 * (1 / d ^ 4 + if ∃ k t, ShortClosing hP x k t then 1 / ℓ ^ 4 else 0) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h3' : √3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hd8 : 8 ≤ d := by linarith
  have hdpos : 0 < d := by linarith
  have hℓpos : 0 < ℓ := by linarith
  have h6 : N.deg x = 6 :=
    hcone_of_le_dist hP hd le_rfl x (by rw [edist_self]; exact ENNReal.ofReal_pos.2 hdpos)
  -- `1/ρ⁴ ≤ 256/y⁴` whenever `0 < y/4 ≤ ρ`
  have quarter : ∀ {ρ y : ℝ}, 0 < y → y / 4 ≤ ρ → 1 / ρ ^ 4 ≤ 256 * (1 / y ^ 4) := by
    intro ρ y hy hyρ
    calc 1 / ρ ^ 4 ≤ 1 / (y / 4) ^ 4 := one_div_le_one_div_of_le (by positivity) (by gcongr)
      _ = 256 * (1 / y ^ 4) := by field_simp; norm_num
  set a := (d - 8 - √3) / 3 with ha
  have ha148 : 148 ≤ a := by rw [ha]; linarith
  have ha_inv : 1 / a ^ 4 ≤ 256 * (1 / d ^ 4) := quarter hdpos (by rw [ha]; linarith)
  have haR : a + 1 + √3 / 3 = (d - 5) / 3 := by rw [ha]; ring
  by_cases hth : ∃ k t, ShortClosing hP x k t
  · set b := ℓ / 2 - 2 - √3 / 3 with hb
    have hb148 : 148 ≤ b := by rw [hb]; linarith
    have hb_inv : 1 / b ^ 4 ≤ 256 * (1 / ℓ ^ 4) := quarter hℓpos (by rw [hb]; linarith)
    refine ⟨min a b, le_min ha148 hb148, ?_, ?_, ?_⟩
    · intro v hv
      exact hcone_of_le_dist hP hd (R := min a b + 1 + √3 / 3)
        (by have := min_le_left a b; linarith) v hv
    · intro k₀
      have e : min a b + 1 + √3 / 3 = min ((d - 5) / 3) (ℓ / 2 - 1) := by
        rw [← haR, show ℓ / 2 - 1 = b + 1 + √3 / 3 by rw [hb]; ring, min_add_add_right,
          min_add_add_right]
      rw [e]
      exact injOn_of_le_shortClosing hP hmin h6 hd k₀
    · rw [if_pos hth]
      have ha0 : 0 ≤ 1 / a ^ 4 := by positivity
      have hb0 : 0 ≤ 1 / b ^ 4 := by positivity
      have hmin_inv : 1 / (min a b) ^ 4 ≤ 1 / a ^ 4 + 1 / b ^ 4 := by
        rcases min_choice a b with h | h <;> rw [h] <;> linarith
      linarith
  · refine ⟨a, ha148, ?_, ?_, ?_⟩
    · intro v hv
      exact hcone_of_le_dist hP hd (R := a + 1 + √3 / 3) (by linarith) v hv
    · intro k₀
      rw [haR]
      rcases injOn_or_cyl hP hsep hs h6 hd8 hd k₀ with h | ⟨c, σ, L₀, L₁, -, -, hsc, hcd, hcl, -⟩
      · exact h
      · refine absurd ⟨k₀, c, ?_, hcl, d, hd, hcd⟩ hth
        rintro rfl
        rw [latZ_zero, norm_zero] at hsc
        linarith
    · rw [if_neg hth, add_zero]
      exact ha_inv

/-! ## The bulk sum -/

open Classical in
/-- **E1a, the bulk sum.** On a set `S` of faces whose corners lie at flat distance at least `D₀ ≥ 452 + √3` from
every cone point and at least `(134 + √3)/3` from the pole `h₀`, the angles of the trial `qOut` and the chord angles
of `f` differ by a sum of squares at most `57982058496 (4560 / D₀² + n / ℓ⁴)`, where `n` counts the corners of `S`
with a short closing vector and every short closing vector is at least `ℓ ≥ 300 + 2√3/3` long. -/
theorem bulk_sum_le {hP : N.IsPrimeSixNet} {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ}
    (hU : IsUniformizer hP h₀ Z f) (h6h : N.deg h₀ = 6) (hV : 5 ≤ N.V) {s : ℝ}
    (hsep : N.FlatConeSeparated s) (hs : 16 ≤ s) {ℓ : ℝ} (hℓ : 300 + 2 * √3 / 3 ≤ ℓ)
    (hmin : ∀ x k t, ShortClosing hP x k t → ℓ ≤ ‖latZ t‖) {D₀ : ℝ} (hD₀ : 452 + √3 ≤ D₀)
    {S : Finset (Fin N.V × Fin N.V × Fin N.V)} (hS : S ⊆ N.faces.toFinset)
    (hfar : ∀ T ∈ S, ∀ j : Fin 3, ∀ c : Fin N.V, N.deg c ≠ 6 →
      ENNReal.ofReal D₀ ≤ edist (N.vtxPt hP.1 (N.faceVertex T j)) (N.vtxPt hP.1 c))
    (hhub : ∀ T ∈ S, ∀ j : Fin 3,
      ENNReal.ofReal ((134 + √3) / 3) ≤ edist (N.vtxPt hP.1 (N.faceVertex T j)) (N.vtxPt hP.1 h₀)) :
    ∑ T ∈ S, ∑ j, (N.angle (qOut hP.1 f) T j - chordAngle (fun v => f (N.vtxPt hP.1 v)) T j) ^ 2 ≤
      57982058496 * (4560 / D₀ ^ 2 +
        ((Finset.univ.filter fun v => (∃ T ∈ S, IsCornerOf v T) ∧ ∃ k t, ShortClosing hP v k t).card : ℝ) /
          ℓ ^ 4) := by
  obtain ⟨hN, hC, -, hE, -, -⟩ := isPrimeSixNet_parts hP
  have h3 : (0 : ℝ) < √3 := by positivity
  set W := Finset.univ.filter fun v => ∃ T ∈ S, IsCornerOf v T with hW
  -- a nearest cone point for every vertex
  have hcone_ex : ∃ c : Fin N.V, N.deg c ≠ 6 := by
    by_contra h
    have h' : ∀ c : Fin N.V, N.deg c = 6 := fun c => not_not.1 fun hc => h ⟨c, hc⟩
    have := sum_six_sub_deg hN hE
    simp [h'] at this
  have hnearest : ∀ v : Fin N.V, ∃ c, N.deg c ≠ 6 ∧ ∀ c', N.deg c' ≠ 6 →
      edist (N.vtxPt hP.1 v) (N.vtxPt hP.1 c) ≤ edist (N.vtxPt hP.1 v) (N.vtxPt hP.1 c') := by
    intro v
    obtain ⟨c₀, hc₀⟩ := hcone_ex
    obtain ⟨c, hc, hcmin⟩ := Finset.exists_min_image (Finset.univ.filter fun c => N.deg c ≠ 6)
      (fun c => edist (N.vtxPt hP.1 v) (N.vtxPt hP.1 c)) ⟨c₀, by simpa using hc₀⟩
    exact ⟨c, (Finset.mem_filter.1 hc).2, fun c' hc' => hcmin c' (by simpa using hc')⟩
  choose cn hcn hcnmin using hnearest
  set d : Fin N.V → ℝ := fun v => (edist (N.vtxPt hP.1 v) (N.vtxPt hP.1 (cn v))).toReal with hd_def
  have hdeq : ∀ v, ENNReal.ofReal (d v) = edist (N.vtxPt hP.1 v) (N.vtxPt hP.1 (cn v)) := fun v =>
    ENNReal.ofReal_toReal (Net.FlatPt.edist_ne_top hC _ _)
  have hdlow : ∀ v, ∀ c, N.deg c ≠ 6 →
      ENNReal.ofReal (d v) ≤ edist (N.vtxPt hP.1 v) (N.vtxPt hP.1 c) := fun v c hc =>
    (hdeq v).trans_le (hcnmin v c hc)
  -- the corners of `S`
  have hcorner : ∀ v ∈ W, ∃ T ∈ S, ∃ j : Fin 3, N.faceVertex T j = v := by
    intro v hv
    obtain ⟨T, hT, h⟩ := (Finset.mem_filter.1 hv).2
    refine ⟨T, hT, ?_⟩
    rcases h with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  have hD₀d : ∀ v ∈ W, D₀ ≤ d v := by
    intro v hv
    obtain ⟨T, hT, j, rfl⟩ := hcorner v hv
    have h := hfar T hT j (cn (N.faceVertex T j)) (hcn _)
    rw [← hdeq] at h
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h
  -- the chart radii
  have hrad : ∀ v, ∃ ρ : ℝ, v ∈ W → 148 ≤ ρ ∧
      (∀ u : Fin N.V, edist (N.vtxPt hP.1 v) (N.vtxPt hP.1 u) < ENNReal.ofReal (ρ + 1 + √3 / 3) →
        N.deg u = 6) ∧
      (∀ k₀ : ℕ, Set.InjOn (latChart hP.1 (devLabel N v k₀)) (Metric.ball 0 (ρ + 1 + √3 / 3))) ∧
      1 / ρ ^ 4 ≤ 256 * (1 / d v ^ 4 + if ∃ k t, ShortClosing hP v k t then 1 / ℓ ^ 4 else 0) := by
    intro v
    by_cases hv : v ∈ W
    · obtain ⟨ρ, h⟩ := exists_bulk_radius hP hsep (by linarith) hℓ hmin (d := d v)
        (by linarith [hD₀d v hv]) (hdlow v)
      exact ⟨ρ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose ρ hρ using hrad
  -- one face at a time
  have hface : ∀ T ∈ S,
      ∑ j, (N.angle (qOut hP.1 f) T j - chordAngle (fun v => f (N.vtxPt hP.1 v)) T j) ^ 2 ≤
        37748736 * ∑ j, 1 / ρ (N.faceVertex T j) ^ 4 := by
    intro T hT
    have hTf : T ∈ N.faces := List.mem_toFinset.1 (hS hT)
    have hmem : ∀ j, N.faceVertex T j ∈ W := by
      intro j
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, T, hT, ?_⟩
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    set r := min (ρ (N.faceVertex T 0)) (min (ρ (N.faceVertex T 1)) (ρ (N.faceVertex T 2))) with hr
    have hrle : ∀ j, r ≤ ρ (N.faceVertex T j) := by
      intro j
      fin_cases j
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    have hr148 : 148 ≤ r :=
      le_min (hρ _ (hmem 0)).1 (le_min (hρ _ (hmem 1)).1 (hρ _ (hmem 2)).1)
    have h := face_sum_le hU h6h hTf hr148
      (fun j v hv => (hρ _ (hmem j)).2.1 v
        (hv.trans_le (ENNReal.ofReal_le_ofReal (by linarith [hrle j]))))
      (fun j => ⟨0, ((hρ _ (hmem j)).2.2.1 0).mono (Metric.ball_subset_ball (by linarith [hrle j]))⟩)
      (hhub T hT)
    refine h.trans ?_
    have hsum : 1 / r ^ 4 ≤ ∑ j, 1 / ρ (N.faceVertex T j) ^ 4 := by
      rw [Fin.sum_univ_three]
      have h0 : 0 ≤ 1 / ρ (N.faceVertex T 0) ^ 4 := by positivity
      have h1 : 0 ≤ 1 / ρ (N.faceVertex T 1) ^ 4 := by positivity
      have h2 : 0 ≤ 1 / ρ (N.faceVertex T 2) ^ 4 := by positivity
      rcases min_choice (ρ (N.faceVertex T 0)) (min (ρ (N.faceVertex T 1)) (ρ (N.faceVertex T 2)))
        with e | e <;> rw [hr, e]
      · linarith
      · rcases min_choice (ρ (N.faceVertex T 1)) (ρ (N.faceVertex T 2)) with e' | e' <;> rw [e'] <;>
          linarith
    calc 37748736 / r ^ 4 = 37748736 * (1 / r ^ 4) := by rw [mul_one_div]
      _ ≤ 37748736 * ∑ j, 1 / ρ (N.faceVertex T j) ^ 4 := by gcongr
  have hg : ∀ v, 0 ≤ 1 / ρ v ^ 4 := fun v => by positivity
  have hthin : ∑ v ∈ W, (if ∃ k t, ShortClosing hP v k t then 1 / ℓ ^ 4 else 0) =
      ((Finset.univ.filter fun v => (∃ T ∈ S, IsCornerOf v T) ∧ ∃ k t, ShortClosing hP v k t).card : ℝ) /
        ℓ ^ 4 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hW, Finset.filter_filter, mul_one_div]
  have hdy := dyadic_sum_le hP hV hsep hs (W := W) (d := d) (by linarith) hD₀d
    (fun v _ => ⟨cn v, hcn v, (hdeq v).ge⟩)
  calc ∑ T ∈ S, ∑ j, (N.angle (qOut hP.1 f) T j - chordAngle (fun v => f (N.vtxPt hP.1 v)) T j) ^ 2
      ≤ ∑ T ∈ S, 37748736 * ∑ j, 1 / ρ (N.faceVertex T j) ^ 4 := Finset.sum_le_sum hface
    _ = 37748736 * ∑ T ∈ S, ∑ j, 1 / ρ (N.faceVertex T j) ^ 4 := by rw [Finset.mul_sum]
    _ ≤ 37748736 * (6 * ∑ v ∈ W, 1 / ρ v ^ 4) := by
        gcongr
        exact corner_sum_le hP hS hg
    _ ≤ 37748736 * (6 * ∑ v ∈ W, 256 * (1 / d v ^ 4 +
          if ∃ k t, ShortClosing hP v k t then 1 / ℓ ^ 4 else 0)) := by
        gcongr with v hv
        exact (hρ v hv).2.2.2
    _ = 37748736 * (6 * (256 * (∑ v ∈ W, 1 / d v ^ 4 +
          ((Finset.univ.filter fun v => (∃ T ∈ S, IsCornerOf v T) ∧ ∃ k t, ShortClosing hP v k t).card : ℝ) /
            ℓ ^ 4))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hthin]
    _ ≤ 37748736 * (6 * (256 * (4560 / D₀ ^ 2 +
          ((Finset.univ.filter fun v => (∃ T ∈ S, IsCornerOf v T) ∧ ∃ k t, ShortClosing hP v k t).card : ℝ) /
            ℓ ^ 4))) := by
        gcongr
    _ = 57982058496 * (4560 / D₀ ^ 2 +
          ((Finset.univ.filter fun v => (∃ T ∈ S, IsCornerOf v T) ∧ ∃ k t, ShortClosing hP v k t).card : ℝ) /
            ℓ ^ 4) := by ring

end

end FixedSep.BulkSum
