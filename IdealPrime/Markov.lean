import IdealPrime.UnitEdge

/-!
# All faces are Markov

Second proof, package S, nw2920 §1. In the situation of the second proof (`q` the least `−⟨u, v⟩`, `1/2 < q < 1`)
no face of `T` has positive defect, so by the zero sum every face is Markov.

Let `H` be the largest corner at an end of a unit edge. A positive face has a unit edge (`unit_edge_low`), and at
one of its ends a corner `r ≥ 1` with `r² − 3r + 1 > 0` (integer arithmetic, `no_golden`), so `H² − 3H + 1 > 0`.
At a maximizing vertex `x` (degree six, `corner_le_deg`) put the fan coordinate so that the unit edge ends at an
integer mark, the other end of `H`'s side at distance `H < 107/36` from it (`corner_lt_low`), and look at the mark `m`
three further on, away from `H`'s side. If a vertex of `T` sits at the mark, it is a unit neighbour
(`unit_of_int`), and the face between it and `H`'s side has, at that vertex, corner `1/d ≥ 1/(3 − H) > H`. Otherwise
the mark is inside a side of length `u + v < 107/36`, `u` or `v` at most `3 − H`; the arm at the mark and the
multiplicative comparison at its supplied neighbour (`mult_cmp`) give `u + v ≤ 3uv` (`dropped_K`), and then
`u + v ≥ 3` (`k_false`).

The comparison is read in the cusp polygon of the mark's vertex: two points of a convex polygon are at most half its
perimeter apart (`norm_sub_le_half`), and the perimeter is the degree (`perim_eqD`).
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset
open scoped Real

noncomputable section

/-! ## Half the perimeter -/

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

/-- Two boundary points are at most half the perimeter apart. -/
theorem bd_sub_le_half {ψ ψ' : ℝ} (hψ : ang b 0 ≤ ψ) (h : ψ ≤ ψ') : ‖bd b ψ - bd b ψ'‖ ≤ perim b M / 2 := by
  have hpi := Real.two_pi_pos
  obtain ⟨n, ψ'', h1, h2, rfl⟩ : ∃ n : ℕ, ∃ ψ'', ψ ≤ ψ'' ∧ ψ'' < ψ + 2 * π ∧ ψ' = ψ'' + n * (2 * π) := by
    refine ⟨⌊(ψ' - ψ) / (2 * π)⌋₊, ψ' - ⌊(ψ' - ψ) / (2 * π)⌋₊ * (2 * π), ?_, ?_, by ring⟩
    · have := Nat.floor_le (div_nonneg (sub_nonneg.2 h) hpi.le)
      rw [le_div_iff₀ hpi] at this; linarith
    · have := Nat.lt_floor_add_one ((ψ' - ψ) / (2 * π))
      rw [div_lt_iff₀ hpi] at this; linarith
  rw [hb.bd_add_nat (le_trans hψ h1) n]
  have a := hb.norm_bd_sub_le hψ h1
  have c := hb.norm_bd_sub_le (le_trans hψ h1) (show ψ'' ≤ ψ + 2 * π by linarith)
  rw [hb.bd_add_period hψ, hb.arc_add_period hψ] at c
  rw [norm_sub_rev] at a
  linarith

/-- A boundary point is at most half the perimeter from `0`. -/
theorem norm_bd_le_half {ψ : ℝ} (hψ : ang b 0 ≤ ψ) : ‖bd b ψ‖ ≤ perim b M / 2 := by
  have hpi := Real.pi_pos
  have a := hb.half_turn hψ (le_refl (ψ + π))
  have c := hb.half_turn (show ang b 0 ≤ ψ + π by linarith) (show ψ + π + π ≤ ψ + 2 * π by linarith)
  rw [hb.bd_add_period hψ, hb.arc_add_period hψ] at c
  linarith [norm_nonneg (bd b (ψ + π))]

/-- A point of the polygon is on a radius: `z = t · bd ψ`, `0 ≤ t ≤ 1`. -/
theorem contained_ray {z : ℂ} (hz : Contains b M z) :
    ∃ ψ t : ℝ, ang b 0 ≤ ψ ∧ 0 ≤ t ∧ t ≤ 1 ∧ z = (t : ℂ) * bd b ψ := by
  have hpi := Real.two_pi_pos
  set ψ := Complex.arg z + ⌈(ang b 0 - Complex.arg z) / (2 * π)⌉₊ * (2 * π) with hψdef
  have hψ : ang b 0 ≤ ψ := by
    have := Nat.le_ceil ((ang b 0 - Complex.arg z) / (2 * π))
    rw [div_le_iff₀ hpi] at this; rw [hψdef]; linarith
  have hc : cis ψ = cis (Complex.arg z) := by
    rw [hψdef]; simp only [cis, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hzp : z = ((‖z‖ : ℝ) : ℂ) * cis ψ := by rw [hc]; exact polar z
  obtain ⟨-, -, hρ, he⟩ := hb.bd_spec hψ
  have hle := hb.le_norm_bd hψ (norm_nonneg z) (hzp ▸ hz)
  set ρ := ‖bd b ψ‖ with hρdef
  refine ⟨ψ, ‖z‖ / ρ, hψ, div_nonneg (norm_nonneg _) hρ.le, (div_le_one hρ).2 hle, ?_⟩
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  conv_lhs => rw [hzp]
  rw [he]; push_cast; field_simp

/-- **Two points of a convex polygon are at most half its perimeter apart.** -/
theorem norm_sub_le_half {z z' : ℂ} (hz : Contains b M z) (hz' : Contains b M z') : ‖z - z'‖ ≤ perim b M / 2 := by
  obtain ⟨ψ, t, hψ, t0, t1, rfl⟩ := hb.contained_ray hz
  obtain ⟨ψ', t', hψ', t0', t1', rfl⟩ := hb.contained_ray hz'
  have hP := hb.norm_bd_le_half hψ
  have hP' := hb.norm_bd_le_half hψ'
  have hPP : ‖bd b ψ - bd b ψ'‖ ≤ perim b M / 2 := by
    rcases le_total ψ ψ' with h | h
    · exact hb.bd_sub_le_half hψ h
    · rw [norm_sub_rev]; exact hb.bd_sub_le_half hψ' h
  set P := bd b ψ
  set P' := bd b ψ'
  set D := perim b M / 2
  have e1 : (t : ℂ) * P - (t' : ℂ) * P' =
      (t : ℂ) * (P - (t' : ℂ) * P') + ((1 - t : ℝ) : ℂ) * (-((t' : ℂ) * P')) := by push_cast; ring
  have e2 : P - (t' : ℂ) * P' = (t' : ℂ) * (P - P') + ((1 - t' : ℝ) : ℂ) * P := by push_cast; ring
  have n1 : ‖P - (t' : ℂ) * P'‖ ≤ D := by
    rw [e2]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg t0',
      Real.norm_of_nonneg (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hPP t0', mul_le_mul_of_nonneg_left hP (show 0 ≤ 1 - t' by linarith)]
  have n2 : ‖-((t' : ℂ) * P')‖ ≤ D := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg t0']
    nlinarith [mul_le_mul_of_nonneg_left hP' t0', norm_nonneg P']
  rw [e1]; refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg t0,
    Real.norm_of_nonneg (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left n1 t0, mul_le_mul_of_nonneg_left n2 (show 0 ≤ 1 - t by linarith)]

/-- The perimeter is the number of unit marks per turn. -/
theorem perim_eqD {idx : ℕ → ℕ} {d : ℕ} (hm : MarksD b M idx d) : perim b M = d := by
  have hc : ∀ j, cum b (idx j) = cum b (idx 0) + j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hm.unit j
      rw [arcLen_eq_cum b (hm.mono (Nat.lt_succ_self j)).le] at this
      push_cast; linarith
  have h := hc d
  have hp := hm.periodic 0
  rw [zero_add] at hp
  rw [hp, hb.cum_add_period] at h
  linarith

end ConvexAround

/-! ## Arithmetic -/

/-- `b² − 3bc + c² ≠ 0` for `c > 0`: else `((2b − 3c)/c)² = 5`. -/
theorem no_golden {b c : ℤ} (hc : 0 < c) : b ^ 2 - 3 * b * c + c ^ 2 ≠ 0 := by
  intro h
  have h5 : Irrational (Real.sqrt 5) := by
    have := Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
    simpa using this
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hsq : ((|2 * b - 3 * c| / c : ℚ) : ℝ) ^ 2 = 5 := by
    push_cast
    rw [div_pow, sq_abs]
    have : ((2 * b - 3 * c : ℤ) : ℝ) ^ 2 = 5 * (c : ℝ) ^ 2 := by
      have : (2 * b - 3 * c) ^ 2 = 5 * c ^ 2 := by linear_combination 4 * h
      exact_mod_cast this
    push_cast at this
    rw [this]; field_simp
  have hnn : (0 : ℝ) ≤ ((|2 * b - 3 * c| / c : ℚ) : ℝ) := by push_cast; positivity
  apply h5
  refine ⟨|2 * b - 3 * c| / c, ?_⟩
  rw [← hsq, Real.sqrt_sq hnn]

/-- **The comparison count**: `u + v ≤ 3uv`, `u + v < 3` and `min(u, v) ≤ 3 − H` with `H² − 3H + 1 > 0`,
`H ≥ 3/2` are incompatible (`f(u) = u + u/(3u − 1)` is `> 3` below the golden root). -/
theorem k_false {u v H : ℝ} (hu : 0 < u) (hv : 0 < v) (hK : u + v ≤ 3 * (u * v)) (hs : u + v < 3)
    (hH : 0 < H ^ 2 - 3 * H + 1) (hH3 : 3 / 2 ≤ H) (hmin : u ≤ 3 - H ∨ v ≤ 3 - H) : False := by
  have key : ∀ u v : ℝ, 0 < u → 0 < v → u + v ≤ 3 * (u * v) → u + v < 3 → u ≤ 3 - H → False := by
    intro u v hu hv hK hs hu3
    have h3u : 0 < 3 * u - 1 := by nlinarith
    have hg : 0 < u ^ 2 - 3 * u + 1 := by
      nlinarith [mul_nonneg (show 0 ≤ 3 - H - u by linarith) (show 0 ≤ H - u by linarith)]
    nlinarith [mul_pos h3u (show 0 < 3 - (u + v) by linarith)]
  rcases hmin with h | h
  · exact key u v hu hv hK hs h
  · exact key v u hv hu (by linarith) (by linarith) h

/-- The arm at a mark cannot be the arm at an end of its side. -/
theorem gapB {a bb u v : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ bb) (hu : 0 < u) (hv : 0 < v)
    (h : (a * bb * (u + v)) ^ 2 ≤ bb ^ 2 * v ^ 2) : False := by
  have e1 : 0 ≤ (a - 1) * (bb * (u + v)) := mul_nonneg (by linarith) (by positivity)
  have e2 : 0 < bb * u := by positivity
  have h1 : bb * v < a * bb * (u + v) := by linarith
  have h2 : 0 ≤ bb * v := by positivity
  nlinarith [mul_pos (sub_pos.2 h1) (show 0 < a * bb * (u + v) + bb * v by linarith)]

theorem gapA {a bb u v : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ bb) (hu : 0 < u) (hv : 0 < v)
    (h : (a * bb * (u + v)) ^ 2 ≤ a ^ 2 * u ^ 2) : False :=
  gapB hb ha hv hu (by linarith [show (a * bb * (u + v)) ^ 2 = (bb * a * (v + u)) ^ 2 by ring])

/-! ## The comparison at a supplied vertex -/

section Net

variable {N : Net} {R : RivinWitness N}

/-- **The multiplicative comparison** (nw2920's input (K)): for `A, B ≠ W`,
`−⟨A, B⟩ ≤ (deg W / 2)² (−⟨W, A⟩)(−⟨W, B⟩) ≤ 9 (−⟨W, A⟩)(−⟨W, B⟩)`, read in the cusp polygon at `W`. -/
theorem mult_cmp (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) {A W B : Fin N.V} (hAW : A ≠ W) (hBW : B ≠ W) :
    -mink (R.vec A) (R.vec B) ≤ 9 * (-mink (R.vec W) (R.vec A) * -mink (R.vec W) (R.vec B)) := by
  obtain ⟨⟨u, u'⟩, hu⟩ := List.exists_mem_of_ne_nil _ (linkArcs_ne_nil (hL W))
  have hWu := (dedges_of_mem_linkArcs hu).1
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hAW
  obtain ⟨g, b, M, idx, hb, hm, hcon, -, -⟩ := cusp_any hN hP hWu (hL W) hF
  have hp := hb.perim_eqD hm
  have hd : (N.deg W : ℝ) ≤ 6 := by exact_mod_cast (deg_le_maxDeg W).trans hM
  have hdist := hb.norm_sub_le_half (hcon A hAW) (hcon B hBW)
  rw [sub_sub_sub_cancel_right, hp] at hdist
  have hmk := hF.neg_mink_chart (R.null A) (R.null B) (ht_pos R hAW).ne' (ht_pos R hBW).ne'
  have hA := ht_pos R hAW
  have hB := ht_pos R hBW
  simp only [ht] at hmk hA hB
  rw [mink_comm (R.vec A) (R.vec W)] at hmk hA
  rw [mink_comm (R.vec B) (R.vec W)] at hmk hB
  rw [hmk]
  set D := ‖chart (R.vec W) e₁ e₂ (R.vec A) - chart (R.vec W) e₁ e₂ (R.vec B)‖
  have hD2 : D ^ 2 ≤ 9 := by nlinarith [norm_nonneg (chart (R.vec W) e₁ e₂ (R.vec A) - chart (R.vec W) e₁ e₂ (R.vec B))]
  have := mul_le_mul_of_nonneg_left hD2 (mul_pos hA hB).le
  linarith

/-- `tlam` depends on its index mod 3. -/
theorem tlam_mod_add (t : Fin N.V × Fin N.V × Fin N.V) (j k : ℕ) : tlam R t (j % 3 + k) = tlam R t (j + k) := by
  simp only [tlam]
  rw [rot3_iter_mod _ (j % 3 + k), rot3_iter_mod _ (j + k), show (j % 3 + k) % 3 = (j + k) % 3 by omega]

/-- The defect read from any corner. -/
theorem defect_at {t : Fin N.V × Fin N.V × Fin N.V} {i : ℕ} (hi : i < 3) :
    defect (tlam R t i) (tlam R t (i + 1)) (tlam R t (i + 2)) = defectT R t := by
  have e3 : tlam R t 3 = tlam R t 0 := tlam_add_three R t 0
  have e4 : tlam R t 4 = tlam R t 1 := tlam_add_three R t 1
  simp only [defectT]
  interval_cases i
  · rfl
  · rw [e3]; simp only [defect]; ring
  · rw [e3, e4]; simp only [defect]; ring

/-! ## The fan at a vertex -/

/-- The drop of the fan coordinate across face `j` is its corner. -/
theorem fan_drop (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (j : ℕ) :
    fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1) = (tlam R (fseq F₀ j).t ((fseq F₀ j).i + 1) : ℝ) /
      ((tlam R (fseq F₀ j).t (fseq F₀ j).i : ℝ) * tlam R (fseq F₀ j).t ((fseq F₀ j).i + 2)) := by
  rw [fanB_drop F₀ hXY j, ← fseq_x F₀ j, (fseq F₀ j).cornerAt_t]
  simp only [TFace.lft]; rw [corner_eq]; push_cast; rfl

/-- **A vertex of the fan at an integer mark is a unit neighbour.** -/
theorem unit_of_int (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) {j : ℕ} {m : ℤ}
    (h : fanB F₀ Y₀ j = -m) : tlam R (fseq F₀ j).t (fseq F₀ j).i = 1 := by
  set G := fseq F₀ j
  have hX : PEq G.pts.1 F₀.pts.1 := fseq_X F₀ j
  have hne := (fan_face hXY G hX).1
  have hne' : (det2 F₀.pts.1 G.pts.2.1 : ℝ) ≠ 0 := by exact_mod_cast hne
  have hdvd : det2 F₀.pts.1 G.pts.2.1 ∣ det2 Y₀ G.pts.2.1 := by
    have e : (det2 Y₀ G.pts.2.1 : ℝ) = (-m : ℤ) * det2 F₀.pts.1 G.pts.2.1 := by
      have h' := h
      simp only [fanB, fanCoord] at h'
      rw [div_eq_iff hne'] at h'
      push_cast; exact h'
    have e' : det2 Y₀ G.pts.2.1 = (-m) * det2 F₀.pts.1 G.pts.2.1 := by exact_mod_cast e
    exact ⟨-m, by rw [e']; ring⟩
  have h1 := natAbs_eq_one_of_dvd hXY G.primitive.2.1 hdvd
  have hA := G.det_A
  have hpos := tlam_pos R G.mem G.i
  rcases hX with e | e <;> rw [e] at hA
  · rcases Int.natAbs_eq (det2 F₀.pts.1 G.pts.2.1) with h' | h' <;> rw [h1] at h' <;> push_cast at h' <;> omega
  · rw [det2_neg_left] at hA
    rcases Int.natAbs_eq (det2 F₀.pts.1 G.pts.2.1) with h' | h' <;> rw [h1] at h' <;> push_cast at h' <;> omega

/-- A unit near side of face `j + 1` is the unit far side of face `j`. -/
theorem far_unit (F₀ : TFace R) (j : ℕ) (h : tlam R (fseq F₀ (j + 1)).t (fseq F₀ (j + 1)).i = 1) :
    tlam R (fseq F₀ j).t ((fseq F₀ j).i + 2) = 1 := by
  have e1 := neg_mink_tlam R (fseq F₀ j).mem ((fseq F₀ j).i + 2)
  have e2 := neg_mink_tlam R (fseq F₀ (j + 1)).mem (fseq F₀ (j + 1)).i
  have l1 := fseq_labs F₀ j
  have l2 := fseq_labs F₀ (j + 1)
  simp only [TFace.labs] at l1 l2
  rw [show (fseq F₀ j).i + 2 = (fseq F₀ j).i + 1 + 1 from rfl, rot3_iter_succ, rot3_iter_succ, l1] at e1
  rw [l2] at e2
  simp only [rot3] at e1 e2
  rw [mink_comm, e2, h] at e1
  have hp : (0 : ℝ) < tlam R (fseq F₀ j).t ((fseq F₀ j).i + 2) := by
    exact_mod_cast tlam_pos R (fseq F₀ j).mem _
  have : ((tlam R (fseq F₀ j).t ((fseq F₀ j).i + 2) : ℤ) : ℝ) = 1 := by
    push_cast at e1; nlinarith
  exact_mod_cast this

/-- **The corner is at most half the degree**: the side of the cusp polygon. -/
theorem corner_le_deg (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (F₀ : TFace R) {Y₀ : Z2}
    (hXY : det2 F₀.pts.1 Y₀ = 1) (hb0 : 0 ≤ fanB F₀ Y₀ 0) (j : ℕ) :
    fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1) ≤ N.deg F₀.labs.1 / 2 := by
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R (ell_ne_x F₀ 0).symm
  obtain ⟨g, hd, hcorner, -, hm, hcon, -⟩ := cusp_from hN hP hF F₀ Y₀ rfl hXY hb0
  have hb := hd.convexAround
  have hp := hb.perim_eqD hm
  have hdist := hb.norm_sub_le_half (hcon _ (ell_ne_x F₀ (j + 1)).symm) (hcon _ (ell_ne_x F₀ j).symm)
  rw [sub_sub_sub_cancel_right, hp] at hdist
  have hc := hcorner j
  rw [fanB_drop F₀ hXY j]
  simp only [cpt] at hc
  rw [← hc]; exact hdist

/-- **The arm at a mark inside a side, and the comparison at its vertex** (nw2920 §1): the mark `m` strictly
inside side `j` of the fan, at distances `u`, `v` from its ends, has `u + v ≤ 3uv`. -/
theorem dropped_K (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (hb0 : 0 ≤ fanB F₀ Y₀ 0)
    {j m : ℕ} (h1 : -fanB F₀ Y₀ j < m) (h2 : (m : ℝ) < -fanB F₀ Y₀ (j + 1)) :
    (m + fanB F₀ Y₀ j) + (-fanB F₀ Y₀ (j + 1) - m) ≤
      3 * ((m + fanB F₀ Y₀ j) * (-fanB F₀ Y₀ (j + 1) - m)) := by
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R (ell_ne_x F₀ 0).symm
  obtain ⟨g, hd, hcorner, -, -, -, harm⟩ := cusp_from hN hP hF F₀ Y₀ rfl hXY hb0
  have hκ := kposD_eq F₀ hXY
  have hρ : (0 : ℝ) < rhoF F₀ := by exact_mod_cast rhoF_pos F₀ hXY
  set G := fseq F₀ j with hG
  have hAx : ell F₀ j ≠ F₀.labs.1 := (ell_ne_x F₀ j).symm
  have hBx : ell F₀ (j + 1) ≠ F₀.labs.1 := (ell_ne_x F₀ (j + 1)).symm
  set u : ℝ := m + fanB F₀ Y₀ j with hu
  set v : ℝ := -fanB F₀ Y₀ (j + 1) - m with hv
  have hu0 : 0 < u := by rw [hu]; linarith
  have hv0 : 0 < v := by rw [hv]; linarith
  -- the three lambdas of face `j`
  have l1 : rot3^[G.i] G.t = (F₀.labs.1, ell F₀ j, ell F₀ (j + 1)) := fseq_labs F₀ j
  have tA := neg_mink_tlam R G.mem G.i
  have tC := neg_mink_tlam R G.mem (G.i + 1)
  have tB := neg_mink_tlam R G.mem (G.i + 2)
  rw [rot3_iter_succ, l1] at tC
  rw [show G.i + 2 = G.i + 1 + 1 from rfl, rot3_iter_succ, rot3_iter_succ, l1] at tB
  rw [l1] at tA
  simp only [rot3] at tA tB tC
  set a : ℝ := (tlam R G.t G.i : ℝ) with ha
  set c : ℝ := (tlam R G.t (G.i + 1) : ℝ) with hc
  set bb : ℝ := (tlam R G.t (G.i + 2) : ℝ) with hbb
  have ha1 : 1 ≤ a := by rw [ha]; exact_mod_cast tlam_pos R G.mem G.i
  have hb1 : 1 ≤ bb := by rw [hbb]; exact_mod_cast tlam_pos R G.mem (G.i + 2)
  have hdrop := fan_drop F₀ hXY j
  rw [← hG] at hdrop
  have huv : u + v = c / (a * bb) := by rw [hu, hv, ← hdrop]; ring
  have hcuv : c = a * bb * (u + v) := by rw [huv]; field_simp
  -- the mark on the side
  have hk1 : kposD F₀ Y₀ j ≤ ((rhoF F₀ * m : ℕ) : ℤ) := by
    have : (kposD F₀ Y₀ j : ℝ) ≤ ((rhoF F₀ * m : ℕ) : ℝ) := by rw [hκ]; push_cast; nlinarith
    exact_mod_cast this
  have hk2 : ((rhoF F₀ * m : ℕ) : ℤ) ≤ kposD F₀ Y₀ (j + 1) := by
    have : ((rhoF F₀ * m : ℕ) : ℝ) ≤ (kposD F₀ Y₀ (j + 1) : ℝ) := by rw [hκ]; push_cast; nlinarith
    exact_mod_cast this
  have hs := hd.sample_eq j (rhoF F₀ * m) hk1 hk2
  have htp : tpar (kposD F₀ Y₀) j ((rhoF F₀ * m : ℕ) : ℤ) = u / (u + v) := by
    have hd1 : ((kposD F₀ Y₀ (j + 1) - kposD F₀ Y₀ j : ℤ) : ℝ) = rhoF F₀ * (u + v) := by
      push_cast; rw [hκ, hκ, hu, hv]; ring
    have hn1 : ((((rhoF F₀ * m : ℕ) : ℤ) - kposD F₀ Y₀ j : ℤ) : ℝ) = rhoF F₀ * u := by
      push_cast; rw [hκ, hu]; ring
    simp only [tpar]; rw [hd1, hn1, mul_div_mul_left _ _ hρ.ne']
  have hside : ‖cpt F₀ e₁ e₂ (j + 1) - cpt F₀ e₁ e₂ j‖ = u + v := by
    rw [hcorner j, ← fanB_drop F₀ hXY j, hu, hv]; ring
  have hmA : ‖sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) (rhoF F₀ * m) -
      (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ j)) - g)‖ = u := by
    rw [hs, onSide, htp]
    have : cpt F₀ e₁ e₂ j - g + ((u / (u + v) : ℝ) : ℂ) * (cpt F₀ e₁ e₂ (j + 1) - g - (cpt F₀ e₁ e₂ j - g)) -
        (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ j)) - g) =
        ((u / (u + v) : ℝ) : ℂ) * (cpt F₀ e₁ e₂ (j + 1) - cpt F₀ e₁ e₂ j) := by simp only [cpt]; ring
    rw [this, norm_mul, Complex.norm_real, hside, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hmB : ‖sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) (rhoF F₀ * m) -
      (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ (j + 1))) - g)‖ = v := by
    rw [hs, onSide, htp]
    have : cpt F₀ e₁ e₂ j - g + ((u / (u + v) : ℝ) : ℂ) * (cpt F₀ e₁ e₂ (j + 1) - g - (cpt F₀ e₁ e₂ j - g)) -
        (chart (R.vec F₀.labs.1) e₁ e₂ (R.vec (ell F₀ (j + 1))) - g) =
        ((-(v / (u + v)) : ℝ) : ℂ) * (cpt F₀ e₁ e₂ (j + 1) - cpt F₀ e₁ e₂ j) := by
      simp only [cpt]
      have : (u + v : ℂ) ≠ 0 := by exact_mod_cast (show u + v ≠ 0 by linarith)
      push_cast; field_simp; ring
    rw [this, norm_mul, Complex.norm_real, hside, Real.norm_of_nonpos (by
      have : 0 ≤ v / (u + v) := by positivity
      linarith)]
    field_simp
  -- the arm at the mark
  set W := N.linkIter F₀.labs.1 (R.lab Y₀) m
  have aA := harm m (ell F₀ j) hAx
  have aB := harm m (ell F₀ (j + 1)) hBx
  rw [hmA] at aA
  rw [hmB] at aB
  simp only [ht] at aA aB
  rw [mink_comm (R.vec (ell F₀ j)), tA] at aA
  rw [tB] at aB
  change -mink (R.vec W) (R.vec (ell F₀ j)) ≤ a ^ 2 * u ^ 2 at aA
  change -mink (R.vec W) (R.vec (ell F₀ (j + 1))) ≤ bb ^ 2 * v ^ 2 at aB
  have hAB : -mink (R.vec (ell F₀ j)) (R.vec (ell F₀ (j + 1))) = (a * bb * (u + v)) ^ 2 := by
    rw [tC, ← hcuv]
  have hWA : ell F₀ j ≠ W := by
    intro e
    rw [← e, hAB] at aB
    exact gapB ha1 hb1 hu0 hv0 aB
  have hWB : ell F₀ (j + 1) ≠ W := by
    intro e
    rw [← e, mink_comm, hAB] at aA
    exact gapA ha1 hb1 hu0 hv0 aA
  have hK := mult_cmp hN hP hL hM hWA hWB
  rw [hAB] at hK
  have hW1 : 0 ≤ -mink (R.vec W) (R.vec (ell F₀ j)) := by
    have := neg_mink_pos R hWA.symm; linarith
  have hW2 : 0 ≤ -mink (R.vec W) (R.vec (ell F₀ (j + 1))) := by
    have := neg_mink_pos R hWB.symm; linarith
  have h9 : (a * bb * (u + v)) ^ 2 ≤ (a * bb * (3 * (u * v))) ^ 2 := by
    calc (a * bb * (u + v)) ^ 2 ≤ 9 * (-mink (R.vec W) (R.vec (ell F₀ j)) * -mink (R.vec W) (R.vec (ell F₀ (j + 1))))
          := hK
      _ ≤ 9 * (a ^ 2 * u ^ 2 * (bb ^ 2 * v ^ 2)) := by
          have := mul_le_mul aA aB hW2 (by positivity)
          linarith
      _ = (a * bb * (3 * (u * v))) ^ 2 := by ring
  have hpos : 0 < a * bb := by positivity
  have h10 : a * bb * (u + v) ≤ a * bb * (3 * (u * v)) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h9
  exact le_of_mul_le_mul_left h10 hpos

/-! ## The largest corner at a unit edge -/

/-- `r ≥ 1` with `r² − 3r + 1 > 0`, and `r ≤ H`: then `H² − 3H + 1 > 0` and `H > 5/2`. -/
theorem golden_up {r H : ℝ} (hr1 : 1 ≤ r) (hr : 0 < r ^ 2 - 3 * r + 1) (hH : r ≤ H) :
    0 < H ^ 2 - 3 * H + 1 ∧ 5 / 2 < H := by
  have h3 : 5 / 2 < r := by nlinarith
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hH) (show 0 ≤ H + r - 3 by linarith)], by linarith⟩

/-- The corner `b/c` at the unit edge of a positive face: `b ≥ c` gives `b/c ≥ 1`, `(b/c)² − 3(b/c) + 1 > 0`. -/
theorem ratio_golden {b c : ℤ} (hc : 0 < c) (hcb : c ≤ b) (hd : 0 < 1 + b ^ 2 + c ^ 2 - 3 * b * c) :
    1 ≤ (b : ℝ) / c ∧ 0 < ((b : ℝ) / c) ^ 2 - 3 * ((b : ℝ) / c) + 1 := by
  have h0 : 0 ≤ b ^ 2 - 3 * b * c + c ^ 2 := by linarith
  have hg : 0 < b ^ 2 - 3 * b * c + c ^ 2 := lt_of_le_of_ne h0 (Ne.symm (no_golden hc))
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hgr : (0 : ℝ) < ((b ^ 2 - 3 * b * c + c ^ 2 : ℤ) : ℝ) := by exact_mod_cast hg
  refine ⟨(one_le_div hcr).2 (by exact_mod_cast hcb), ?_⟩
  have e : ((b : ℝ) / c) ^ 2 - 3 * ((b : ℝ) / c) + 1 = ((b ^ 2 - 3 * b * c + c ^ 2 : ℤ) : ℝ) / (c : ℝ) ^ 2 := by
    push_cast; field_simp
  rw [e]; positivity

/-- A corner `a/c` and the drop `c/a` of the neighbouring face cannot be `≤ H` and `≤ 3 − H`. -/
theorem recip_false {a c H : ℝ} (ha : 0 < a) (hc : 0 < c) (h1 : c / a ≤ 3 - H) (h2 : a / c ≤ H)
    (hH : 0 < H ^ 2 - 3 * H + 1) : False := by
  rw [div_le_iff₀ ha] at h1
  rw [div_le_iff₀ hc] at h2
  have h3 : 0 ≤ 3 - H := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 h3, mul_pos hc hH]

/-- **The largest corner at an end of a unit edge**, over the faces of `T`. -/
theorem max_corner {t₀ : Fin N.V × Fin N.V × Fin N.V} (ht₀ : t₀ ∈ R.T) {i₀ : ℕ} (hi₀ : i₀ < 3)
    (h₀ : tlam R t₀ i₀ = 1) :
    ∃ t ∈ R.T, ∃ j < 3, (tlam R t j = 1 ∨ tlam R t (j + 2) = 1) ∧
      ∀ t' ∈ R.T, ∀ j' : ℕ, (tlam R t' j' = 1 ∨ tlam R t' (j' + 2) = 1) →
        (tlam R t' (j' + 1) : ℝ) / ((tlam R t' j' : ℝ) * tlam R t' (j' + 2)) ≤
          (tlam R t (j + 1) : ℝ) / ((tlam R t j : ℝ) * tlam R t (j + 2)) := by
  set S := (R.T.toFinset ×ˢ range 3).filter (fun p => tlam R p.1 p.2 = 1 ∨ tlam R p.1 (p.2 + 2) = 1) with hS
  have hne : S.Nonempty := ⟨(t₀, i₀), by simp [S, ht₀, hi₀, h₀]⟩
  obtain ⟨⟨t, j⟩, hp, hmax⟩ := S.exists_max_image
    (fun p => (tlam R p.1 (p.2 + 1) : ℝ) / ((tlam R p.1 p.2 : ℝ) * tlam R p.1 (p.2 + 2))) hne
  simp only [S, mem_filter, mem_product, List.mem_toFinset, mem_range] at hp
  refine ⟨t, hp.1.1, j, hp.1.2, hp.2, fun t' ht' j' hc => ?_⟩
  have e0 : tlam R t' (j' % 3) = tlam R t' j' := by simpa using tlam_mod_add (R := R) t' j' 0
  have e1 := tlam_mod_add (R := R) t' j' 1
  have e2 := tlam_mod_add (R := R) t' j' 2
  have h := hmax (t', j' % 3) (by
    simp only [S, mem_filter, mem_product, List.mem_toFinset, mem_range]
    rw [e0, e2]; exact ⟨⟨ht', Nat.mod_lt _ (by norm_num)⟩, hc⟩)
  simp only at h
  rw [e0, e1, e2] at h
  exact h

/-! ## The two ends of the unit edge -/

/-- **The unit edge at the near end** (nw2920 §1): the mark three beyond `H`'s side. -/
theorem near_false (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 1 / 2 < q)
    (hq1 : q < 1) {H : ℝ}
    (hHmax : ∀ t' ∈ R.T, ∀ j' : ℕ, (tlam R t' j' = 1 ∨ tlam R t' (j' + 2) = 1) →
      (tlam R t' (j' + 1) : ℝ) / ((tlam R t' j' : ℝ) * tlam R t' (j' + 2)) ≤ H)
    (hH : 0 < H ^ 2 - 3 * H + 1) (hH5 : 5 / 2 < H) {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) {j : ℕ}
    (hA : tlam R t j = 1) (hcH : (tlam R t (j + 1) : ℝ) / ((tlam R t j : ℝ) * tlam R t (j + 2)) = H) : False := by
  classical
  set F : TFace R := TFace.ofT t ht j with hFdef
  obtain ⟨Y₀, hXY, h0, h1⟩ := exists_aligned F
  have hs0 := (unit_near F hXY h0 h1 hA).1
  have hd0 : fanB F Y₀ 0 - fanB F Y₀ 1 = H := by rw [face_drop F hXY]; exact hcH
  have hanti : Antitone (fanB F Y₀) := (strictAnti_nat_of_succ_lt (fanB_lt F hXY)).antitone
  have hdeg := corner_le_deg hN hP F hXY h0 0
  rw [zero_add] at hdeg
  have hper := fanB_period F hXY 0
  rw [zero_add] at hper
  have hHlt := corner_lt_low hN hP hL hM hmin hq hq1 ht j
  rw [hcH] at hHlt
  have hex : ∃ k, (3 : ℝ) < -fanB F Y₀ k := ⟨nper R F.labs.1, by rw [hper]; linarith⟩
  have hj'1 : (3 : ℝ) < -fanB F Y₀ (Nat.find hex) := Nat.find_spec hex
  have hj'2 : 2 ≤ Nat.find hex := by
    by_contra hlt
    rcases (show Nat.find hex = 0 ∨ Nat.find hex = 1 by omega) with e | e <;> rw [e] at hj'1 <;> linarith
  obtain ⟨j1, hj1⟩ : ∃ j1, Nat.find hex = j1 + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hm1 : ¬ (3 : ℝ) < -fanB F Y₀ j1 := Nat.find_min hex (by omega)
  rw [hj1] at hj'1
  have hj1H : fanB F Y₀ j1 ≤ -H := by have := hanti (show 1 ≤ j1 by omega); linarith
  rcases (not_lt.1 hm1).lt_or_eq with hlt | heq
  · -- the mark inside a side
    have hK := dropped_K hN hP hL hM F hXY h0 (j := j1) (m := 3) (by push_cast; exact hlt) (by push_cast; exact hj'1)
    push_cast at hK
    have hc := corner_lt_low hN hP hL hM hmin hq hq1 (fseq F j1).mem (fseq F j1).i
    rw [← fan_drop F hXY j1] at hc
    exact k_false (by linarith) (by linarith) hK (by linarith) hH (by linarith) (Or.inl (by linarith))
  · -- a unit neighbour at the mark
    have hj1' : j1 ≠ 1 := by rintro rfl; linarith
    obtain ⟨k, rfl⟩ : ∃ k, j1 = k + 1 := ⟨j1 - 1, by omega⟩
    have hu := unit_of_int F hXY (j := k + 1) (m := 3) (by push_cast; linarith)
    have hfar := far_unit F k hu
    have hkH : fanB F Y₀ k ≤ -H := by have := hanti (show 1 ≤ k by omega); linarith
    set G := fseq F k with hG
    have hc := hHmax G.t G.mem (G.i + 2) (Or.inl hfar)
    have e3 : tlam R G.t (G.i + 2 + 1) = tlam R G.t G.i := tlam_add_three R G.t G.i
    have e4 : tlam R G.t (G.i + 2 + 2) = tlam R G.t (G.i + 1) := tlam_add_three R G.t (G.i + 1)
    rw [e3, e4, hfar, Int.cast_one, one_mul] at hc
    have hd := fan_drop F hXY k
    rw [← hG, hfar, Int.cast_one, mul_one] at hd
    have ha : (0 : ℝ) < tlam R G.t G.i := by exact_mod_cast tlam_pos R G.mem G.i
    have hc' : (0 : ℝ) < tlam R G.t (G.i + 1) := by exact_mod_cast tlam_pos R G.mem (G.i + 1)
    exact recip_false ha hc' (by rw [← hd]; linarith) hc hH

/-- **The unit edge at the far end** (nw2920 §1): the mark three beyond the integer end of `H`'s side. -/
theorem far_false (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 1 / 2 < q)
    (hq1 : q < 1) {H : ℝ}
    (hHmax : ∀ t' ∈ R.T, ∀ j' : ℕ, (tlam R t' j' = 1 ∨ tlam R t' (j' + 2) = 1) →
      (tlam R t' (j' + 1) : ℝ) / ((tlam R t' j' : ℝ) * tlam R t' (j' + 2)) ≤ H)
    (hH : 0 < H ^ 2 - 3 * H + 1) (hH5 : 5 / 2 < H) {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) {j : ℕ}
    (hB : tlam R t (j + 2) = 1) (hcH : (tlam R t (j + 1) : ℝ) / ((tlam R t j : ℝ) * tlam R t (j + 2)) = H) :
    False := by
  classical
  set F : TFace R := TFace.ofT t ht j with hFdef
  obtain ⟨Y₀, hXY, h0, h1⟩ := exists_aligned F
  have hl := (unit_far F hXY hB).1
  have hd0 : fanB F Y₀ 0 - fanB F Y₀ 1 = H := by rw [face_drop F hXY]; exact hcH
  have hanti : Antitone (fanB F Y₀) := (strictAnti_nat_of_succ_lt (fanB_lt F hXY)).antitone
  have hdeg := corner_le_deg hN hP F hXY h0 0
  rw [zero_add] at hdeg
  have hper := fanB_period F hXY 0
  rw [zero_add] at hper
  have hHlt := corner_lt_low hN hP hL hM hmin hq hq1 ht j
  rw [hcH] at hHlt
  -- the vertex has degree six
  have hd6 : (N.deg F.labs.1 : ℝ) = 6 := by
    have h5 : (5 : ℝ) < N.deg F.labs.1 := by linarith
    have h5' : 5 < N.deg F.labs.1 := by exact_mod_cast h5
    have := (deg_le_maxDeg F.labs.1).trans hM
    have e : N.deg F.labs.1 = 6 := by omega
    rw [e]; norm_num
  rw [hd6] at hper
  -- the integer end of `H`'s side
  have hlpos : (0 : ℝ) < (det2 Y₀ F.pts.2.2 : ℝ) := by linarith
  have hl0 : 0 ≤ det2 Y₀ F.pts.2.2 := by exact_mod_cast hlpos.le
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = det2 Y₀ F.pts.2.2 := ⟨_, Int.toNat_of_nonneg hl0⟩
  have hnr : (n : ℝ) = -fanB F Y₀ 1 := by rw [hl, ← hn, Int.cast_natCast]
  have hw : ((n + 3 : ℕ) : ℝ) < -fanB F Y₀ (nper R F.labs.1) := by push_cast; rw [hper]; linarith
  have hex : ∃ k, ((n + 3 : ℕ) : ℝ) < -fanB F Y₀ k := ⟨_, hw⟩
  have hj'1 : ((n + 3 : ℕ) : ℝ) < -fanB F Y₀ (Nat.find hex) := Nat.find_spec hex
  have hj'n : Nat.find hex ≤ nper R F.labs.1 := Nat.find_min' hex hw
  have hj'2 : 2 ≤ Nat.find hex := by
    by_contra hlt
    rcases (show Nat.find hex = 0 ∨ Nat.find hex = 1 by omega) with e | e <;> rw [e] at hj'1 <;> push_cast at hj'1 <;>
      linarith
  obtain ⟨j1, hj1⟩ : ∃ j1, Nat.find hex = j1 + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hm1 : ¬ ((n + 3 : ℕ) : ℝ) < -fanB F Y₀ j1 := Nat.find_min hex (by omega)
  have hv : -fanB F Y₀ (j1 + 1) ≤ 6 - fanB F Y₀ 0 := by
    have := hanti (show j1 + 1 ≤ nper R F.labs.1 by omega); linarith
  rw [hj1] at hj'1
  push_cast at hj'1 hm1
  rcases (not_lt.1 hm1).lt_or_eq with hlt | heq
  · -- the mark inside a side
    have hK := dropped_K hN hP hL hM F hXY h0 (j := j1) (m := n + 3) (by push_cast; exact hlt)
      (by push_cast; exact hj'1)
    push_cast at hK
    have hc := corner_lt_low hN hP hL hM hmin hq hq1 (fseq F j1).mem (fseq F j1).i
    rw [← fan_drop F hXY j1] at hc
    exact k_false (by linarith) (by linarith) hK (by linarith) hH (by linarith) (Or.inr (by linarith))
  · -- a unit neighbour at the mark
    have hu := unit_of_int F hXY (j := j1) (m := ((n + 3 : ℕ) : ℤ)) (by push_cast; linarith)
    set G := fseq F j1 with hG
    have e3 : tlam R G.t (G.i + 1 + 2) = tlam R G.t G.i := tlam_add_three R G.t G.i
    have hc := hHmax G.t G.mem (G.i + 1) (Or.inr (by rw [e3]; exact hu))
    have e2 : tlam R G.t (G.i + 1 + 1) = tlam R G.t (G.i + 2) := rfl
    rw [e2, e3, hu, Int.cast_one, mul_one] at hc
    have hd := fan_drop F hXY j1
    rw [← hG, hu, Int.cast_one, one_mul] at hd
    have hb : (0 : ℝ) < tlam R G.t (G.i + 2) := by exact_mod_cast tlam_pos R G.mem (G.i + 2)
    have hc' : (0 : ℝ) < tlam R G.t (G.i + 1) := by exact_mod_cast tlam_pos R G.mem (G.i + 1)
    exact recip_false hb hc' (by rw [← hd]; linarith) hc hH

/-! ## All faces are Markov -/

/-- **All faces are Markov** (nw2920 §1): with `q` the least `−⟨u, v⟩` and `1/2 < q < 1`, every face of `T` has
zero defect. -/
theorem all_markov (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 1 / 2 < q) (hq1 : q < 1) : ∀ t ∈ R.T, defectT R t = 0 := by
  rcases exists_nonneg R hN hE with ⟨t₀, ht₀, hpos⟩ | h
  swap
  · exact h
  exfalso
  obtain ⟨i₀, hi₀, h₀⟩ := unit_edge_low hN hP hL hM hmin hq hq1 ht₀ hpos.le
  obtain ⟨t, ht, j, -, hc, hmax⟩ := max_corner ht₀ hi₀ h₀
  have hdef := defect_at (R := R) (t := t₀) hi₀
  rw [h₀] at hdef
  simp only [defect] at hdef
  have hd : 0 < 1 + tlam R t₀ (i₀ + 1) ^ 2 + tlam R t₀ (i₀ + 2) ^ 2 - 3 * tlam R t₀ (i₀ + 1) * tlam R t₀ (i₀ + 2) := by
    linarith
  have hb0 := tlam_pos R ht₀ (i₀ + 1)
  have hc0 := tlam_pos R ht₀ (i₀ + 2)
  have hgold : 0 < ((tlam R t (j + 1) : ℝ) / ((tlam R t j : ℝ) * tlam R t (j + 2))) ^ 2 -
      3 * ((tlam R t (j + 1) : ℝ) / ((tlam R t j : ℝ) * tlam R t (j + 2))) + 1 ∧
      5 / 2 < (tlam R t (j + 1) : ℝ) / ((tlam R t j : ℝ) * tlam R t (j + 2)) := by
    rcases le_total (tlam R t₀ (i₀ + 2)) (tlam R t₀ (i₀ + 1)) with hcb | hbc
    · obtain ⟨r1, rg⟩ := ratio_golden hc0 hcb hd
      have hr := hmax t₀ ht₀ i₀ (Or.inl h₀)
      rw [h₀, Int.cast_one, one_mul] at hr
      exact golden_up r1 rg hr
    · obtain ⟨r1, rg⟩ := ratio_golden hb0 hbc (by linarith)
      have e3 : tlam R t₀ (i₀ + 1 + 2) = tlam R t₀ i₀ := tlam_add_three R t₀ i₀
      have hr := hmax t₀ ht₀ (i₀ + 1) (Or.inr (by rw [e3]; exact h₀))
      have e2 : tlam R t₀ (i₀ + 1 + 1) = tlam R t₀ (i₀ + 2) := rfl
      rw [e2, e3, h₀, Int.cast_one, mul_one] at hr
      exact golden_up r1 rg hr
  rcases hc with hA | hB
  · exact near_false hN hP hL hM hmin hq hq1 hmax hgold.1 hgold.2 ht hA rfl
  · exact far_false hN hP hL hM hmin hq hq1 hmax hgold.1 hgold.2 ht hB rfl

end Net

end

end IdealPrime
