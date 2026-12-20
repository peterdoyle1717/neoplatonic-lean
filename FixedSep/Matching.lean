import FixedSep.OuterFan

/-!
# E1c, packet 4: matching

About a cone point `o` of degree `d ≤ 6`, `p = 6/d`, the point `P` of `C_d` has the regular coordinate
`coneU d P = conePt d P / p`, of norm `r^p/p`, `r = coneR P`; the map `Zc u = f (coneChart o (p u))` carries it to `f`
at `P`'s label. Through the cone chart's centred form, `‖Zc′(coneU P)‖ = ‖Z′‖ r^{1−p}` with `Z′` read in the vertex
chart of the label, so there `q_out = ½ log ‖Zc′(coneU P)‖ + ((p − 1)/2) log r`, and a corner row `q + c` carried to
the net, minus `q_out`, is `matchDiff P + c`, `matchDiff = q − ((p − 1)/2) log r − ½ log ‖Zc′ ∘ coneU‖`. Along an
edge the first part moves by at most the corner row's tail `C log³r/r²`. Neighbouring regular coordinates are at most
`(r + 1)^{p−1}` apart, so on the injective disc of radius `T` the second part moves by at most
`2 (r + 1)^{p−1}/(T − r^p/p − (r + 1)^{p−1})` (`Bieber.abs_log_norm_deriv_sub_le`). Paths up along `n_1` and around
the rings along `n_3` bound the variation over the points of levels `L₁` to `L₂` by `L₂ − L₁ + d L₂` edge bounds.

The levels `L₁, L₂` and the radius `T` are explicit; their choice in terms of `K` is left to packets 5 and 6. The
math desk's note 1 on E1c's plan: E1c's departures from fixed-base §4 make the cones' share of `e`
`O(K^{−1/4} log³K)`, not the proof's `K^{−1/2} log³K`, so the Lean proof gives `e → 0`, not the proof's rate.

* `coneU`, `norm_coneU`, `coneU_add_deg`, `one_le_coneNbr`, `coneR_pos`, `norm_coneU_nbr_sub_le`: the regular
  coordinate, and its step along an edge (the mean value inequality for `w^p` on a side of the face's picture);
* `abs_log_norm_deriv_sub_le_ball`, `matchDiff`, `matchDiff_add_deg`, `abs_matchDiff_nbr_sub_le`: the edge bound;
* `ringPt`, `ringPt_fst_pos`, `ringPt_level`, `coneNbr_three_ringPt`, `abs_sub_ringPt_le`, `abs_sub_radial_le`,
  `eq_mod_of_add_deg`, `ringPt_eq`, `abs_sub_level_le`, `abs_sub_le_of_annulus`: paths in an annulus of `C_d`;
* `matchEta`, `matchDiff_bounds`: the bounds on the cone;
* `coneExp_mul_coneU`, `coneChart_coneU`, `norm_deriv_coneU`, `qOut_coneLab`, `coneRow_sub_qOut`: on the net, at
  labels;
* `match_of_flatSep`: under flat separation, for a prime 6-net whose cone points are `s ≥ 328050` apart, `K = s/50`,
  `T = ρ^p/p`, `ρ = 2K − 162` (`outer_hyps_of_flatSep`, `net_discs`).
-/

set_option autoImplicit false

namespace FixedSep.Matching

noncomputable section

open FixedSep Net Complex Metric Set Fin.NatCast Seam LatChart LatDev ConeChart ConeLab CornerRow ConeNet OuterFan
open scoped Real ComplexConjugate

/-! ## The regular coordinate of a point of the cone -/

/-- The regular coordinate of the point `P` of `C_d`: `conePt d P / p`, `p = 6/d`. -/
def coneU (d : ℕ) (P : ConeLabel) : ℂ := conePt d P / ((6 / d : ℝ) : ℂ)

theorem norm_coneU {d : ℕ} (hd : 0 < d) (P : ConeLabel) :
    ‖coneU d P‖ = coneR P ^ (6 / d : ℝ) / (6 / d) := by
  have hp : (0 : ℝ) < 6 / d := by positivity
  unfold coneU
  rw [norm_div, norm_conePt, Complex.norm_real, Real.norm_of_nonneg hp.le]

theorem coneU_add_deg {d : ℕ} (hd : 0 < d) (k a b : ℕ) : coneU d (k + d, a, b) = coneU d (k, a, b) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold coneU conePt
  congr 2
  refine cexp_angle_eq 1 ?_
  push_cast
  field_simp

/-- A neighbour of a point off the apex of level at least `2` is off the apex. -/
theorem one_le_coneNbr {d : ℕ} {P : ConeLabel} (ha : 1 ≤ P.2.1) (hl : 2 ≤ P.2.1 + P.2.2) (j : Fin 6) :
    1 ≤ (coneNbr d j P).2.1 := by
  by_contra hc
  obtain ⟨-, hP, -⟩ := coneNbr_apex ha (by omega : (coneNbr d j P).2.1 = 0)
  rw [hP] at hl
  simp at hl

theorem coneR_pos {P : ConeLabel} (ha : 1 ≤ P.2.1) : 0 < coneR P := by
  have h := level_le_coneR P
  have h3 : 0 < √3 := by positivity
  have hl : (1 : ℝ) ≤ ((P.2.1 + P.2.2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ P.2.1 + P.2.2)
  nlinarith

/-- **The step of the regular coordinate**: neighbours `P`, `n_j P` of `C_d`, both off the apex, `d ≤ 6`, have
regular coordinates at most `(r + 1)^{p − 1}` apart, `r = coneR P`, `p = 6/d` (the mean value inequality for `w^p`
along a side of the face's picture). -/
theorem norm_coneU_nbr_sub_le {d : ℕ} (hd : 0 < d) (hd6 : d ≤ 6) {P : ConeLabel} (ha : 1 ≤ P.2.1) (j : Fin 6)
    (ha' : 1 ≤ (coneNbr d j P).2.1) :
    ‖coneU d (coneNbr d j P) - coneU d P‖ ≤ (coneR P + 1) ^ (6 / d - 1 : ℝ) := by
  obtain ⟨C, hC, W, hWs, hW01, -, hW1, hWn, hpic⟩ := exists_face_picture hd ha j
  have hπ := Real.pi_pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (0 : ℝ) < 6 / d := by positivity
  have hp1 : (1 : ℝ) ≤ 6 / d := by
    rw [le_div_iff₀ hd0, one_mul]
    exact_mod_cast hd6
  have hp0 : ((6 / d : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  have e0 := hpic 0
  have e1 := hpic 1
  simp only [coneFace, corner_zero, corner_one] at e0 e1
  have hne : ∀ Q : ConeLabel, 1 ≤ Q.2.1 → ∀ i, conePt d Q = C * W i ^ ((6 / d : ℝ) : ℂ) → 1 ≤ ‖W i‖ := by
    intro Q hQ i he
    rcases hW01 i with h0 | h1
    · exfalso
      have hn := norm_conePt d Q
      rw [he, h0, zero_cpow hp0, mul_zero, norm_zero] at hn
      exact (Real.rpow_pos_of_pos (coneR_pos hQ) _).ne' hn.symm
    · exact h1
  have hW0n := hne P ha 0 e0
  have hW1n := hne _ ha' 1 e1
  have h0seg := zero_not_mem_segment hW0n hW1n hW1.le
  have hseg : ∀ z ∈ segment ℝ (W 0) (W 1), z ∈ slitPlane ∧ ‖z‖ ≤ coneR P + 1 := by
    intro z hz
    have hzs := (convex_sec (π / 3)).segment_subset (hWs 0) (hWs 1) hz
    have hz0 : z ≠ 0 := fun e => h0seg (e ▸ hz)
    refine ⟨mem_slitPlane_iff_arg.2 ⟨fun e => ?_, hz0⟩, ?_⟩
    · have := (arg_mem_of_mem_sec (by positivity) hzs).2
      rw [e] at this
      linarith
    · exact mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) (coneR P + 1)).segment_subset
        (mem_closedBall_zero_iff.2 (hWn 0)) (mem_closedBall_zero_iff.2 (hWn 1)) hz)
  have hmv : ‖W 1 ^ ((6 / d : ℝ) : ℂ) - W 0 ^ ((6 / d : ℝ) : ℂ)‖ ≤
      6 / d * (coneR P + 1) ^ (6 / d - 1 : ℝ) * ‖W 1 - W 0‖ := by
    refine (convex_segment (W 0) (W 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℂ => x ^ ((6 / d : ℝ) : ℂ))
      (f' := fun z => ((6 / d : ℝ) : ℂ) * z ^ ((6 / d - 1 : ℝ) : ℂ)) (fun z hz => ?_) (fun z hz => ?_)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    · have h1 := (hasStrictDerivAt_cpow_const (c := ((6 / d : ℝ) : ℂ)) (hseg z hz).1).hasDerivAt
      rw [show ((6 / d : ℝ) : ℂ) - 1 = ((6 / d - 1 : ℝ) : ℂ) by push_cast; ring] at h1
      exact h1.hasDerivWithinAt
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le, norm_cpow_real]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hseg z hz).2 (by linarith)) hp.le
  rw [hW1, mul_one] at hmv
  have e : coneU d (coneNbr d j P) - coneU d P =
      C * (W 1 ^ ((6 / d : ℝ) : ℂ) - W 0 ^ ((6 / d : ℝ) : ℂ)) / ((6 / d : ℝ) : ℂ) := by
    unfold coneU
    rw [e0, e1]
    ring
  rw [e, norm_div, norm_mul, hC, one_mul, Complex.norm_real, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
  linarith

/-! ## The log-derivative between two points of a disc -/

/-- **`Bieber.abs_log_norm_deriv_sub_le` on a ball about `0`**: if `Z` is differentiable and injective on
`ball 0 T` and `‖u‖ + ‖v − u‖ < T`, then `|log ‖Z′ v‖ − log ‖Z′ u‖| ≤ 4 ‖v − u‖/(T − ‖u‖ − ‖v − u‖)`. -/
theorem abs_log_norm_deriv_sub_le_ball {Z : ℂ → ℂ} {T : ℝ} (hZ : DifferentiableOn ℂ Z (ball 0 T))
    (hinj : InjOn Z (ball 0 T)) {u v : ℂ} (huv : ‖u‖ + ‖v - u‖ < T) :
    |Real.log ‖deriv Z v‖ - Real.log ‖deriv Z u‖| ≤ 4 * ‖v - u‖ / (T - ‖u‖ - ‖v - u‖) := by
  have hsub : ball u (T - ‖u‖) ⊆ ball 0 T :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  exact Bieber.abs_log_norm_deriv_sub_le (hZ.mono hsub) (hinj.mono hsub) (x := u) (y := v) (by linarith)

/-! ## The row minus the outer trial on the cone -/

/-- The row `q` minus the outer trial at the point `P` of `C_d`, up to the row's constant:
`q P − ((p − 1)/2) log r − ½ log ‖Z′ (u₀ P)‖`, with `Z` the uniformizer in the regular coordinate
(`coneRow_sub_qOut`). -/
def matchDiff (d : ℕ) (q : ConeLabel → ℝ) (Z : ℂ → ℂ) (P : ConeLabel) : ℝ :=
  cornerDev d q P - Real.log ‖deriv Z (coneU d P)‖ / 2

theorem matchDiff_add_deg {d : ℕ} (hd : 0 < d) {q : ConeLabel → ℝ}
    (hq : ∀ k a b, q (k + d, a, b) = q (k, a, b)) (Z : ℂ → ℂ) (k a b : ℕ) :
    matchDiff d q Z (k + d, a, b) = matchDiff d q Z (k, a, b) := by
  simp only [matchDiff, cornerDev, coneR, coneU_add_deg hd, hq]

/-- **The edge bound** for `matchDiff`, from the corner row's tail and the log-derivative bound on the disc of radius
`T` in the regular coordinate. -/
theorem abs_matchDiff_nbr_sub_le {d : ℕ} (hd : 0 < d) (hd6 : d ≤ 6) {q : ConeLabel → ℝ} {C r₁ : ℝ}
    (htail : ∀ P : ConeLabel, 1 ≤ P.2.1 → r₁ ≤ coneR P → ∀ j : Fin 6,
      |cornerDev d q (coneNbr d j P) - cornerDev d q P| ≤ C * Real.log (coneR P) ^ 3 / coneR P ^ 2)
    {Z : ℂ → ℂ} {T : ℝ} (hZ : DifferentiableOn ℂ Z (ball 0 T)) (hinj : InjOn Z (ball 0 T))
    {P : ConeLabel} (ha : 1 ≤ P.2.1) (hr₁ : r₁ ≤ coneR P) (j : Fin 6) (ha' : 1 ≤ (coneNbr d j P).2.1)
    (hT : coneR P ^ (6 / d : ℝ) / (6 / d) + (coneR P + 1) ^ (6 / d - 1 : ℝ) < T) :
    |matchDiff d q Z (coneNbr d j P) - matchDiff d q Z P| ≤
      C * Real.log (coneR P) ^ 3 / coneR P ^ 2 + 2 * (coneR P + 1) ^ (6 / d - 1 : ℝ) /
        (T - coneR P ^ (6 / d : ℝ) / (6 / d) - (coneR P + 1) ^ (6 / d - 1 : ℝ)) := by
  set B := (coneR P + 1) ^ (6 / d - 1 : ℝ) with hB
  set U := coneR P ^ (6 / d : ℝ) / (6 / d) with hU
  set δ := ‖coneU d (coneNbr d j P) - coneU d P‖ with hδ
  have hstep : δ ≤ B := norm_coneU_nbr_sub_le hd hd6 ha j ha'
  have hnu : ‖coneU d P‖ = U := norm_coneU hd P
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hlog := abs_log_norm_deriv_sub_le_ball hZ hinj (u := coneU d P) (v := coneU d (coneNbr d j P))
    (by rw [hnu]; linarith)
  rw [hnu] at hlog
  have ht := htail P ha hr₁ j
  have hc : 0 < T - U - B := by linarith
  have h2 : 4 * δ / (T - U - δ) / 2 ≤ 2 * B / (T - U - B) := by
    rw [div_div, div_le_div_iff₀ (by nlinarith) hc]
    nlinarith [mul_le_mul_of_nonneg_right hstep (by linarith : (0 : ℝ) ≤ T - U)]
  have e : matchDiff d q Z (coneNbr d j P) - matchDiff d q Z P =
      (cornerDev d q (coneNbr d j P) - cornerDev d q P) -
        (Real.log ‖deriv Z (coneU d (coneNbr d j P))‖ - Real.log ‖deriv Z (coneU d P)‖) / 2 := by
    unfold matchDiff
    ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ht ?_)
  rw [abs_div, abs_two]
  calc _ ≤ 4 * δ / (T - U - δ) / 2 := by gcongr
    _ ≤ _ := h2

/-! ## Paths in an annulus of the cone -/

/-- The point of ring index `n` at level `ℓ`: `(n / ℓ, ℓ − n % ℓ, n % ℓ)`. -/
def ringPt (ℓ n : ℕ) : ConeLabel := (n / ℓ, ℓ - n % ℓ, n % ℓ)

theorem ringPt_fst_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) : 1 ≤ (ringPt ℓ n).2.1 := by
  have := Nat.mod_lt n hℓ
  simp only [ringPt]
  omega

theorem ringPt_level {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) : (ringPt ℓ n).2.1 + (ringPt ℓ n).2.2 = ℓ := by
  have := Nat.mod_lt n hℓ
  simp only [ringPt]
  omega

/-- The step `n_3` moves one place around the ring. -/
theorem coneNbr_three_ringPt (d : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    coneNbr d 3 (ringPt ℓ n) = ringPt ℓ (n + 1) := by
  have hm := Nat.mod_lt n hℓ
  have hdm := Nat.mod_add_div n ℓ
  show (if 2 ≤ ℓ - n % ℓ then (n / ℓ, ℓ - n % ℓ - 1, n % ℓ + 1) else (n / ℓ + 1, n % ℓ + 1, 0)) =
    ringPt ℓ (n + 1)
  rw [show ringPt ℓ (n + 1) = ((n + 1) / ℓ, ℓ - (n + 1) % ℓ, (n + 1) % ℓ) from rfl]
  split_ifs with h
  · obtain ⟨e1, e2⟩ : (n + 1) / ℓ = n / ℓ ∧ (n + 1) % ℓ = n % ℓ + 1 :=
      (Nat.div_mod_unique hℓ).2 ⟨by omega, by omega⟩
    rw [e1, e2, Nat.sub_sub]
  · obtain ⟨e1, e2⟩ : (n + 1) / ℓ = n / ℓ + 1 ∧ (n + 1) % ℓ = 0 :=
      (Nat.div_mod_unique hℓ).2 ⟨by rw [Nat.mul_succ]; omega, by omega⟩
    rw [e1, e2, Nat.sub_zero, show n % ℓ + 1 = ℓ by omega]

theorem abs_sub_ringPt_le {d : ℕ} {F : ConeLabel → ℝ} {E : ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hE : ∀ m, |F (coneNbr d 3 (ringPt ℓ m)) - F (ringPt ℓ m)| ≤ E) (n t : ℕ) :
    |F (ringPt ℓ (n + t)) - F (ringPt ℓ n)| ≤ t * E := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := hE (n + t)
    rw [coneNbr_three_ringPt d hℓ] at h1
    calc |F (ringPt ℓ (n + (t + 1))) - F (ringPt ℓ n)|
        ≤ |F (ringPt ℓ (n + t + 1)) - F (ringPt ℓ (n + t))| +
          |F (ringPt ℓ (n + t)) - F (ringPt ℓ n)| := by
          rw [← add_assoc]
          exact abs_sub_le _ _ _
      _ ≤ E + t * E := add_le_add h1 ih
      _ = ((t + 1 : ℕ) : ℝ) * E := by push_cast; ring

theorem abs_sub_radial_le {d : ℕ} {F : ConeLabel → ℝ} {E : ℝ} (k a b t : ℕ)
    (hE : ∀ s, s < t → |F (coneNbr d 1 (k, a + s, b)) - F (k, a + s, b)| ≤ E) :
    |F (k, a + t, b) - F (k, a, b)| ≤ t * E := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := hE t (by omega)
    have e : coneNbr d 1 (k, a + t, b) = (k, a + (t + 1), b) := by
      rw [show a + (t + 1) = a + t + 1 by omega]
      rfl
    rw [e] at h1
    calc _ ≤ |F (k, a + (t + 1), b) - F (k, a + t, b)| + |F (k, a + t, b) - F (k, a, b)| :=
          abs_sub_le _ _ _
      _ ≤ E + t * E := add_le_add h1 (ih fun s hs => hE s (by omega))
      _ = ((t + 1 : ℕ) : ℝ) * E := by push_cast; ring

theorem eq_mod_of_add_deg {d : ℕ} {F : ConeLabel → ℝ} (hper : ∀ k a b, F (k + d, a, b) = F (k, a, b))
    (k a b : ℕ) : F (k % d, a, b) = F (k, a, b) := by
  have e : ∀ n r : ℕ, F (r + d * n, a, b) = F (r, a, b) := by
    intro n r
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, ← add_assoc, hper, ih]
  conv_rhs => rw [← Nat.mod_add_div k d]
  exact (e _ _).symm

theorem ringPt_eq {ℓ : ℕ} {P : ConeLabel} (ha : 1 ≤ P.2.1) (hl : P.2.1 + P.2.2 = ℓ) :
    ringPt ℓ (P.1 * ℓ + P.2.2) = P := by
  obtain ⟨k, a, b⟩ := P
  simp only at ha hl ⊢
  have hℓ : 0 < ℓ := by omega
  obtain ⟨e1, e2⟩ : (k * ℓ + b) / ℓ = k ∧ (k * ℓ + b) % ℓ = b :=
    (Nat.div_mod_unique hℓ).2 ⟨by ring, by omega⟩
  simp only [ringPt, e1, e2, Prod.mk.injEq, true_and, and_true]
  omega

/-- On one level `ℓ`, around the ring: at most `d ℓ` steps `n_3`. -/
theorem abs_sub_level_le {d : ℕ} (hd : 0 < d) {F : ConeLabel → ℝ}
    (hper : ∀ k a b, F (k + d, a, b) = F (k, a, b)) {E : ℝ} (hE0 : 0 ≤ E) {ℓ : ℕ}
    (hE : ∀ P : ConeLabel, 1 ≤ P.2.1 → P.2.1 + P.2.2 = ℓ → |F (coneNbr d 3 P) - F P| ≤ E)
    {P P' : ConeLabel} (ha : 1 ≤ P.2.1) (ha' : 1 ≤ P'.2.1) (hl : P.2.1 + P.2.2 = ℓ)
    (hl' : P'.2.1 + P'.2.2 = ℓ) :
    |F P - F P'| ≤ ((d * ℓ : ℕ) : ℝ) * E := by
  have hℓ : 1 ≤ ℓ := by omega
  have hring : ∀ m, |F (coneNbr d 3 (ringPt ℓ m)) - F (ringPt ℓ m)| ≤ E :=
    fun m => hE _ (ringPt_fst_pos hℓ m) (ringPt_level hℓ m)
  obtain ⟨k, a, b⟩ := P
  obtain ⟨k', a', b'⟩ := P'
  simp only at ha ha' hl hl'
  have hP : F (k, a, b) = F (ringPt ℓ (k % d * ℓ + b)) := by
    rw [ringPt_eq (P := (k % d, a, b)) ha hl, eq_mod_of_add_deg hper]
  have hP' : F (k', a', b') = F (ringPt ℓ (k' % d * ℓ + b')) := by
    rw [ringPt_eq (P := (k' % d, a', b')) ha' hl', eq_mod_of_add_deg hper]
  have hb : ∀ k₀ b₀ : ℕ, b₀ < ℓ → k₀ % d * ℓ + b₀ < d * ℓ := by
    intro k₀ b₀ hb₀
    have h1 : (k₀ % d + 1) * ℓ ≤ d * ℓ := Nat.mul_le_mul_right ℓ (Nat.mod_lt k₀ hd)
    rw [Nat.add_mul, one_mul] at h1
    omega
  have hn := hb k b (by omega)
  have hn' := hb k' b' (by omega)
  rw [hP, hP']
  rcases le_total (k % d * ℓ + b) (k' % d * ℓ + b') with h | h
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
    rw [ht, abs_sub_comm]
    calc _ ≤ (t : ℝ) * E := abs_sub_ringPt_le hℓ hring _ t
      _ ≤ ((d * ℓ : ℕ) : ℝ) * E := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t ≤ d * ℓ)) hE0
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
    rw [ht]
    calc _ ≤ (t : ℝ) * E := abs_sub_ringPt_le hℓ hring _ t
      _ ≤ ((d * ℓ : ℕ) : ℝ) * E := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t ≤ d * ℓ)) hE0

/-- **Paths in an annulus of `C_d`**: a function on the points of `C_d`, periodic in the sheet, whose differences
along the edges from the points off the apex of level in `[L₁, L₂]` are at most `E` varies by at most
`(L₂ − L₁ + d L₂) E` over those points: rise along `n_1` to the larger level, then walk along `n_3` around the
ring. -/
theorem abs_sub_le_of_annulus {d : ℕ} (hd : 0 < d) {F : ConeLabel → ℝ}
    (hper : ∀ k a b, F (k + d, a, b) = F (k, a, b)) {L₁ L₂ : ℕ} {E : ℝ}
    (hE : ∀ P : ConeLabel, 1 ≤ P.2.1 → L₁ ≤ P.2.1 + P.2.2 → P.2.1 + P.2.2 ≤ L₂ → ∀ j : Fin 6,
      |F (coneNbr d j P) - F P| ≤ E)
    {P P' : ConeLabel} (ha : 1 ≤ P.2.1) (ha' : 1 ≤ P'.2.1) (h1 : L₁ ≤ P.2.1 + P.2.2)
    (h2 : P.2.1 + P.2.2 ≤ L₂) (h1' : L₁ ≤ P'.2.1 + P'.2.2) (h2' : P'.2.1 + P'.2.2 ≤ L₂) :
    |F P - F P'| ≤ ((L₂ - L₁ + d * L₂ : ℕ) : ℝ) * E := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE P ha h1 h2 0)
  have key : ∀ Q Q' : ConeLabel, 1 ≤ Q.2.1 → 1 ≤ Q'.2.1 → L₁ ≤ Q.2.1 + Q.2.2 →
      Q.2.1 + Q.2.2 ≤ Q'.2.1 + Q'.2.2 → Q'.2.1 + Q'.2.2 ≤ L₂ →
      |F Q - F Q'| ≤ ((L₂ - L₁ + d * L₂ : ℕ) : ℝ) * E := by
    intro Q Q' hq hq' hl1 hle hl2
    obtain ⟨k, a, b⟩ := Q
    simp only at hq hl1 hle
    have hup : |F (k, a + (Q'.2.1 + Q'.2.2 - (a + b)), b) - F (k, a, b)| ≤
        ((Q'.2.1 + Q'.2.2 - (a + b) : ℕ) : ℝ) * E :=
      abs_sub_radial_le k a b _ fun s hs => hE _ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) 1
    have hlev : |F (k, a + (Q'.2.1 + Q'.2.2 - (a + b)), b) - F Q'| ≤
        ((d * (Q'.2.1 + Q'.2.2) : ℕ) : ℝ) * E :=
      abs_sub_level_le hd hper hE0 (fun P hP hPl => hE P hP (by omega) (by omega) 3) (by dsimp only; omega) hq'
        (by dsimp only; omega) rfl
    calc |F (k, a, b) - F Q'| ≤ |F (k, a, b) - F (k, a + (Q'.2.1 + Q'.2.2 - (a + b)), b)| +
          |F (k, a + (Q'.2.1 + Q'.2.2 - (a + b)), b) - F Q'| := abs_sub_le _ _ _
      _ ≤ ((Q'.2.1 + Q'.2.2 - (a + b) : ℕ) : ℝ) * E + ((d * (Q'.2.1 + Q'.2.2) : ℕ) : ℝ) * E := by
          rw [abs_sub_comm]
          exact add_le_add hup hlev
      _ ≤ _ := by
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ hE0
          have h3 := Nat.mul_le_mul_left d hl2
          have : Q'.2.1 + Q'.2.2 - (a + b) + d * (Q'.2.1 + Q'.2.2) ≤ L₂ - L₁ + d * L₂ := by omega
          exact_mod_cast this
  rcases le_total (P.2.1 + P.2.2) (P'.2.1 + P'.2.2) with h | h
  · exact key P P' ha ha' h1 h h2'
  · rw [abs_sub_comm]
    exact key P' P ha' ha h1' h h2

/-! ## The matching bounds on the cone -/

/-- The edge bound of `matchDiff_bounds`: `4 C log³ L₂ / (3 L₁²) + 2 (L₂ + 1)^{p − 1}/(T − L₂^p/p − (L₂ + 1)^{p − 1})`,
`p = 6/d`. -/
def matchEta (d : ℕ) (C T : ℝ) (L₁ L₂ : ℕ) : ℝ :=
  4 * C * Real.log L₂ ^ 3 / (3 * (L₁ : ℝ) ^ 2) + 2 * ((L₂ : ℝ) + 1) ^ (6 / d - 1 : ℝ) /
    (T - (L₂ : ℝ) ^ (6 / d : ℝ) / (6 / d) - ((L₂ : ℝ) + 1) ^ (6 / d - 1 : ℝ))

/-- **The matching bounds on the cone**: for a row `q`, periodic in the sheet, with the corner row's tail `C log³r/r²`
from `r₁` on, and `Z` differentiable and injective on `ball 0 T` with `T > L₂^p/p + (L₂ + 1)^{p − 1}`: on the points
off the apex of level in `[L₁, L₂]`, `L₁ ≥ 2`, `√3 L₁/2 ≥ r₁`, `matchDiff` changes by at most `η = matchEta` along
every edge, and by at most `(L₂ − L₁ + d L₂) η` between any two of them. -/
theorem matchDiff_bounds {d : ℕ} (hd : 0 < d) (hd6 : d ≤ 6) {q : ConeLabel → ℝ}
    (hper : ∀ k a b, q (k + d, a, b) = q (k, a, b)) {C r₁ : ℝ} (hC : 0 ≤ C)
    (htail : ∀ P : ConeLabel, 1 ≤ P.2.1 → r₁ ≤ coneR P → ∀ j : Fin 6,
      |cornerDev d q (coneNbr d j P) - cornerDev d q P| ≤ C * Real.log (coneR P) ^ 3 / coneR P ^ 2)
    {Z : ℂ → ℂ} {T : ℝ} (hZ : DifferentiableOn ℂ Z (ball 0 T)) (hinj : InjOn Z (ball 0 T))
    {L₁ L₂ : ℕ} (hL₁ : 2 ≤ L₁) (hr₁ : r₁ ≤ √3 / 2 * L₁)
    (hT : 0 < T - (L₂ : ℝ) ^ (6 / d : ℝ) / (6 / d) - ((L₂ : ℝ) + 1) ^ (6 / d - 1 : ℝ)) :
    (∀ P : ConeLabel, 1 ≤ P.2.1 → L₁ ≤ P.2.1 + P.2.2 → P.2.1 + P.2.2 ≤ L₂ → ∀ j : Fin 6,
        |matchDiff d q Z (coneNbr d j P) - matchDiff d q Z P| ≤ matchEta d C T L₁ L₂) ∧
      ∀ P P' : ConeLabel, 1 ≤ P.2.1 → 1 ≤ P'.2.1 → L₁ ≤ P.2.1 + P.2.2 → P.2.1 + P.2.2 ≤ L₂ →
        L₁ ≤ P'.2.1 + P'.2.2 → P'.2.1 + P'.2.2 ≤ L₂ →
        |matchDiff d q Z P - matchDiff d q Z P'| ≤ ((L₂ - L₁ + d * L₂ : ℕ) : ℝ) * matchEta d C T L₁ L₂ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (0 : ℝ) < 6 / d := by positivity
  have hp1 : (0 : ℝ) ≤ 6 / d - 1 := by
    rw [sub_nonneg, le_div_iff₀ hd0, one_mul]
    exact_mod_cast hd6
  have h3 : (0 : ℝ) < √3 := by positivity
  have h31 : (1 : ℝ) ≤ √3 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hedge : ∀ P : ConeLabel, 1 ≤ P.2.1 → L₁ ≤ P.2.1 + P.2.2 → P.2.1 + P.2.2 ≤ L₂ → ∀ j : Fin 6,
      |matchDiff d q Z (coneNbr d j P) - matchDiff d q Z P| ≤ matchEta d C T L₁ L₂ := by
    intro P ha hl1 hl2 j
    have hlv := level_le_coneR P
    have hrl := coneR_le_level P
    have hL₁' : (L₁ : ℝ) ≤ ((P.2.1 + P.2.2 : ℕ) : ℝ) := by exact_mod_cast hl1
    have hL₂' : ((P.2.1 + P.2.2 : ℕ) : ℝ) ≤ L₂ := by exact_mod_cast hl2
    have hL2 : (2 : ℝ) ≤ L₁ := by exact_mod_cast hL₁
    have hrlow : √3 / 2 * L₁ ≤ coneR P := by nlinarith [mul_le_mul_of_nonneg_left hL₁' h3.le]
    have hr1 : 1 ≤ coneR P := by nlinarith [mul_le_mul_of_nonneg_left hL2 h3.le]
    have hr0 : 0 < coneR P := by linarith
    have hrL : coneR P ≤ L₂ := hrl.trans hL₂'
    have hA : coneR P ^ (6 / d : ℝ) / (6 / d) ≤ (L₂ : ℝ) ^ (6 / d : ℝ) / (6 / d) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow hr0.le hrL hp.le) hp.le
    have hB : (coneR P + 1) ^ (6 / d - 1 : ℝ) ≤ ((L₂ : ℝ) + 1) ^ (6 / d - 1 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hp1
    have hB0 : 0 ≤ (coneR P + 1) ^ (6 / d - 1 : ℝ) := Real.rpow_nonneg (by linarith) _
    have key := abs_matchDiff_nbr_sub_le hd hd6 htail hZ hinj ha (hr₁.trans hrlow) j
      (one_le_coneNbr ha (by omega) j) (by linarith)
    refine key.trans (add_le_add ?_ ?_)
    · have hlog0 : 0 ≤ Real.log (coneR P) := Real.log_nonneg hr1
      have hlog : Real.log (coneR P) ≤ Real.log L₂ := Real.log_le_log hr0 hrL
      have hsq : 3 * (L₁ : ℝ) ^ 2 / 4 ≤ coneR P ^ 2 := by
        have := mul_self_le_mul_self (by positivity) hrlow
        nlinarith
      calc C * Real.log (coneR P) ^ 3 / coneR P ^ 2 ≤ C * Real.log L₂ ^ 3 / coneR P ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog 3) hC)
              (sq_nonneg _)
        _ ≤ C * Real.log L₂ ^ 3 / (3 * (L₁ : ℝ) ^ 2 / 4) :=
            div_le_div_of_nonneg_left (mul_nonneg hC (pow_nonneg (hlog0.trans hlog) 3)) (by positivity) hsq
        _ = 4 * C * Real.log L₂ ^ 3 / (3 * (L₁ : ℝ) ^ 2) := by field_simp
    · exact div_le_div₀ (by positivity) (by linarith) hT (by linarith)
  refine ⟨hedge, fun P P' ha ha' h1 h2 h1' h2' => ?_⟩
  exact abs_sub_le_of_annulus hd (matchDiff_add_deg hd hper Z) hedge ha ha' h1 h2 h1' h2'

/-! ## The regular coordinate on the net -/

section Net

variable {N : Net} {o : Fin N.V}

theorem coneExp_mul_coneU (h : N.IsTriSurface) (P : ConeLabel) :
    (N.coneExp o : ℂ) * coneU (N.deg o) P = conePt (N.deg o) P := by
  have h6 : ((6 / (N.deg o : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (coneExp_pos h.1 (h.2.1 o)).ne'
  unfold coneU Net.coneExp
  exact mul_div_cancel₀ _ h6

/-- In the cone chart at `o`, the point `p · coneU P`, `p = 6/deg o`, is the vertex of `P`'s label. -/
theorem coneChart_coneU (h : N.IsTriSurface) {P : ConeLabel} (hP : P.2 = (0, 0) ∨ 1 ≤ P.2.1) :
    coneChart N h.1 o (N.coneExp o * coneU (N.deg o) P) = N.vtxPt h.1 (coneLab N o P) := by
  rw [coneExp_mul_coneU h, coneChart_conePt h hP]

variable {hP : N.IsPrimeSixNet} {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} {M : ℝ}

/-- **The derivative at a label.** For `Zc u = f (coneChart o (p u))`, `‖Zc′(coneU P)‖ = ‖Z′‖ r^{1−p}` at `P`'s
label, `Z′` read in that vertex's chart and `r = coneR P`. -/
theorem norm_deriv_coneU (hU : IsUniformizer hP h₀ Z f)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o)
    (hR : ENNReal.ofReal M ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 h₀)) {P : ConeLabel} (ha : 1 ≤ P.2.1)
    (hPM : coneR P + 1 < M) :
    ‖deriv (fun u => f (coneChart N hP.1 o (N.coneExp o * u))) (coneU (N.deg o) P)‖ =
      ‖deriv (f ∘ N.chartInv hP.1 (coneLab N o P)) 0‖ * coneR P ^ (1 - N.coneExp o) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have h3 := h.2.2 o
  have hd : (3 : ℝ) ≤ N.deg o := by exact_mod_cast h3
  have hd0 : (0 : ℝ) < N.deg o := by linarith
  have hπ := Real.pi_pos
  have hp := coneExp_pos h.1 (h.2.1 o)
  have hpd := coneExp_mul_deg h o
  have hr0 := coneR_pos ha
  obtain ⟨k, a, b⟩ := P
  simp only at ha
  have hr : coneR (k, a, b) = ‖latPt (a : ℤ) (b : ℤ)‖ := rfl
  rw [hr] at hPM
  -- the lattice point `secPt 1 a b` of the labelling `k + d − 1`
  have hvφ : devLabel N o (k + N.deg o - 1) (secPt 1 a b) = coneLab N o (k, a, b) := by
    rw [show k + N.deg o - 1 = k + (N.deg o - 1) by omega]
    exact devLabel_cone_ctr hP.1 (h.2.1 o) (k, a, b)
  have hz := norm_latZ_secPt 1 a b
  have hv1 : 1 ≤ (secPt 1 a b).2 := by
    rw [(secPt_vals a b).2.1]
    simp only
    omega
  have hvint : secPt 1 a b ∈ latInt (upDiscFaces M) := mem_latInt_upDisc hv1 (by rw [hz]; exact hPM)
  have hφ := isLatChart_up h hcone hret (k + N.deg o - 1)
  have hφD := isLatChart_mono hφ (upDiscFaces_subset_upFaces M)
  have hop : ∀ w ∈ latInt (upDiscFaces M), devLabel N o (k + N.deg o - 1) (w + ustep 3) ≠
      devLabel N o (k + N.deg o - 1) (w + ustep 0) := fun w hw => hop_up h hcone hret _ hw
  have hw : latZ (secPt 1 a b) ∈ latDom (upDiscFaces M) :=
    Set.mem_iUnion₂.2 ⟨_, hvint, Metric.mem_ball_self (by positivity)⟩
  have hne : latChart hP.1 (devLabel N o (k + N.deg o - 1)) (latZ (secPt 1 a b)) ≠ N.vtxPt hP.1 h₀ := by
    intro he
    have hB : 0 < crdB (latZ (secPt 1 a b)) := by
      rw [crdB_latZ]
      exact Int.cast_pos.2 (by omega)
    have hch := edist_latChart_zero_up_le hP.1 hφ hB (by rw [hz]; linarith)
    rw [latChart_devLabel_zero hP.1, he] at hch
    have hlt : ENNReal.ofReal ‖latZ (secPt 1 a b)‖ < ENNReal.ofReal M :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith [norm_nonneg (latPt (a : ℤ) (b : ℤ))])).2
        (by rw [hz]; linarith)
    exact (lt_irrefl _) ((hR.trans hch).trans_lt hlt)
  have hlat := differentiableAt_latChart hU hφD hop hw hne
  have hnl : ‖deriv (f ∘ latChart hP.1 (devLabel N o (k + N.deg o - 1))) (latZ (secPt 1 a b))‖ =
      ‖deriv (f ∘ N.chartInv hP.1 (coneLab N o (k, a, b))) 0‖ := by
    rw [← hvφ]
    exact norm_deriv_latChart h hφD hvint (hop _ hvint) f
  -- the cone point in polar form, and its centred position
  have hzsec := latPt_mem_sec (x := (a : ℤ)) (y := (b : ℤ)) (by positivity) (by positivity)
  obtain ⟨hα0, hα1⟩ := arg_mem_of_mem_sec (by positivity) hzsec
  have hrz : 0 < ‖latPt (a : ℤ) (b : ℤ)‖ := by rw [← hr]; exact hr0
  have hcp : conePt (N.deg o) (k, a, b) = ↑(‖latPt (a : ℤ) (b : ℤ)‖ ^ N.coneExp o) *
      cexp (↑(2 * π * k / N.deg o + N.coneExp o * arg (latPt (a : ℤ) (b : ℤ))) * I) := by
    simp only [conePt, Net.coneExp]
    rw [cpow_ofReal_eq_polar, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hrot : conePt (N.deg o) (k, a, b) * cexp (-(↑((2 * k + 1) * π / N.deg o) * I)) =
      ↑(‖latPt (a : ℤ) (b : ℤ)‖ ^ N.coneExp o) *
        cexp (↑(N.coneExp o * arg (latPt (a : ℤ) (b : ℤ)) - π / N.deg o) * I) := by
    rw [hcp, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hβ1 : -(π / N.deg o) ≤ N.coneExp o * arg (latPt (a : ℤ) (b : ℤ)) - π / N.deg o := by
    have := mul_nonneg hp.le hα0
    linarith
  have hβ2 : N.coneExp o * arg (latPt (a : ℤ) (b : ℤ)) - π / N.deg o ≤ π / N.deg o := by
    have h2 : N.coneExp o * arg (latPt (a : ℤ) (b : ℤ)) ≤ 2 * π / N.deg o := by
      calc N.coneExp o * arg (latPt (a : ℤ) (b : ℤ)) ≤ N.coneExp o * (π / 3) :=
            mul_le_mul_of_nonneg_left hα1 hp.le
        _ = 2 * π / N.deg o := by unfold Net.coneExp; ring
    have e2 : 2 * π / N.deg o = 2 * (π / N.deg o) := by ring
    linarith
  have hπq : π / N.deg o < π := by
    rw [div_lt_iff₀ hd0]
    nlinarith
  have hβ : arg (conePt (N.deg o) (k, a, b) * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))) =
      N.coneExp o * arg (latPt (a : ℤ) (b : ℤ)) - π / N.deg o := by
    rw [hrot]
    exact arg_polar (Real.rpow_pos_of_pos hrz _) (by linarith) (by linarith)
  have hb1 : -(π / N.deg o) ≤ arg (conePt (N.deg o) (k, a, b) * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))) := by
    rw [hβ]
    exact hβ1
  have hb2 : arg (conePt (N.deg o) (k, a, b) * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))) ≤ π / N.deg o := by
    rw [hβ]
    exact hβ2
  have hζ0 : conePt (N.deg o) (k, a, b) ≠ 0 := by
    rw [← norm_pos_iff, norm_conePt]
    exact Real.rpow_pos_of_pos hr0 _
  have hslit : conePt (N.deg o) (k, a, b) * cexp (-(↑((2 * k + 1) * π / N.deg o) * I)) ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg]
    refine ⟨fun he => ?_, mul_ne_zero hζ0 (exp_ne_zero _)⟩
    rw [he] at hb2
    linarith
  have hdd : (N.deg o : ℝ) * (N.deg o : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hd0.ne'
  have hang : π / 2 + (N.deg o : ℝ) / 6 * (N.coneExp o * arg (latPt (a : ℤ) (b : ℤ)) - π / N.deg o) =
      π / 3 + arg (latPt (a : ℤ) (b : ℤ)) := by
    linear_combination arg (latPt (a : ℤ) (b : ℤ)) * hpd - π / 6 * hdd
  have hlz : latZ (secPt 1 a b) =
      ↑‖latPt (a : ℤ) (b : ℤ)‖ * cexp (↑(π / 3 + arg (latPt (a : ℤ) (b : ℤ))) * I) := by
    rw [latZ_secPt, show ((1 : Fin 6) : ℕ) = 1 from rfl, pow_one, ← ω_mul_polar, norm_mul_exp_arg_mul_I]
  have hc : ((N.deg o : ℂ) / 6) = (((N.deg o : ℝ) / 6 : ℝ) : ℂ) := by push_cast; ring
  have hcz : coneCen N o k (conePt (N.deg o) (k, a, b)) = latZ (secPt 1 a b) := by
    unfold coneCen
    rw [hrot, hc, polar_cpow (Real.rpow_nonneg (norm_nonneg _) _) (by linarith) (by linarith), I_mul_polar,
      ← Real.rpow_mul (norm_nonneg _), hpd, Real.rpow_one, hang, hlz]
  -- near `coneU P`, `Zc` is `f` through the labelling `k + d − 1` after the centred position
  have hmulc : ContinuousAt (fun ζ' : ℂ => ζ' * cexp (-(↑((2 * k + 1) * π / N.deg o) * I)))
      (conePt (N.deg o) (k, a, b)) := (continuous_id.mul continuous_const).continuousAt
  have hcont : ContinuousAt (fun ζ' : ℂ => arg (ζ' * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))))
      (conePt (N.deg o) (k, a, b)) :=
    (continuousAt_arg hslit).comp_of_eq hmulc rfl
  have e3 : 3 * π / N.deg o = 3 * (π / N.deg o) := by ring
  have hq : 0 < π / N.deg o := by positivity
  have hev : ∀ᶠ ζ' in nhds (conePt (N.deg o) (k, a, b)),
      arg (ζ' * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))) ∈
        Set.Ioo (-(3 * π / N.deg o)) (3 * π / N.deg o) :=
    hcont.eventually_mem (isOpen_Ioo.mem_nhds ⟨by rw [e3]; linarith, by rw [e3]; linarith⟩)
  rw [← coneExp_mul_coneU h (k, a, b)] at hev
  have hmc : Continuous (fun u : ℂ => (N.coneExp o : ℂ) * u) := continuous_const.mul continuous_id
  have hloc : (fun u : ℂ => f (coneChart N hP.1 o (N.coneExp o * u))) =ᶠ[nhds (coneU (N.deg o) (k, a, b))]
      ((f ∘ latChart hP.1 (devLabel N o (k + N.deg o - 1))) ∘
        (coneCen N o k ∘ fun u : ℂ => (N.coneExp o : ℂ) * u)) := by
    filter_upwards [hmc.continuousAt.tendsto.eventually hev] with u hu
    simp only [Function.comp_apply]
    rw [coneChart_eq_cen h k hu.1 hu.2]
  -- the chain rule
  have hcenD : HasDerivAt (coneCen N o k)
      (I * ((N.deg o : ℂ) / 6 * (conePt (N.deg o) (k, a, b) * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))) ^
        ((N.deg o : ℂ) / 6 - 1) * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))))
      (conePt (N.deg o) (k, a, b)) :=
    ((hasDerivAt_mul_const _).cpow_const hslit).const_mul I
  have hin := hcenD.comp_of_eq _ ((hasDerivAt_id' (x := coneU (N.deg o) (k, a, b))).const_mul (N.coneExp o : ℂ))
    (coneExp_mul_coneU h (k, a, b)).symm
  have hall := hlat.hasDerivAt.comp_of_eq _ hin
    (by simp only [Function.comp_apply, coneExp_mul_coneU h, hcz])
  rw [(hall.congr_of_eventuallyEq hloc).deriv]
  -- the norms
  have hnc : ‖cexp (-(↑((2 * k + 1) * π / N.deg o) * I))‖ = 1 := by
    have := norm_mul_cexp_neg 1 ((2 * k + 1) * π / N.deg o)
    rwa [one_mul, norm_one] at this
  have hnz : ‖conePt (N.deg o) (k, a, b)‖ = coneR (k, a, b) ^ N.coneExp o := norm_conePt _ _
  have hncp : ‖(conePt (N.deg o) (k, a, b) * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))) ^
      ((N.deg o : ℂ) / 6 - 1)‖ = coneR (k, a, b) ^ (1 - N.coneExp o) := by
    rw [show (N.deg o : ℂ) / 6 - 1 = (((N.deg o : ℝ) / 6 - 1 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real,
      norm_mul_cexp_neg, hnz, ← Real.rpow_mul hr0.le, mul_sub, hpd, mul_one]
  have hn6 : ‖(N.deg o : ℂ) / 6‖ = (N.deg o : ℝ) / 6 := by
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnp : ‖(N.coneExp o : ℂ)‖ = N.coneExp o := by
    rw [Complex.norm_real, Real.norm_of_nonneg hp.le]
  have hpd' : (N.deg o : ℝ) / 6 * N.coneExp o = 1 := by rw [mul_comm]; exact hpd
  simp only [norm_mul, norm_I, one_mul, mul_one, hnc, hncp, hn6, hnp, hnl]
  linear_combination (‖deriv (f ∘ N.chartInv hP.1 (coneLab N o (k, a, b))) 0‖ *
    coneR (k, a, b) ^ (1 - N.coneExp o)) * hpd'

/-- `q_out` at a label, in the cone coordinate: `qOut = ½ log ‖Zc′(coneU P)‖ + ((p − 1)/2) log r`. -/
theorem qOut_coneLab (hU : IsUniformizer hP h₀ Z f)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o)
    (hR : ENNReal.ofReal M ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 h₀)) {P : ConeLabel} (ha : 1 ≤ P.2.1)
    (hPM : coneR P + 1 < M)
    (hd0 : deriv (fun u => f (coneChart N hP.1 o (N.coneExp o * u))) (coneU (N.deg o) P) ≠ 0) :
    DiscBound.qOut hP.1 f (coneLab N o P) =
      Real.log ‖deriv (fun u => f (coneChart N hP.1 o (N.coneExp o * u))) (coneU (N.deg o) P)‖ / 2 +
        (N.coneExp o - 1) / 2 * Real.log (coneR P) := by
  have hn := norm_deriv_coneU hU hcone hret hR ha hPM
  have hr := coneR_pos ha
  have hX : ‖deriv (f ∘ N.chartInv hP.1 (coneLab N o P)) 0‖ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hn
    exact hd0 (norm_eq_zero.1 hn)
  unfold DiscBound.qOut
  rw [hn, Real.log_mul hX (Real.rpow_pos_of_pos hr _).ne', Real.log_rpow hr]
  ring

/-- **The matching difference on the net**: at the label of a point of level below `L`, off the apex, the corner row
`q + c` carried to the net, minus `q_out`, is `matchDiff + c`. -/
theorem coneRow_sub_qOut (hU : IsUniformizer hP h₀ Z f)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o)
    (hR : ENNReal.ofReal M ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 h₀)) {q : ConeLabel → ℝ}
    (hq : IsCornerRow (N.deg o) q) (c : ℝ) {L : ℕ} (hLM : 2 * (L : ℝ) ≤ M) {P : ConeLabel} (ha : 1 ≤ P.2.1)
    (hPL : P.2.1 + P.2.2 < L) (hPM : coneR P + 1 < M)
    (hd0 : deriv (fun u => f (coneChart N hP.1 o (N.coneExp o * u))) (coneU (N.deg o) P) ≠ 0) :
    coneRow N o (fun x => q x + c) L (coneLab N o P) - DiscBound.qOut hP.1 f (coneLab N o P) =
      matchDiff (N.deg o) q (fun u => f (coneChart N hP.1 o (N.coneExp o * u))) P + c := by
  have h := isTriSurface_of_isPrimeSixNet hP
  rw [coneRow_coneLab h hcone hret (hq.add_const c) hLM (Or.inr ha) hPL, qOut_coneLab hU hcone hret hR ha hPM hd0]
  unfold matchDiff cornerDev Net.coneExp
  ring

end Net

/-! ## Under flat separation -/

section FlatSep

variable {N : Net}

/-- **Matching under flat separation** (the hypotheses of `outer_hyps_of_flatSep`; `K = s/50`, `ρ = 2K − 162`,
`T = ρ^p/p`, `p = 6/deg o`). Let `q` be a corner row of `C_{deg o}` whose differences of `q − ((p − 1)/2) log r` are
at most `C log³r/r²` from `r₁` on, `c` a constant, and `g = coneRow (q + c) − q_out` on the net. For levels
`2 ≤ L₁`, `r₁ ≤ √3 L₁/2`, `L₂ + 1 < L`, `2L ≤ 2K − 161 + √3/3` and `L₂^p/p + (L₂ + 1)^{p−1} < T`: `g` changes by at
most `η = matchEta (deg o) C T L₁ L₂` along each edge at the label of a point of level in `[L₁, L₂]` off the apex,
and by at most `(L₂ − L₁ + L₂ deg o) η` between the labels of any two such points. -/
theorem match_of_flatSep (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hs : 328050 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {q : ConeLabel → ℝ} (hq : IsCornerRow (N.deg o) q) {C r₁ : ℝ} (hC : 0 ≤ C)
    (htail : ∀ P : ConeLabel, 1 ≤ P.2.1 → r₁ ≤ coneR P → ∀ j : Fin 6,
      |cornerDev (N.deg o) q (coneNbr (N.deg o) j P) - cornerDev (N.deg o) q P| ≤
        C * Real.log (coneR P) ^ 3 / coneR P ^ 2)
    (c : ℝ) {L₁ L₂ L : ℕ} (hL₁ : 2 ≤ L₁) (hr₁ : r₁ ≤ √3 / 2 * L₁) (hL : L₂ + 1 < L)
    (hLM : 2 * (L : ℝ) ≤ 2 * (s / 50) - 162 + 1 + √3 / 3)
    (hT : 0 < (2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o - (L₂ : ℝ) ^ N.coneExp o / N.coneExp o -
      ((L₂ : ℝ) + 1) ^ (N.coneExp o - 1)) :
    (∀ P : ConeLabel, 1 ≤ P.2.1 → L₁ ≤ P.2.1 + P.2.2 → P.2.1 + P.2.2 ≤ L₂ → ∀ j : Fin 6,
      |(coneRow N o (fun x => q x + c) L (coneLab N o (coneNbr (N.deg o) j P)) -
          DiscBound.qOut hP.1 f (coneLab N o (coneNbr (N.deg o) j P))) -
        (coneRow N o (fun x => q x + c) L (coneLab N o P) - DiscBound.qOut hP.1 f (coneLab N o P))| ≤
        matchEta (N.deg o) C ((2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o) L₁ L₂) ∧
      ∀ P P' : ConeLabel, 1 ≤ P.2.1 → 1 ≤ P'.2.1 → L₁ ≤ P.2.1 + P.2.2 → P.2.1 + P.2.2 ≤ L₂ →
        L₁ ≤ P'.2.1 + P'.2.2 → P'.2.1 + P'.2.2 ≤ L₂ →
        |(coneRow N o (fun x => q x + c) L (coneLab N o P) - DiscBound.qOut hP.1 f (coneLab N o P)) -
          (coneRow N o (fun x => q x + c) L (coneLab N o P') - DiscBound.qOut hP.1 f (coneLab N o P'))| ≤
          ((L₂ - L₁ + N.deg o * L₂ : ℕ) : ℝ) *
            matchEta (N.deg o) C ((2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o) L₁ L₂ := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨hcone, hret, -, hp1, -, hd6, hZ, hinj, -⟩ := outer_hyps_of_flatSep hP hV hU hs hsep hfar ho
  obtain ⟨-, -, -, hcones⟩ := NetDiscs.net_discs hP hs hsep hfar
  obtain ⟨-, -, hR⟩ := hcones o ho
  have hd := deg_pos h.1 (h.2.1 o)
  obtain ⟨hedge, hval⟩ := matchDiff_bounds hd hd6 hq.periodic hC htail hZ hinj hL₁ hr₁ hT
  have hL0 : (0 : ℝ) ≤ L₂ := Nat.cast_nonneg _
  have hL2 : (L₂ : ℝ) + 2 ≤ L := by exact_mod_cast (show L₂ + 2 ≤ L by omega)
  -- `g` at the label of a point of level at most `L₂ + 1` whose regular coordinate lies in the disc
  have hg : ∀ Q : ConeLabel, 1 ≤ Q.2.1 → Q.2.1 + Q.2.2 ≤ L₂ + 1 →
      ‖coneU (N.deg o) Q‖ < (2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o →
      coneRow N o (fun x => q x + c) L (coneLab N o Q) - DiscBound.qOut hP.1 f (coneLab N o Q) =
        matchDiff (N.deg o) q (fun u => f (coneChart N hP.1 o (N.coneExp o * u))) Q + c := by
    intro Q ha hl hQ
    have hrl : coneR Q ≤ (L₂ : ℝ) + 1 := by
      have := coneR_le_level Q
      have hl' : ((Q.2.1 + Q.2.2 : ℕ) : ℝ) ≤ ((L₂ + 1 : ℕ) : ℝ) := by exact_mod_cast hl
      push_cast at hl' this
      linarith
    refine coneRow_sub_qOut hU hcone hret hR hq c hLM ha (by omega) (by linarith) ?_
    exact Bieber.deriv_ne_zero_of_injOn isOpen_ball hZ hinj (mem_ball_zero_iff.2 hQ)
  -- the regular coordinate of a point of level at most `L₂`, with room for a step
  have hdisc : ∀ P : ConeLabel, 1 ≤ P.2.1 → P.2.1 + P.2.2 ≤ L₂ →
      ‖coneU (N.deg o) P‖ + (coneR P + 1) ^ (N.coneExp o - 1) <
        (2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o := by
    intro P ha hl
    have hr0 := coneR_pos ha
    have hrL : coneR P ≤ L₂ := (coneR_le_level P).trans (by exact_mod_cast hl)
    have h1 : coneR P ^ N.coneExp o ≤ (L₂ : ℝ) ^ N.coneExp o := Real.rpow_le_rpow hr0.le hrL (by linarith)
    have h2 : (coneR P + 1) ^ (N.coneExp o - 1) ≤ ((L₂ : ℝ) + 1) ^ (N.coneExp o - 1) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have h1' := div_le_div_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ N.coneExp o)
    rw [norm_coneU hd]
    change coneR P ^ N.coneExp o / N.coneExp o + _ < _
    linarith
  have hdisc' : ∀ P : ConeLabel, 1 ≤ P.2.1 → P.2.1 + P.2.2 ≤ L₂ →
      ‖coneU (N.deg o) P‖ < (2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o := by
    intro P ha hl
    have := hdisc P ha hl
    have hn0 : 0 ≤ (coneR P + 1) ^ (N.coneExp o - 1) := Real.rpow_nonneg (by linarith [coneR_pos ha]) _
    linarith
  refine ⟨fun P ha h1 h2 j => ?_, fun P P' ha ha' h1 h2 h1' h2' => ?_⟩
  · have ha' := one_le_coneNbr (d := N.deg o) ha (by omega) j
    have hstep : ‖coneU (N.deg o) (coneNbr (N.deg o) j P) - coneU (N.deg o) P‖ ≤
        (coneR P + 1) ^ (N.coneExp o - 1) := norm_coneU_nbr_sub_le hd hd6 ha j ha'
    have hnb : ‖coneU (N.deg o) (coneNbr (N.deg o) j P)‖ <
        (2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o := by
      have := norm_sub_norm_le (coneU (N.deg o) (coneNbr (N.deg o) j P)) (coneU (N.deg o) P)
      have := hdisc P ha h2
      linarith
    have hl' := coneNbr_level_le (N.deg o) j P
    rw [hg _ ha' (by omega) hnb, hg P ha (by omega) (hdisc' P ha h2), add_sub_add_right_eq_sub]
    exact hedge P ha h1 h2 j
  · rw [hg P ha (by omega) (hdisc' P ha h2), hg P' ha' (by omega) (hdisc' P' ha' h2'), add_sub_add_right_eq_sub]
    exact hval P P' ha ha' h1 h2 h1' h2'

end FlatSep

end

end FixedSep.Matching
