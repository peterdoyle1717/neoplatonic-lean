import FixedSep.FinMargin

/-!
# E1b, packet 4: the limit

For `d = 4` or `5`, rows with packet 3's margins, of radius `n + 1` for every `n` (`FinMargin.IsMarginRow`), less
their values at the apex, converge along a subsequence at every label to a limit row (`exists_tendsto_isLimitRow`),
and packet 3's rows are such rows (`exists_isLimitRow`). A limit row (`IsLimitRow`) is the same on every sheet,
symmetric under the reflection `(a, b) ↦ (b, a)`, `0` at the apex and at least `0` elsewhere, so `h = e^{−Q}` is
largest at the apex, flat at every label, the apex included, with every angle off the apex in `[2π/3 − 2π/d, 2π/d]`
and the two angles opposite an edge from such a label summing to at most `π − gapOf d`. With the first-difference
tail it is a corner row (`IsLimitRow.isCornerRow`): the sine margin with `τ = 1/2`, the gap with `g = gapOf d`.

**The bound.** An angle in `[2π/3 − 2π/d, 2π/d]` lies in `[π/6, π/2]`, so its sine is at least `1/2`
(`half_le_sin_of_bounds`), and by the sine law `sin α_i e^{q_i} = sin α_j e^{q_j}` (`TriPot.sin_potAngle_mul_exp_eq`)
the row changes by at most `log 2` along an edge of such a face (`abs_sub_le_log_two_of_sin`). The steps `coneNbr d 4`
lead from a label at graph distance `n` to the apex in `n` steps, each along an edge of face `4` at its label
(`coneNbr_four_of_two_le`, `coneNbr_four_one`), so the row differs from its apex value there by at most `n log 2`
(`abs_sub_apex_le_mul`). **Compactness.** The row less its apex value, `0` at the triples `(k, 0, b)`, which name the
apex or no label (`normRow`), lies in the product of the intervals `[−n log 2, n log 2]` over the countable set of
triples, compact, so a subsequence converges at every triple (`IsCompact.tendsto_subseq`). **The fields.** The angle
is continuous in the row (`continuous_labAngle_row`), and the corners of a face at a label off the apex, or at the
apex, are labels off the apex or the apex (`coneNbr_pos_or_apex`), where `normRow` is the row less a constant
(`labAngle_normRow_face`, `labAngle_normRow_apexFace`). So the margins and the gap pass to the limit as closed
conditions, flatness at the apex at every radius, and flatness at a label once the radius exceeds its distance.

Departures from E1B-PLAN §3 item 4: the bound across an edge is `log 2` at `d = 5` too, from `sin ≥ 1/2`, in place of
`log (1/sin(4π/15))`, as the exported bounds state (`sub_le_log_two_of_sin`, `abs_sub_le_log_two_of_sin`,
`abs_sub_apex_le_mul`, `abs_normRow_le`); the sequential compactness of a countable product of compact intervals in
place of a diagonal subsequence, in the proof only; and the theorem holds for any rows with the margins, not only
packet 3's, as `exists_tendsto_isLimitRow` states. Neither exported departure weakens the target, every field of
`IsCornerRow` but the tail.

The math desk's note 1 on E1c's plan (its `e` is E1c's error, not an energy here): E1c's departures from fixed-base §4
make the cones' share of `e` `O(K^{−1/4} log³K)`, not the proof's `K^{−1/2} log³K`, so the Lean proof gives `e → 0`,
not the proof's rate.

* `half_le_sin_of_bounds`, `sub_le_log_two_of_sin`, `abs_sub_le_log_two_of_sin`, `margin_half_le_sin`: the sine law
  along an edge;
* `coneNbr_four_of_two_le`, `coneNbr_four_one`, `abs_sub_apex_le_mul`: the growth from the apex;
* `normRow`, `normRow_of_pos`, `normRow_apex`, `abs_normRow_le`, `coneNbr_pos_or_apex`, `normRow_eq_add`,
  `labAngle_congr_corner`, `labAngle_normRow_face`, `labAngle_normRow_apexFace`, `continuous_labAngle_row`: the rows
  less their apex values;
* `IsLimitRow`, `exists_tendsto_isLimitRow`, `exists_isLimitRow`, `IsLimitRow.isCornerRow`: the limit.
-/

set_option autoImplicit false

namespace FixedSep.FinLimit

noncomputable section

open FixedSep ConeLab CornerRow Filter
open scoped Real Topology

/-! ## The sine law along an edge -/

/-- An angle in `[2π/3 − 2π/d, 2π/d]`, `d = 4` or `5`, lies in `[π/6, π/2]`, so its sine is at least `1/2`. -/
theorem half_le_sin_of_bounds {d : ℕ} (hd : d = 4 ∨ d = 5) {α : ℝ} (h1 : 2 * π / 3 - 2 * π / d ≤ α)
    (h2 : α ≤ 2 * π / d) : 1 / 2 ≤ Real.sin α := by
  have hpi := Real.pi_pos
  have hb : π / 6 ≤ α ∧ α ≤ π / 2 := by
    rcases hd with rfl | rfl <;> push_cast at h1 h2 <;> constructor <;> linarith
  rw [← Real.sin_pi_div_six]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hb.2 hb.1

/-- Along an edge of a face whose angles all have sine at least `1/2`, the row grows by at most `log 2`: the sine law
`sin α_i e^{q_i} = sin α_j e^{q_j}`. -/
theorem sub_le_log_two_of_sin (q : ConeLabel → ℝ) (f : ConeLabel × ConeLabel × ConeLabel)
    (hs : ∀ i, 1 / 2 ≤ Real.sin (labAngle q f i)) (i j : Fin 3) :
    q (corner f i) - q (corner f j) ≤ Real.log 2 := by
  have e : Real.sin (labAngle q f i) * Real.exp (q (corner f i)) =
      Real.sin (labAngle q f j) * Real.exp (q (corner f j)) :=
    TriPot.sin_potAngle_mul_exp_eq (fun l => q (corner f l)) i j
  have h1 := mul_le_mul_of_nonneg_right (hs i) (Real.exp_pos (q (corner f i))).le
  have h2 := mul_le_mul_of_nonneg_right (Real.sin_le_one (labAngle q f j)) (Real.exp_pos (q (corner f j))).le
  have h3 : Real.exp (q (corner f i)) ≤ Real.exp (Real.log 2 + q (corner f j)) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    linarith
  linarith [Real.exp_le_exp.1 h3]

theorem abs_sub_le_log_two_of_sin (q : ConeLabel → ℝ) (f : ConeLabel × ConeLabel × ConeLabel)
    (hs : ∀ i, 1 / 2 ≤ Real.sin (labAngle q f i)) (i j : Fin 3) :
    |q (corner f i) - q (corner f j)| ≤ Real.log 2 :=
  abs_sub_le_iff.2 ⟨sub_le_log_two_of_sin q f hs i j, sub_le_log_two_of_sin q f hs j i⟩

/-- A row with the margins: every angle off the apex has sine at least `1/2`. -/
theorem margin_half_le_sin {d R : ℕ} (hd : d = 4 ∨ d = 5) {q : ConeLabel → ℝ} (h : FinMargin.IsMarginRow d R q)
    (P : ConeLabel) (hP : 1 ≤ P.2.1) (j : Fin 6) (i : Fin 3) :
    1 / 2 ≤ Real.sin (labAngle q (coneFace d P j) i) :=
  half_le_sin_of_bounds hd (h.angle_ge P hP j i) (h.angle_le P hP j i)

/-! ## The growth from the apex -/

theorem coneNbr_four_of_two_le (d k a b : ℕ) (ha : 2 ≤ a) : coneNbr d 4 (k, a, b) = (k, a - 1, b) := by
  simp [coneNbr, ha]

theorem coneNbr_four_one (d k b : ℕ) : coneNbr d 4 (k, 1, b) = (k + 1, b, 0) := by
  simp [coneNbr]

/-- A row the same on every sheet whose angles off the apex have sine at least `1/2` differs from its apex value by
at most `n log 2` at a label at graph distance `n`: `n` steps `coneNbr d 4`, each along an edge of face `4`. -/
theorem abs_sub_apex_le_mul {d : ℕ} {q : ConeLabel → ℝ} (hrot : ∀ k a b, q (k, a, b) = q (0, a, b))
    (hs : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, 1 / 2 ≤ Real.sin (labAngle q (coneFace d P j) i)) :
    ∀ n : ℕ, ∀ P : ConeLabel, 1 ≤ P.2.1 → P.2.1 + P.2.2 = n → |q P - q coneApex| ≤ n * Real.log 2 := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  intro n
  induction n with
  | zero => intro P hP hn; omega
  | succ n ih =>
    rintro ⟨k, a, b⟩ hP hn
    dsimp only at hP hn
    have he : |q (k, a, b) - q (coneNbr d 4 (k, a, b))| ≤ Real.log 2 :=
      abs_sub_le_log_two_of_sin q (coneFace d (k, a, b) 4) (hs (k, a, b) hP 4) 0 1
    have hN : |q (coneNbr d 4 (k, a, b)) - q coneApex| ≤ n * Real.log 2 := by
      rcases Nat.lt_or_ge a 2 with ha | ha
      · obtain rfl : a = 1 := by omega
        rw [coneNbr_four_one]
        rcases Nat.eq_zero_or_pos b with rfl | hb
        · have h0 : q (k + 1, 0, 0) = q coneApex := hrot (k + 1) 0 0
          rw [h0, sub_self, abs_zero]
          exact mul_nonneg (Nat.cast_nonneg n) hlog
        · exact ih (k + 1, b, 0) (by dsimp only; omega) (by dsimp only; omega)
      · rw [coneNbr_four_of_two_le d k a b ha]
        exact ih (k, a - 1, b) (by dsimp only; omega) (by dsimp only; omega)
    calc |q (k, a, b) - q coneApex|
        ≤ |q (k, a, b) - q (coneNbr d 4 (k, a, b))| + |q (coneNbr d 4 (k, a, b)) - q coneApex| :=
          abs_sub_le _ _ _
      _ ≤ Real.log 2 + n * Real.log 2 := add_le_add he hN
      _ = ((n + 1 : ℕ) : ℝ) * Real.log 2 := by push_cast; ring

/-! ## The rows less their apex values -/

/-- The row less its value at the apex, and `0` at the triples `(k, 0, b)`, which name the apex or no label. -/
def normRow (q : ConeLabel → ℝ) (P : ConeLabel) : ℝ := if P.2.1 = 0 then 0 else q P - q coneApex

theorem normRow_of_pos (q : ConeLabel → ℝ) {P : ConeLabel} (hP : 1 ≤ P.2.1) : normRow q P = q P - q coneApex := by
  rw [normRow, if_neg (by omega)]

theorem normRow_apex (q : ConeLabel → ℝ) : normRow q coneApex = 0 := by
  rw [normRow, if_pos (show coneApex.2.1 = 0 from rfl)]

/-- A row with the margins, less its apex value, is at most `n log 2` in size at graph distance `n`. -/
theorem abs_normRow_le {d R : ℕ} (hd : d = 4 ∨ d = 5) {q : ConeLabel → ℝ} (h : FinMargin.IsMarginRow d R q)
    (P : ConeLabel) : |normRow q P| ≤ ((P.2.1 + P.2.2 : ℕ) : ℝ) * Real.log 2 := by
  unfold normRow
  split_ifs with h0
  · rw [abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  · exact abs_sub_apex_le_mul h.rot (margin_half_le_sin hd h) _ P (by omega) rfl

/-- The neighbours of a label off the apex are labels off the apex or the apex. -/
theorem coneNbr_pos_or_apex (d : ℕ) (j : Fin 6) {P : ConeLabel} (hP : 1 ≤ P.2.1) :
    1 ≤ (coneNbr d j P).2.1 ∨ (coneNbr d j P).2 = (0, 0) := by
  rw [FinRow.coneNbr_snd]
  obtain ⟨k, a, b⟩ := P
  dsimp only at hP ⊢
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rcases a with _ | a <;> rcases b with _ | b <;> fin_cases j <;> simp [FinRow.secNbr]

/-- At a label off the apex, or the apex, `normRow` is the row less its apex value. -/
theorem normRow_eq_add {q : ConeLabel → ℝ} (hrot : ∀ k a b, q (k, a, b) = q (0, a, b)) {P : ConeLabel}
    (hP : 1 ≤ P.2.1 ∨ P.2 = (0, 0)) : normRow q P = q P + -q coneApex := by
  rcases hP with hP | hP
  · rw [normRow_of_pos q hP, sub_eq_add_neg]
  · obtain ⟨k, a, b⟩ := P
    simp only [Prod.mk.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    rw [normRow, if_pos rfl, hrot k 0 0]
    simp [coneApex]

/-- The angle depends on the row only at the face's corners. -/
theorem labAngle_congr_corner {q q' : ConeLabel → ℝ} {f : ConeLabel × ConeLabel × ConeLabel}
    (h : ∀ l, q (corner f l) = q' (corner f l)) (i : Fin 3) : labAngle q f i = labAngle q' f i := by
  simp only [labAngle, h]

theorem labAngle_normRow_face {q : ConeLabel → ℝ} (hrot : ∀ k a b, q (k, a, b) = q (0, a, b)) (d : ℕ)
    {P : ConeLabel} (hP : 1 ≤ P.2.1) (j : Fin 6) (i : Fin 3) :
    labAngle (normRow q) (coneFace d P j) i = labAngle q (coneFace d P j) i := by
  have h : ∀ l, normRow q (corner (coneFace d P j) l) =
      (fun X => q X + -q coneApex) (corner (coneFace d P j) l) := by
    intro l
    apply normRow_eq_add hrot
    fin_cases l
    · exact Or.inl hP
    · exact coneNbr_pos_or_apex d j hP
    · exact coneNbr_pos_or_apex d (j + 1) hP
  rw [labAngle_congr_corner (q' := fun X => q X + -q coneApex) h i, labAngle_add_const]

theorem labAngle_normRow_apexFace {q : ConeLabel → ℝ} (hrot : ∀ k a b, q (k, a, b) = q (0, a, b)) (k : ℕ)
    (i : Fin 3) : labAngle (normRow q) (coneApexFace k) i = labAngle q (coneApexFace k) i := by
  have h : ∀ l, normRow q (corner (coneApexFace k) l) =
      (fun X => q X + -q coneApex) (corner (coneApexFace k) l) := by
    intro l
    apply normRow_eq_add hrot
    fin_cases l
    · exact Or.inr rfl
    · exact Or.inl le_rfl
    · exact Or.inl le_rfl
  rw [labAngle_congr_corner (q' := fun X => q X + -q coneApex) h i, labAngle_add_const]

/-- The angle is continuous in the row, for the product topology. -/
theorem continuous_labAngle_row (f : ConeLabel × ConeLabel × ConeLabel) (i : Fin 3) :
    Continuous fun q : ConeLabel → ℝ => labAngle q f i := by
  unfold labAngle triAngle
  fun_prop (disch := intro q; positivity)

/-! ## The limit -/

/-- A limit row of the lattice cone with `d` sectors: the same on every sheet, symmetric under the reflection
`(a, b) ↦ (b, a)`, `0` at the apex and at least `0` elsewhere (`h = e^{−Q}` largest at the apex), flat at every
label, the apex included, with packet 3's margins and gap. -/
structure IsLimitRow (d : ℕ) (Q : ConeLabel → ℝ) : Prop where
  rot : ∀ k a b, Q (k, a, b) = Q (0, a, b)
  refl : ∀ k a b, 1 ≤ a → 1 ≤ b → Q (k, b, a) = Q (k, a, b)
  apex : Q coneApex = 0
  nonneg : ∀ P, 0 ≤ Q P
  flat : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∑ j : Fin 6, labAngle Q (coneFace d P j) 0 = 2 * π
  flat_apex : ∑ k ∈ Finset.range d, labAngle Q (coneApexFace k) 0 = 2 * π
  angle_ge : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, 2 * π / 3 - 2 * π / d ≤ labAngle Q (coneFace d P j) i
  angle_le : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, labAngle Q (coneFace d P j) i ≤ 2 * π / d
  gap : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j : Fin 6,
    labAngle Q (coneFace d P j) 2 + labAngle Q (coneFace d P (j + 5)) 1 ≤ π - FinMargin.gapOf d

/-- For `d = 4` or `5`, rows with the margins of radius `n + 1` for every `n`, less their apex values, converge along
a subsequence at every label to a limit row. -/
theorem exists_tendsto_isLimitRow {d : ℕ} (hd : d = 4 ∨ d = 5) {x : ℕ → ConeLabel → ℝ}
    (hx : ∀ n, FinMargin.IsMarginRow d (n + 1) (x n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Q : ConeLabel → ℝ, IsLimitRow d Q ∧
      ∀ P : ConeLabel, 1 ≤ P.2.1 → Tendsto (fun m => x (φ m) P - x (φ m) coneApex) atTop (𝓝 (Q P)) := by
  have hK : IsCompact (Set.univ.pi fun P : ConeLabel =>
      Set.Icc (-(((P.2.1 + P.2.2 : ℕ) : ℝ) * Real.log 2)) (((P.2.1 + P.2.2 : ℕ) : ℝ) * Real.log 2)) :=
    isCompact_univ_pi fun P => isCompact_Icc
  obtain ⟨Q, -, φ, hφ, hlim⟩ := hK.tendsto_subseq fun n =>
    Set.mem_univ_pi.2 fun P => abs_le.1 (abs_normRow_le hd (hx n) P)
  have hpt : ∀ P, Tendsto (fun m => normRow (x (φ m)) P) atTop (𝓝 (Q P)) := tendsto_pi_nhds.1 hlim
  have hang : ∀ f i, Tendsto (fun m => labAngle (normRow (x (φ m))) f i) atTop (𝓝 (labAngle Q f i)) :=
    fun f i => ((continuous_labAngle_row f i).tendsto Q).comp hlim
  have hface : ∀ m (P : ConeLabel), 1 ≤ P.2.1 → ∀ j i,
      labAngle (normRow (x (φ m))) (coneFace d P j) i = labAngle (x (φ m)) (coneFace d P j) i :=
    fun m P hP j i => labAngle_normRow_face (hx (φ m)).rot d hP j i
  refine ⟨φ, hφ, Q, ⟨fun k a b => ?_, fun k a b ha hb => ?_, ?_, fun P => ?_, fun P hP => ?_, ?_,
    fun P hP j i => ?_, fun P hP j i => ?_, fun P hP j => ?_⟩, fun P hP => ?_⟩
  · refine tendsto_nhds_unique (hpt (k, a, b)) ((hpt (0, a, b)).congr fun m => ?_)
    simp only [normRow, (hx (φ m)).rot k a b]
  · refine tendsto_nhds_unique (hpt (k, b, a)) ((hpt (k, a, b)).congr fun m => ?_)
    rw [normRow_of_pos _ (show 1 ≤ (k, a, b).2.1 from ha), normRow_of_pos _ (show 1 ≤ (k, b, a).2.1 from hb),
      (hx (φ m)).refl k a b ha hb]
  · refine tendsto_nhds_unique (hpt coneApex) ?_
    simp only [normRow_apex]
    exact tendsto_const_nhds
  · refine ge_of_tendsto' (hpt P) fun m => ?_
    unfold normRow
    split_ifs
    · exact le_rfl
    · exact sub_nonneg.2 ((hx (φ m)).apex_le P)
  · refine tendsto_nhds_unique (tendsto_finset_sum _ fun j _ => hang (coneFace d P j) 0) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (P.2.1 + P.2.2)] with m hm
    have hm' := hφ.le_apply (x := m)
    simp only [hface m P hP]
    exact ((hx (φ m)).flat P hP (by omega)).symm
  · refine tendsto_nhds_unique (tendsto_finset_sum _ fun k _ => hang (coneApexFace k) 0) ?_
    refine tendsto_const_nhds.congr fun m => ?_
    simp only [labAngle_normRow_apexFace (hx (φ m)).rot]
    exact (hx (φ m)).flat_apex.symm
  · refine ge_of_tendsto' (hang (coneFace d P j) i) fun m => ?_
    rw [hface m P hP j i]
    exact (hx (φ m)).angle_ge P hP j i
  · refine le_of_tendsto' (hang (coneFace d P j) i) fun m => ?_
    rw [hface m P hP j i]
    exact (hx (φ m)).angle_le P hP j i
  · refine le_of_tendsto' ((hang (coneFace d P j) 2).add (hang (coneFace d P (j + 5)) 1)) fun m => ?_
    rw [hface m P hP j 2, hface m P hP (j + 5) 1]
    exact (hx (φ m)).gap P hP j
  · exact (hpt P).congr fun m => normRow_of_pos _ hP

/-- For `d = 4` or `5`: packet 3's rows, one of radius `n + 1` for every `n`, and a subsequence along which they
converge, less their apex values, at every label to a limit row. -/
theorem exists_isLimitRow {d : ℕ} (hd : d = 4 ∨ d = 5) :
    ∃ x : ℕ → ConeLabel → ℝ, (∀ n, FinMargin.IsMarginRow d (n + 1) (x n)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Q : ConeLabel → ℝ, IsLimitRow d Q ∧
        ∀ P : ConeLabel, 1 ≤ P.2.1 → Tendsto (fun m => x (φ m) P - x (φ m) coneApex) atTop (𝓝 (Q P)) := by
  choose x hx using fun n : ℕ => FinMargin.exists_isMarginRow d (n + 1) hd (Nat.le_add_left 1 n)
  exact ⟨x, hx, exists_tendsto_isLimitRow hd hx⟩

/-- A limit row with the first-difference tail is a corner row: the sine margin with `τ = 1/2` and the gap with
`g = gapOf d`. -/
theorem IsLimitRow.isCornerRow {d : ℕ} (hd : d = 4 ∨ d = 5) {Q : ConeLabel → ℝ} (h : IsLimitRow d Q)
    (htail : ∃ C r₁ : ℝ, 2 ≤ r₁ ∧ ∀ P : ConeLabel, 1 ≤ P.2.1 → r₁ ≤ coneR P → ∀ j : Fin 6,
      |cornerDev d Q (coneNbr d j P) - cornerDev d Q P| ≤ C * Real.log (coneR P) ^ 3 / coneR P ^ 2) :
    IsCornerRow d Q where
  periodic k a b := by rw [h.rot (k + d) a b, h.rot k a b]
  apex_eq k := h.rot k 0 0
  flat := h.flat
  flat_apex := h.flat_apex
  sine := ⟨1 / 2, by norm_num, fun P hP j i => half_le_sin_of_bounds hd (h.angle_ge P hP j i) (h.angle_le P hP j i)⟩
  gap := ⟨FinMargin.gapOf d, by unfold FinMargin.gapOf; split_ifs <;> positivity, h.gap⟩
  tail := htail

end

end FixedSep.FinLimit
