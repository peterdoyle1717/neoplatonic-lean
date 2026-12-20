import IdealPrime.Informal.PartnerPlane

/-!
# §6, the walk along `∂Q_x`

The boundary of `Q_x` in the chart at `x` centred at `z = 0` (the foot of `y`), as the sampled polygon `b` with `ρ`
samples per unit of position (`M = 6ρ`), its retained marks (`I j`: a vertex of `T` of Farey denominator 1 at the
integer position `j`), its half-integer vertices (`H k`: denominator 2 at sample `k`), its sides (`S k k'`:
consecutive fan vertices), the five kinds of piece as node steps, and the apex data (6.1) of every long side
(G1 spec `notes/g1-specs/2026-11-06-informal-partner.md`, revisions R5, R8). The fan glue that builds a `Walk` is in
`Partner.lean`.
-/

namespace IdealPrime.Informal

open FixedSep FixedSep.ConvexTurn Finset
open scoped Real

/-- `b` is straight from `k` to `k'` with `0` on the left: one side of the polygon. -/
def Straight (b : ℕ → ℂ) (k k' : ℕ) : Prop :=
  k < k' ∧ 0 < cross (b k) (b k') ∧
    ∀ i, k ≤ i → i ≤ k' → b i = b k + ((((i - k : ℕ) : ℝ) / ((k' - k : ℕ) : ℝ) : ℝ) : ℂ) * (b k' - b k)

/-- **(6.1)** The apex of a long side, at mark position `i`, from its integer end (sample `ke`) and its half end
(sample `kh`): `z_J = w`, `s = w_J ≥ 1`, `q s² ≤ 1` (`−⟨x,J⟩ ≥ q`), `|z_J − k| = 2s`, `|z_J − l| = s/2`, `z_J ∈ Q_x`; if `J = y` (own position)
then `z_J = z` and `q s² = 1`, otherwise `L(y, J)² ≥ q`, i.e. `s² ≤ |z_J|²`; and `L(J, n_{i'})² ≥ q` for retained
marks `i'` at other positions. -/
structure Apex (b : ℕ → ℂ) (M ρ : ℕ) (q : ℝ) (I : ℕ → Prop) (i ke kh : ℕ) (w : ℂ) (s : ℝ) : Prop where
  one_le : 1 ≤ s
  minq : q * s ^ 2 ≤ 1
  dk : ‖w - b ke‖ = 2 * s
  dl : ‖w - b kh‖ = s / 2
  cont : Contains b M w
  own : i % 6 = 0 → w = 0 ∧ q * s ^ 2 = 1
  other : i % 6 ≠ 0 → s ^ 2 ≤ ‖w‖ ^ 2
  marks : ∀ i', I i' → i' % 6 ≠ i % 6 → q * s ^ 2 ≤ ‖w - b (ρ * i')‖ ^ 2

/-- **§6, paragraph 1** (the pieces), in walk form: the polygon, its marks at least 1 from `z` away from the own mark,
the node steps forward and backward (unit chunk, single 2-side, half-chunk, single long side), and (6.1). -/
structure Walk (b : ℕ → ℂ) (ρ : ℕ) (q : ℝ) (I H : ℕ → Prop) (S : ℕ → ℕ → Prop) : Prop where
  conv : ConvexAround b (6 * ρ)
  rpos : 0 < ρ
  step : ∀ k, ‖b (k + 1) - b k‖ = 1 / ρ
  far : ∀ j, j % 6 ≠ 0 → 1 ≤ ‖b (ρ * j)‖
  hq : 5 / 8 < q
  hq1 : q < 1
  own : ∀ j, j % 6 = 0 → ¬I j
  Iper : ∀ j, I (j + 6) ↔ I j
  straight : ∀ k k', S k k' → Straight b k k'
  noI : ∀ k k' j, S k k' → k < ρ * j → ρ * j < k' → ¬I j
  fwdI : ∀ j, I j → I (j + 1) ∨ (I (j + 2) ∧ S (ρ * j) (ρ * (j + 2))) ∨ (∃ k, H k ∧ 2 * k = ρ * (2 * j + 1)) ∨
    (∃ k, H k ∧ 2 * k = ρ * (2 * j + 5) ∧ S (ρ * j) k)
  fwdH : ∀ k j, H k → 2 * k = ρ * (2 * j + 1) → I (j + 1) ∨ (I (j + 3) ∧ S k (ρ * (j + 3)))
  revI : ∀ j, I (j + 3) → I (j + 2) ∨ (I (j + 1) ∧ S (ρ * (j + 1)) (ρ * (j + 3))) ∨
    (∃ k, H k ∧ 2 * k = ρ * (2 * j + 5)) ∨ (∃ k, H k ∧ 2 * k = ρ * (2 * j + 1) ∧ S k (ρ * (j + 3)))
  revH : ∀ k j, H k → 2 * k = ρ * (2 * j + 5) → I (j + 2) ∨ (I j ∧ S (ρ * j) k)
  apexF : ∀ j k, I j → H k → 2 * k = ρ * (2 * j + 5) → S (ρ * j) k →
    ∃ w s, Apex b (6 * ρ) ρ q I (j + 2) (ρ * j) k w s
  apexR : ∀ j k, H k → I (j + 3) → 2 * k = ρ * (2 * j + 1) → S k (ρ * (j + 3)) →
    ∃ w s, Apex b (6 * ρ) ρ q I (j + 1) (ρ * (j + 3)) k w s

/-- **(6.2)** The bend `β` at the kite, read off the walk: `z` sees the own 2-side `[l, k]` (samples `ρ j`, `ρ (j + 2)`)
at `π − β`. -/
noncomputable def kiteBend (b : ℕ → ℂ) (ρ j : ℕ) : ℝ := π - (ang b (ρ * (j + 2)) - ang b (ρ * j))

namespace Walk

variable {b : ℕ → ℂ} {ρ : ℕ} {q : ℝ} {I H : ℕ → Prop} {S : ℕ → ℕ → Prop} (W : Walk b ρ q I H S)
include W

theorem arc (a c : ℕ) (h : a ≤ c) : arcLen b a c = ((c - a : ℕ) : ℝ) / ρ := by
  simp only [arcLen, W.step, sum_const, Nat.card_Ico, nsmul_eq_mul]; ring

theorem rpos' : (0 : ℝ) < ρ := by exact_mod_cast W.rpos

/-- Arc length between sample indices given in positions. -/
theorem arc_pos {a c : ℕ} {x y : ℝ} (h : a ≤ c) (ha : (a : ℝ) = ρ * x) (hc : (c : ℝ) = ρ * y) :
    arcLen b a c = y - x := by
  rw [W.arc a c h, Nat.cast_sub h, ha, hc]; field_simp [W.rpos'.ne']

theorem chord_le {a c : ℕ} {x y : ℝ} (h : a ≤ c) (ha : (a : ℝ) = ρ * x) (hc : (c : ℝ) = ρ * y) :
    ‖b c - b a‖ ≤ y - x := by
  rw [← W.arc_pos h ha hc]; exact norm_sub_le_arcLen b h

theorem straight_frac {k k' i : ℕ} (hS : Straight b k k') (hi : k ≤ i) (hi' : i ≤ k') {t : ℝ}
    (ht : ((i - k : ℕ) : ℝ) = t * ((k' - k : ℕ) : ℝ)) : b i = b k + (t : ℂ) * (b k' - b k) := by
  have h0 : ((k' - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hS.1; omega)
  have e : ((i - k : ℕ) : ℝ) / ((k' - k : ℕ) : ℝ) = t := by rw [ht]; field_simp
  rw [hS.2.2 i hi hi', e]

/-- A side is as long as its arc. -/
theorem straight_len {k k' : ℕ} (hS : Straight b k k') : ‖b k' - b k‖ = ((k' - k : ℕ) : ℝ) / ρ := by
  have hkk := hS.1
  have hpos : (0 : ℝ) < ((k' - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkk
  have e := W.straight_frac hS (Nat.le_succ k) hkk (t := 1 / ((k' - k : ℕ) : ℝ))
    (by rw [show k + 1 - k = 1 by omega, Nat.cast_one]; field_simp)
  have h1 := W.step k
  rw [e, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  field_simp at h1 ⊢
  linarith

/-- The half-plane of a side is that of its first step. -/
theorem straight_orient {k k' : ℕ} (hS : Straight b k k') {p : ℂ} (h : 0 ≤ orient (b k) (b (k + 1)) p) :
    0 ≤ orient (b k) (b k') p := by
  have hkk := hS.1
  have hpos : (0 : ℝ) < ((k' - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkk
  have e := W.straight_frac hS (Nat.le_succ k) hkk (t := 1 / ((k' - k : ℕ) : ℝ))
    (by rw [show k + 1 - k = 1 by omega, Nat.cast_one]; field_simp)
  rw [e] at h
  have : orient (b k) (b k + ((1 / ((k' - k : ℕ) : ℝ) : ℝ) : ℂ) * (b k' - b k)) p =
      (1 / ((k' - k : ℕ) : ℝ)) * orient (b k) (b k') p := by
    simp only [orient, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im]; ring
  rw [this] at h
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h

/-! ## The sweeps of the pieces -/

omit W in
theorem cast_pos_eq (j : ℕ) : ((ρ * j : ℕ) : ℝ) = ρ * j := by push_cast; ring

/-- **A unit chunk sweeps at most `60°`** (Lemma 3.2). -/
theorem unit_sw {j : ℕ} (h0 : j % 6 ≠ 0) (h1 : (j + 1) % 6 ≠ 0) :
    ang b (ρ * (j + 1)) - ang b (ρ * j) ≤ π / 3 := by
  have hle : ρ * j ≤ ρ * (j + 1) := Nat.mul_le_mul_left _ (Nat.le_succ j)
  have ha := W.arc_pos hle (cast_pos_eq j) (cast_pos_eq (j + 1))
  exact (W.conv.sweep_third_cap hle (by rw [ha]; push_cast; linarith) (W.far j h0) (W.far _ h1)).1

/-- **A half-chunk sweeps at most `30°`**, from an integer mark. -/
theorem half_sw_after {j k : ℕ} (hk : 2 * k = ρ * (2 * j + 1)) (h0 : j % 6 ≠ 0) :
    ang b k - ang b (ρ * j) ≤ π / 6 := by
  have hk' : (k : ℝ) = ρ * (j + 1 / 2) := by
    have : ((2 * k : ℕ) : ℝ) = ((ρ * (2 * j + 1) : ℕ) : ℝ) := by rw [hk]
    push_cast at this; linarith
  have hρ := W.rpos
  exact W.conv.half_sweep (by ring_nf at hk ⊢; omega) (by ring_nf at hk ⊢; omega) (Or.inl (W.far j h0))
    (by rw [W.arc_pos (by ring_nf at hk ⊢; omega) (cast_pos_eq j) hk']; linarith)

/-- **A half-chunk sweeps at most `30°`**, to an integer mark. -/
theorem half_sw_before {j k : ℕ} (hk : 2 * k = ρ * (2 * j + 1)) (h0 : (j + 1) % 6 ≠ 0) :
    ang b (ρ * (j + 1)) - ang b k ≤ π / 6 := by
  have hk' : (k : ℝ) = ρ * (j + 1 / 2) := by
    have : ((2 * k : ℕ) : ℝ) = ((ρ * (2 * j + 1) : ℕ) : ℝ) := by rw [hk]
    push_cast at this; linarith
  have hρ := W.rpos
  exact W.conv.half_sweep (by ring_nf at hk ⊢; omega) (by ring_nf at hk ⊢; omega) (Or.inr (W.far _ h0))
    (by rw [W.arc_pos (by ring_nf at hk ⊢; omega) hk' (cast_pos_eq (j + 1))]; push_cast; linarith)

/-- **A 2-side sweeps at most `90°`.** -/
theorem two_sw {j : ℕ} (hS : S (ρ * j) (ρ * (j + 2))) (h1 : (j + 1) % 6 ≠ 0) :
    ang b (ρ * (j + 2)) - ang b (ρ * j) ≤ π / 2 := by
  have hS' := W.straight _ _ hS
  have hρ := W.rpos
  have hρ' := W.rpos'
  have hd : ((ρ * (j + 2) - ρ * j : ℕ) : ℝ) = 2 * ρ := by
    rw [Nat.cast_sub (by ring_nf; omega)]; push_cast; ring
  have hm := W.straight_frac hS' (i := ρ * (j + 1)) (by ring_nf; omega) (by ring_nf; omega) (t := 1 / 2)
    (by rw [hd, Nat.cast_sub (by ring_nf; omega)]; push_cast; ring)
  have hl := W.straight_len hS'
  rw [hd, show 2 * (ρ : ℝ) / ρ = 2 by field_simp] at hl
  refine W.conv.two_sweep (by ring_nf; omega) (by ring_nf; omega) (m := b (ρ * (j + 1)))
    (e := (1 / 2 : ℂ) * (b (ρ * (j + 2)) - b (ρ * j))) ?_ ?_ ?_ (W.far _ h1) hS'.2.1
  · rw [hm]; push_cast; ring
  · rw [hm]; push_cast; ring
  · rw [norm_mul, hl]; norm_num

theorem cast_half {j k : ℕ} {c : ℕ} (hk : 2 * k = ρ * (2 * j + c)) : (k : ℝ) = ρ * (j + c / 2) := by
  have : ((2 * k : ℕ) : ℝ) = ((ρ * (2 * j + c) : ℕ) : ℝ) := by rw [hk]
  push_cast at this; linarith

/-- **A long side sweeps less than `120°`**, integer end first. -/
theorem long_sw_f {j k : ℕ} (hS : S (ρ * j) k) (hk : 2 * k = ρ * (2 * j + 5)) (m0 : j % 6 ≠ 0)
    (m1 : (j + 1) % 6 ≠ 0) (m2 : (j + 2) % 6 ≠ 0) : ang b k - ang b (ρ * j) < 2 * π / 3 := by
  have hS' := W.straight _ _ hS
  have hρ := W.rpos
  have hρ' := W.rpos'
  have hk' := W.cast_half hk
  push_cast at hk'
  have hd : ((k - ρ * j : ℕ) : ℝ) = 5 / 2 * ρ := by
    rw [Nat.cast_sub (by ring_nf at hk ⊢; omega), hk']; push_cast; ring
  have hl := W.straight_len hS'
  rw [hd, show 5 / 2 * (ρ : ℝ) / ρ = 5 / 2 by field_simp] at hl
  have h1 : b (ρ * (j + 1)) = b (ρ * j) + ((1 : ℝ) : ℂ) * ((2 / 5 : ℂ) * (b k - b (ρ * j))) := by
    rw [W.straight_frac hS' (i := ρ * (j + 1)) (by ring_nf; omega) (by ring_nf at hk ⊢; omega) (t := 2 / 5)
      (by rw [hd, Nat.cast_sub (by ring_nf; omega)]; push_cast; ring)]
    push_cast; ring
  have h2 : b (ρ * (j + 2)) = b (ρ * j) + ((2 : ℝ) : ℂ) * ((2 / 5 : ℂ) * (b k - b (ρ * j))) := by
    rw [W.straight_frac hS' (i := ρ * (j + 2)) (by ring_nf; omega) (by ring_nf at hk ⊢; omega) (t := 4 / 5)
      (by rw [hd, Nat.cast_sub (by ring_nf; omega)]; push_cast; ring)]
    push_cast; ring
  refine W.conv.long_sweep (by ring_nf at hk ⊢; omega) (by ring_nf at hk ⊢; omega)
    (e := (2 / 5 : ℂ) * (b k - b (ρ * j))) ?_ ?_ hS'.2.1 (Or.inl ⟨W.far j m0, ?_, ?_⟩)
  · rw [norm_mul, hl]; norm_num
  · push_cast; ring
  · rw [← h1]; exact W.far _ m1
  · rw [← h2]; exact W.far _ m2

/-- **A long side sweeps less than `120°`**, integer end last. -/
theorem long_sw_r {j k : ℕ} (hS : S k (ρ * (j + 3))) (hk : 2 * k = ρ * (2 * j + 1)) (m1 : (j + 1) % 6 ≠ 0)
    (m2 : (j + 2) % 6 ≠ 0) (m3 : (j + 3) % 6 ≠ 0) : ang b (ρ * (j + 3)) - ang b k < 2 * π / 3 := by
  have hS' := W.straight _ _ hS
  have hρ := W.rpos
  have hρ' := W.rpos'
  have hk' := W.cast_half hk
  push_cast at hk'
  have hd : ((ρ * (j + 3) - k : ℕ) : ℝ) = 5 / 2 * ρ := by
    rw [Nat.cast_sub (by ring_nf at hk ⊢; omega), hk']; push_cast; ring
  have hl := W.straight_len hS'
  rw [hd, show 5 / 2 * (ρ : ℝ) / ρ = 5 / 2 by field_simp] at hl
  have h1 : b (ρ * (j + 1)) = b k + ((1 / 2 : ℝ) : ℂ) * ((2 / 5 : ℂ) * (b (ρ * (j + 3)) - b k)) := by
    rw [W.straight_frac hS' (i := ρ * (j + 1)) (by ring_nf at hk ⊢; omega) (by ring_nf; omega) (t := 1 / 5)
      (by rw [hd, Nat.cast_sub (by ring_nf at hk ⊢; omega), hk']; push_cast; ring)]
    push_cast; ring
  have h2 : b (ρ * (j + 2)) = b k + ((3 / 2 : ℝ) : ℂ) * ((2 / 5 : ℂ) * (b (ρ * (j + 3)) - b k)) := by
    rw [W.straight_frac hS' (i := ρ * (j + 2)) (by ring_nf at hk ⊢; omega) (by ring_nf; omega) (t := 3 / 5)
      (by rw [hd, Nat.cast_sub (by ring_nf at hk ⊢; omega), hk']; push_cast; ring)]
    push_cast; ring
  refine W.conv.long_sweep (by ring_nf at hk ⊢; omega) (by ring_nf at hk ⊢; omega)
    (e := (2 / 5 : ℂ) * (b (ρ * (j + 3)) - b k)) ?_ ?_ hS'.2.1 (Or.inr ⟨?_, ?_, W.far _ m3⟩)
  · rw [norm_mul, hl]; norm_num
  · push_cast; ring
  · rw [← h1]; exact W.far _ m1
  · rw [← h2]; exact W.far _ m2

/-! ## The polygon around a side -/

theorem left_vert {k k' : ℕ} (hS : S k k') (i : ℕ) : 0 ≤ orient (b k) (b k') (b i) :=
  W.straight_orient (W.straight _ _ hS) (W.conv.convex k i)

theorem left_cont {k k' : ℕ} (hS : S k k') {w : ℂ} (hw : Contains b (6 * ρ) w) : 0 ≤ orient (b k) (b k') w :=
  W.straight_orient (W.straight _ _ hS) (hw k)

theorem left_zero {k k' : ℕ} (hS : S k k') : 0 < orient (b k) (b k') 0 := by
  rw [orient_zero]; exact (W.straight _ _ hS).2.1

/-- `z = 0` is on the inner side of a chord whose arc is no longer than the distance from `z` to an end. -/
theorem chord_zero {i j : ℕ} (hij : i < j) (hjM : j < i + 6 * ρ) (h : arcLen b i j ≤ ‖b i‖ ∨ arcLen b i j ≤ ‖b j‖) :
    0 ≤ orient (b i) (b j) 0 := by
  by_contra hc
  push_neg at hc
  have := cap_inner W.conv hij hjM (fun k => W.conv.inside k) hc
  simp only [zero_sub, norm_neg] at this
  rcases h with h | h <;> linarith [norm_nonneg (b i), norm_nonneg (b j)]

/-! ## The own mark is not at position 2 -/

theorem own_s {j kh : ℕ} {w : ℂ} {s : ℝ} {i : ℕ} (A : Apex b (6 * ρ) ρ q I i j kh w s) (h0 : i % 6 = 0) :
    w = 0 ∧ 1 < s ∧ s ^ 2 < 8 / 5 := by
  obtain ⟨hw0, hqs⟩ := A.own h0
  have hq := W.hq; have hq1 := W.hq1; have h1 := A.one_le
  refine ⟨hw0, ?_, by nlinarith⟩
  rcases h1.lt_or_eq with h | h
  · exact h
  · rw [← h] at hqs; linarith

/-- **§6, the own mark is not at position 2** of a long side run forward (integer end at sample `ρ j`, half end at
`kh`, position `j + 5/2`): a half-chunk next puts its mark nearer than 1 to `z`; a second long side puts its apex
`J'` nearer than `s/2` (Figure 11). -/
theorem not_pos_two_fwd {j kh : ℕ} (hj : I j) (hh : H kh) (hk : 2 * kh = ρ * (2 * j + 5)) (hS : S (ρ * j) kh)
    (h0 : (j + 2) % 6 = 0) : False := by
  obtain ⟨w, s, A⟩ := W.apexF j kh hj hh hk hS
  obtain ⟨hw0, hs1, hs8⟩ := W.own_s A h0
  subst hw0
  have hρ := W.rpos
  have hq := W.hq
  have hS' := W.straight _ _ hS
  have hk' := W.cast_half hk
  push_cast at hk'
  have hl := W.straight_len hS'
  have hd : ((kh - ρ * j : ℕ) : ℝ) = 5 / 2 * ρ := by
    rw [Nat.cast_sub (by ring_nf at hk ⊢; omega), hk']; push_cast; ring
  rw [hd, show 5 / 2 * (ρ : ℝ) / ρ = 5 / 2 by field_simp] at hl
  have hk2 : 2 * kh = ρ * (2 * (j + 2) + 1) := by rw [hk]; ring
  have hdl := A.dl
  have hl0 : ‖b kh‖ = s / 2 := by rw [zero_sub, norm_neg] at hdl; exact hdl
  rcases W.fwdH kh (j + 2) hh hk2 with h3 | ⟨h5, hS5⟩
  · -- a half-chunk to the mark at `j + 3`
    have hle : kh < ρ * (j + 2 + 1) := by ring_nf at hk ⊢; omega
    have hc : ((ρ * (j + 2 + 1) : ℕ) : ℝ) = ρ * ((j : ℝ) + 3) := by push_cast; ring
    have harc := W.arc_pos hle.le hk' hc
    have hPL := W.chord_le hle.le hk' hc
    have hin := W.chord_zero hle (by ring_nf at hk ⊢; omega) (Or.inl (by rw [harc, hl0]; linarith))
    have key := pos_two_half_chart hl A.dl A.dk hs1 hs8.le (W.left_zero hS) (W.left_vert hS _) hin
      (by linarith)
    rw [zero_sub, norm_neg] at key
    have hf := W.far (j + 2 + 1) (by omega)
    nlinarith [norm_nonneg (b (ρ * (j + 2 + 1)))]
  · -- a second long side to the mark at `j + 5`
    obtain ⟨w', s', A'⟩ := W.apexR (j + 2) kh hh h5 hk2 hS5
    have hS5' := W.straight _ _ hS5
    have hl5 := W.straight_len hS5'
    have hd5 : ((ρ * (j + 2 + 3) - kh : ℕ) : ℝ) = 5 / 2 * ρ := by
      rw [Nat.cast_sub (by ring_nf at hk ⊢; omega), hk']; push_cast; ring
    rw [hd5, show 5 / 2 * (ρ : ℝ) / ρ = 5 / 2 by field_simp] at hl5
    have hper : b (ρ * (j + 2 + 4)) = b (ρ * j) := by
      rw [show ρ * (j + 2 + 4) = ρ * j + 6 * ρ by ring, W.conv.periodic]
    have hrk := W.chord_le (a := ρ * (j + 2 + 3)) (c := ρ * (j + 2 + 4)) (x := (j : ℝ) + 5) (y := (j : ℝ) + 6)
      (by ring_nf; omega) (by push_cast; ring) (by push_cast; ring)
    rw [hper, norm_sub_rev] at hrk
    have hrk0 : b (ρ * (j + 2 + 3)) ≠ b (ρ * j) :=
      (W.conv.inj (s := ρ * j) (t := ρ * (j + 2 + 3)) (by ring_nf; omega) (by ring_nf; omega)).symm
    have hmin := A'.minq
    have hss : s' ≤ s := by
      obtain ⟨-, hqs⟩ := A.own h0
      have : s' ^ 2 ≤ s ^ 2 := by nlinarith
      nlinarith [A'.one_le]
    have key := pos_two_long_core (by rw [norm_sub_rev]; exact hl) hl5 (by linarith) hrk0 (W.left_vert hS _)
      (W.left_zero hS).le (W.left_zero hS5).le (W.left_cont hS A'.cont) (W.left_cont hS5 A'.cont) A.dl A'.dl
      A'.one_le hss
    rw [zero_sub, norm_neg] at key
    have ho := A'.other (by omega)
    nlinarith [A'.one_le]

open ComplexConjugate in
/-- **§6, the own mark is not at position 2** of a long side run backward (half end at `kh`, position `j + 5/2`,
integer end at sample `ρ (j + 5)`): the mirror of `not_pos_two_fwd`, through `w ↦ conj w`. -/
theorem not_pos_two_rev {j kh : ℕ} (hh : H kh) (hj : I (j + 5)) (hk : 2 * kh = ρ * (2 * j + 5))
    (hS : S kh (ρ * (j + 5))) (h0 : (j + 3) % 6 = 0) : False := by
  have hk2 : 2 * kh = ρ * (2 * (j + 2) + 1) := by rw [hk]; ring
  obtain ⟨w, s, A⟩ := W.apexR (j + 2) kh hh hj hk2 hS
  obtain ⟨hw0, hs1, hs8⟩ := W.own_s A (by omega)
  subst hw0
  have hρ := W.rpos
  have hq := W.hq
  have hS' := W.straight _ _ hS
  have hk' := W.cast_half hk
  push_cast at hk'
  have hl := W.straight_len hS'
  have hd : ((ρ * (j + 5) - kh : ℕ) : ℝ) = 5 / 2 * ρ := by
    rw [Nat.cast_sub (by ring_nf at hk ⊢; omega), hk']; push_cast; ring
  rw [hd, show 5 / 2 * (ρ : ℝ) / ρ = 5 / 2 by field_simp] at hl
  have hdl := A.dl
  have hl0 : ‖b kh‖ = s / 2 := by rw [zero_sub, norm_neg] at hdl; exact hdl
  have nc := fun a b => norm_conj_sub a b
  rcases W.revH kh j hh hk with h2 | ⟨hj0, hS0⟩
  · -- a half-chunk back to the mark at `j + 2`
    have hle : ρ * (j + 2) < kh := by ring_nf at hk ⊢; omega
    have hc : ((ρ * (j + 2) : ℕ) : ℝ) = ρ * ((j : ℝ) + 2) := by push_cast; ring
    have harc := W.arc_pos hle.le hc hk'
    have hPL := W.chord_le hle.le hc hk'
    have hin := W.chord_zero hle (by ring_nf at hk ⊢; omega) (Or.inr (by rw [harc, hl0]; linarith))
    have key := pos_two_half_chart (K := conj (b (ρ * (j + 5)))) (L := conj (b kh)) (P := conj (b (ρ * (j + 2))))
      (z := conj 0) (s := s) (by rw [nc, norm_sub_rev]; exact hl) (by rw [nc]; exact A.dl)
      (by rw [nc]; exact A.dk) hs1 hs8.le (by rw [orient_conj]; exact W.left_zero hS)
      (by rw [orient_conj]; exact W.left_vert hS _) (by rw [orient_conj]; exact hin)
      (by rw [nc, norm_sub_rev]; linarith)
    rw [nc, zero_sub, norm_neg] at key
    have hf := W.far (j + 2) (by omega)
    nlinarith [norm_nonneg (b (ρ * (j + 2)))]
  · -- a second long side back to the mark at `j`
    obtain ⟨w', s', A'⟩ := W.apexF j kh hj0 hh hk hS0
    have hS0' := W.straight _ _ hS0
    have hl0' := W.straight_len hS0'
    have hd0 : ((kh - ρ * j : ℕ) : ℝ) = 5 / 2 * ρ := by
      rw [Nat.cast_sub (by ring_nf at hk ⊢; omega), hk']; push_cast; ring
    rw [hd0, show 5 / 2 * (ρ : ℝ) / ρ = 5 / 2 by field_simp] at hl0'
    have hper : b (ρ * (j + 6)) = b (ρ * j) := by
      rw [show ρ * (j + 6) = ρ * j + 6 * ρ by ring, W.conv.periodic]
    have hrk := W.chord_le (a := ρ * (j + 5)) (c := ρ * (j + 6)) (x := (j : ℝ) + 5) (y := (j : ℝ) + 6)
      (by ring_nf; omega) (by push_cast; ring) (by push_cast; ring)
    rw [hper] at hrk
    have hrk0 : b (ρ * j) ≠ b (ρ * (j + 5)) :=
      W.conv.inj (s := ρ * j) (t := ρ * (j + 5)) (by ring_nf; omega) (by ring_nf; omega)
    have hss : s' ≤ s := by
      obtain ⟨-, hqs⟩ := A.own (by omega)
      have hmin := A'.minq
      have : s' ^ 2 ≤ s ^ 2 := by nlinarith
      nlinarith [A'.one_le]
    have key := pos_two_long_core (k := conj (b (ρ * (j + 5)))) (l := conj (b kh)) (r := conj (b (ρ * j)))
      (z := conj 0) (z' := conj w') (by rw [nc]; exact hl) (by rw [nc, norm_sub_rev]; exact hl0')
      (by rw [nc]; linarith) (fun h => hrk0 (star_injective h)) (by rw [orient_conj]; exact W.left_vert hS _)
      (by rw [orient_conj]; exact (W.left_zero hS).le) (by rw [orient_conj]; exact (W.left_zero hS0).le)
      (by rw [orient_conj]; exact W.left_cont hS A'.cont) (by rw [orient_conj]; exact W.left_cont hS0 A'.cont)
      (by rw [nc]; exact A.dl) (by rw [nc]; exact A'.dl) A'.one_le hss
    rw [nc, zero_sub, norm_neg] at key
    have ho := A'.other (by omega)
    nlinarith [A'.one_le]

/-! ## The own mark is not at position 1 -/

/-- The walk from a retained mark, by pieces: a unit chunk (one unit side, or two half-chunks), a 2-side, a long side,
or a half-chunk and then a long side. -/
theorem fwd_node {j : ℕ} (hj : I j) : I (j + 1) ∨ (I (j + 2) ∧ S (ρ * j) (ρ * (j + 2))) ∨
    (∃ k, H k ∧ 2 * k = ρ * (2 * j + 5) ∧ S (ρ * j) k) ∨
    (∃ k, H k ∧ 2 * k = ρ * (2 * j + 1) ∧ I (j + 3) ∧ S k (ρ * (j + 3))) := by
  rcases W.fwdI j hj with h | h | ⟨k, hk, hk2⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rcases W.fwdH k j hk hk2 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr ⟨k, hk, hk2, h1⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- The same backward. -/
theorem rev_node {j : ℕ} (hj : I (j + 3)) : I (j + 2) ∨ (I (j + 1) ∧ S (ρ * (j + 1)) (ρ * (j + 3))) ∨
    (∃ k, H k ∧ 2 * k = ρ * (2 * j + 1) ∧ S k (ρ * (j + 3))) ∨
    (∃ k, H k ∧ 2 * k = ρ * (2 * j + 5) ∧ I j ∧ S (ρ * j) k) := by
  rcases W.revI j hj with h | h | ⟨k, hk, hk2⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rcases W.revH k j hk hk2 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr ⟨k, hk, hk2, h1⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- A sweep of at least `150°` and less than `180°`: `dot ≤ 0` and `3 cross² ≤ dot²`. -/
theorem wide_view {k k' : ℕ} (h5 : 5 * π / 6 ≤ ang b k' - ang b k) (hπ : ang b k' - ang b k < π) :
    dot (b k) (b k') ≤ 0 ∧ 3 * cross (b k) (b k') ^ 2 ≤ dot (b k) (b k') ^ 2 := by
  rw [W.conv.sweep_cos, W.conv.sweep_sin]
  set Δ := ang b k' - ang b k
  have hpi := Real.pi_pos
  have hc : Real.cos Δ ≤ -(√3 / 2) := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi (x := 5 * π / 6) (y := Δ) (by positivity) hπ.le h5
    rwa [show 5 * π / 6 = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six] at this
  have r3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hc2 : 3 / 4 ≤ Real.cos Δ ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hsc := Real.sin_sq_add_cos_sq Δ
  have hr : 0 ≤ ‖b k‖ * ‖b k'‖ := by positivity
  refine ⟨mul_nonpos_of_nonneg_of_nonpos hr (by nlinarith [Real.sqrt_nonneg 3]), ?_⟩
  have : 3 * Real.sin Δ ^ 2 ≤ Real.cos Δ ^ 2 := by linarith
  have h2 := mul_le_mul_of_nonneg_left this (sq_nonneg (‖b k‖ * ‖b k'‖))
  nlinarith

/-- A point of `Q_x` is on the closed inner side of a chord whose arc is no longer than its distance to an end. -/
theorem chord_cont {i j : ℕ} (hij : i < j) (hjM : j < i + 6 * ρ) {w : ℂ} (hw : Contains b (6 * ρ) w)
    (h : arcLen b i j ≤ ‖w - b i‖ ∨ arcLen b i j ≤ ‖w - b j‖) : 0 ≤ orient (b i) (b j) w := by
  by_contra hc
  push_neg at hc
  have := cap_strict W.conv hij hjM hw hc
  rcases h with h | h
  · have : ‖w - b j‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    rw [sub_eq_zero.1 (norm_eq_zero.1 this)] at hc
    simp [orient] at hc
    linarith
  · have : ‖w - b i‖ = 0 := le_antisymm (by linarith [norm_nonneg (w - b j)]) (norm_nonneg _)
    rw [sub_eq_zero.1 (norm_eq_zero.1 this)] at hc
    simp only [orient, sub_self, Complex.zero_re, Complex.zero_im, mul_zero, zero_mul, sub_zero] at hc
    linarith

theorem ang_period6 (j : ℕ) : ang b (ρ * (j + 6)) = ang b (ρ * j) + 2 * π := by
  have := W.conv.ang_add_period (ρ * j)
  rwa [show ρ * j + 6 * ρ = ρ * (j + 6) by ring] at this

theorem far_chunk {j : ℕ} (h0 : j % 6 ≠ 0) (hD : 25 / 16 ≤ ‖b (ρ * j)‖ ∨ 25 / 16 ≤ ‖b (ρ * (j + 1))‖) :
    0 ≤ ang b (ρ * (j + 1)) - ang b (ρ * j) ∧ ang b (ρ * (j + 1)) - ang b (ρ * j) ≤ π / 2 ∧
      Real.sin (ang b (ρ * (j + 1)) - ang b (ρ * j)) ≤ 16 / 25 := by
  have hρ := W.rpos
  have hle : ρ * j ≤ ρ * (j + 1) := Nat.mul_le_mul_left _ (Nat.le_succ j)
  have ha := W.arc_pos hle (cast_pos_eq j) (cast_pos_eq (j + 1))
  obtain ⟨hπ, hc, hs⟩ := W.conv.far_sweep hle (by ring_nf; omega) (c := 1) (D := 25 / 16) (by norm_num) hD
    (by rw [ha]; push_cast; linarith)
  refine ⟨W.conv.sweep_nonneg hle, ?_, by rw [show (1 : ℝ) / (25 / 16) = 16 / 25 by norm_num] at hs; exact hs⟩
  by_contra h
  push_neg at h
  have := Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith [Real.pi_pos])
  linarith

/-- **§6, own mark at position 1, the remaining pattern** (half-chunk to `p₁`, three unit chunks to `k`), forward:
the long side from the mark `j` to the half node `kh`, own mark at `j + 1`, `p₁` the mark `j + 3`. -/
theorem not_pos_one_fwd_last {j kh : ℕ} (hj : I j) (hh : H kh) (hk : 2 * kh = ρ * (2 * j + 5))
    (hS : S (ρ * j) kh) (h0 : (j + 1) % 6 = 0) (h3 : I (j + 3)) : False := by
  obtain ⟨w, s, A⟩ := W.apexF j kh hj hh hk hS
  have hρ := W.rpos
  have hS' := W.straight _ _ hS
  have hk' := W.cast_half hk
  push_cast at hk'
  have hl := W.straight_len hS'
  have hd : ((kh - ρ * j : ℕ) : ℝ) = 5 / 2 * ρ := by
    rw [Nat.cast_sub (by ring_nf at hk ⊢; omega), hk']; push_cast; ring
  rw [hd, show 5 / 2 * (ρ : ℝ) / ρ = 5 / 2 by field_simp] at hl
  have hk2 : 2 * kh = ρ * (2 * (j + 2) + 1) := by rw [hk]; ring
  -- the sweeps
  have hper := W.ang_period6 j
  have hown : ang b kh - ang b (ρ * j) < π := W.conv.sweep_lt_pi_of_cross (by ring_nf at hk ⊢; omega) hS'.2.1
  have hhalf : ang b (ρ * (j + 3)) - ang b kh ≤ π / 6 := W.half_sw_before (j := j + 2) hk2 (by omega)
  have u34 : ang b (ρ * (j + 4)) - ang b (ρ * (j + 3)) ≤ π / 3 := W.unit_sw (j := j + 3) (by omega) (by omega)
  have u45 : ang b (ρ * (j + 5)) - ang b (ρ * (j + 4)) ≤ π / 3 := W.unit_sw (j := j + 4) (by omega) (by omega)
  have u56 : ang b (ρ * (j + 6)) - ang b (ρ * (j + 5)) ≤ π / 3 := W.unit_sw (j := j + 5) (by omega) (by omega)
  obtain ⟨hd0, h3c⟩ := W.wide_view (k := ρ * j) (k' := kh) (by linarith) hown
  -- the points
  have hQ : b (ρ * (j + 2)) = b (ρ * j) + (4 / 5 : ℂ) * (b kh - b (ρ * j)) := by
    rw [W.straight_frac hS' (i := ρ * (j + 2)) (by ring_nf; omega) (by ring_nf at hk ⊢; omega) (t := 4 / 5)
      (by rw [hd, Nat.cast_sub (by ring_nf; omega)]; push_cast; ring)]
    push_cast; ring
  have hle3 : kh < ρ * (j + 3) := by ring_nf at hk ⊢; omega
  have hc3 : ((ρ * (j + 3) : ℕ) : ℝ) = ρ * ((j : ℝ) + 3) := by push_cast; ring
  have harc := W.arc_pos hle3.le hk' hc3
  have hPL := W.chord_le hle3.le hk' hc3
  have hf3 := W.far (j + 3) (by omega)
  have hbper : b (ρ * (j + 6)) = b (ρ * j) := by
    rw [show ρ * (j + 6) = ρ * j + 6 * ρ by ring, W.conv.periodic]
  have hn3 := W.conv.norm_pos' (ρ * (j + 3))
  have hB : b (ρ * j) - 0 = ((‖b (ρ * (j + 6))‖ / ‖b (ρ * (j + 3))‖ : ℝ) : ℂ) * ((b (ρ * (j + 3)) - 0) *
      cis ((ang b (ρ * (j + 4)) - ang b (ρ * (j + 3))) + (ang b (ρ * (j + 6)) - ang b (ρ * (j + 4))))) := by
    rw [sub_zero, sub_zero, ← hbper]
    have e3 := W.conv.polar_ang (ρ * (j + 3))
    have e6 := W.conv.polar_ang (ρ * (j + 6))
    have hn3' := hn3
    generalize ‖b (ρ * (j + 3))‖ = n3 at e3 hn3' ⊢
    generalize ‖b (ρ * (j + 6))‖ = n6 at e6 ⊢
    have hc : cis (ang b (ρ * (j + 6))) = cis (ang b (ρ * (j + 3))) *
        cis ((ang b (ρ * (j + 4)) - ang b (ρ * (j + 3))) + (ang b (ρ * (j + 6)) - ang b (ρ * (j + 4)))) := by
      rw [← cis_add]; congr 1; ring
    rw [e3, e6, hc]
    have : (n3 : ℂ) ≠ 0 := by exact_mod_cast hn3'.ne'
    push_cast
    field_simp
  exact pos_one_chart (K := b (ρ * j)) (L := b kh) (P := b (ρ * (j + 3))) (Q := b (ρ * (j + 2))) (z := 0) (wJ := w)
    hl hQ (W.left_zero hS) (by rw [sub_zero]; exact W.far _ (by omega)) (by simpa using hd0)
    (by simpa using h3c) A.dl (W.left_cont hS A.cont) A.one_le W.hq (A.marks (j + 3) h3 (by omega))
    (W.left_vert hS _) (by linarith)
    (W.chord_cont hle3 (by ring_nf at hk ⊢; omega) A.cont (Or.inl (by rw [harc, A.dl]; linarith [A.one_le])))
    (W.chord_zero hle3 (by ring_nf at hk ⊢; omega) (Or.inr (by rw [harc]; linarith))) hB
    (div_pos (W.conv.norm_pos' _) hn3) (W.conv.sweep_nonneg (by ring_nf; omega))
    (fun hD => (W.far_chunk (j := j + 3) (by omega) (Or.inl (by simpa using hD))).2)
    (W.conv.sweep_nonneg (by ring_nf; omega)) (by linarith)

/-- **§6, the own mark is not at position 1** of a long side run forward (integer end at the mark `j`, half end `kh`):
the rest, of length `7/2` from `l`, is a long side and a unit chunk, a half-chunk with a 2-side and a unit chunk
(either order), a half-chunk with a long side and a half-chunk (either order), each sweeping too little with the own
side, or a half-chunk and three unit chunks (`not_pos_one_fwd_last`). -/
theorem not_pos_one_fwd {j kh : ℕ} (hj : I j) (hh : H kh) (hk : 2 * kh = ρ * (2 * j + 5))
    (hS : S (ρ * j) kh) (h0 : (j + 1) % 6 = 0) : False := by
  have hρ := W.rpos
  have hS' := W.straight _ _ hS
  have hk2 : 2 * kh = ρ * (2 * (j + 2) + 1) := by rw [hk]; ring
  have hper := W.ang_period6 j
  have hown : ang b kh - ang b (ρ * j) < π := W.conv.sweep_lt_pi_of_cross (by ring_nf at hk ⊢; omega) hS'.2.1
  have hend : I (j + 6) := (W.Iper j).2 hj
  have ovr := fun (k k' : ℕ) (hS : S k k') (h1 : k < ρ * (j + 6)) (h2 : ρ * (j + 6) < k') => W.noI k k' _ hS h1 h2 hend
  rcases W.fwdH kh (j + 2) hh hk2 with h3 | ⟨h5, hS5⟩
  · have hhalf : ang b (ρ * (j + 3)) - ang b kh ≤ π / 6 := W.half_sw_before (j := j + 2) hk2 (by omega)
    rcases W.fwd_node h3 with h4 | ⟨h5, hT⟩ | ⟨k, hHk, hk', hL⟩ | ⟨k, -, hk', h6, hL⟩
    · -- a unit chunk to `j + 4`
      have u34 : ang b (ρ * (j + 4)) - ang b (ρ * (j + 3)) ≤ π / 3 := W.unit_sw (j := j + 3) (by omega) (by omega)
      rcases W.fwd_node h4 with h5 | ⟨h6, hT⟩ | ⟨k, -, hk', hL⟩ | ⟨k, -, hk', -, hL⟩
      · rcases W.fwd_node h5 with h6 | ⟨-, hT⟩ | ⟨k, -, hk', hL⟩ | ⟨k, -, hk', -, hL⟩
        · exact W.not_pos_one_fwd_last hj hh hk hS h0 h3
        · exact ovr _ _ hT (by ring_nf; omega) (by ring_nf; omega)
        · exact ovr _ _ hL (by ring_nf; omega) (by ring_nf at hk' ⊢; omega)
        · exact ovr _ _ hL (by ring_nf at hk' ⊢; omega) (by ring_nf; omega)
      · -- `H U T`
        have t : ang b (ρ * (j + 6)) - ang b (ρ * (j + 4)) ≤ π / 2 := W.two_sw (j := j + 4) hT (by omega)
        linarith
      · exact ovr _ _ hL (by ring_nf; omega) (by ring_nf at hk' ⊢; omega)
      · exact ovr _ _ hL (by ring_nf at hk' ⊢; omega) (by ring_nf; omega)
    · -- `H T U`
      have t : ang b (ρ * (j + 5)) - ang b (ρ * (j + 3)) ≤ π / 2 := W.two_sw (j := j + 3) hT (by omega)
      rcases W.fwd_node h5 with h6 | ⟨-, hT⟩ | ⟨k, -, hk', hL⟩ | ⟨k, -, hk', -, hL⟩
      · have u : ang b (ρ * (j + 6)) - ang b (ρ * (j + 5)) ≤ π / 3 := W.unit_sw (j := j + 5) (by omega) (by omega)
        linarith
      · exact ovr _ _ hT (by ring_nf; omega) (by ring_nf; omega)
      · exact ovr _ _ hL (by ring_nf; omega) (by ring_nf at hk' ⊢; omega)
      · exact ovr _ _ hL (by ring_nf at hk' ⊢; omega) (by ring_nf; omega)
    · -- `H L H`
      have l : ang b k - ang b (ρ * (j + 3)) < 2 * π / 3 :=
        W.long_sw_f (j := j + 3) hL hk' (by omega) (by omega) (by omega)
      rcases W.fwdH k (j + 5) hHk (by rw [hk']; ring) with h6 | ⟨-, hL'⟩
      · have h : ang b (ρ * (j + 6)) - ang b k ≤ π / 6 :=
          W.half_sw_before (j := j + 5) (by rw [hk']; ring) (by omega)
        linarith
      · exact ovr _ _ hL' (by ring_nf at hk' ⊢; omega) (by ring_nf; omega)
    · -- `H H L`
      have h : ang b k - ang b (ρ * (j + 3)) ≤ π / 6 := W.half_sw_after (j := j + 3) hk' (by omega)
      have l : ang b (ρ * (j + 6)) - ang b k < 2 * π / 3 :=
        W.long_sw_r (j := j + 3) hL hk' (by omega) (by omega) (by omega)
      linarith
  · -- `L U`
    have l : ang b (ρ * (j + 5)) - ang b kh < 2 * π / 3 :=
      W.long_sw_r (j := j + 2) hS5 hk2 (by omega) (by omega) (by omega)
    rcases W.fwd_node h5 with h6 | ⟨-, hT⟩ | ⟨k, -, hk', hL⟩ | ⟨k, -, hk', -, hL⟩
    · have u : ang b (ρ * (j + 6)) - ang b (ρ * (j + 5)) ≤ π / 3 := W.unit_sw (j := j + 5) (by omega) (by omega)
      linarith
    · exact ovr _ _ hT (by ring_nf; omega) (by ring_nf; omega)
    · exact ovr _ _ hL (by ring_nf; omega) (by ring_nf at hk' ⊢; omega)
    · exact ovr _ _ hL (by ring_nf at hk' ⊢; omega) (by ring_nf; omega)

open ComplexConjugate in
/-- **§6, own mark at position 1, the remaining pattern**, backward: the long side from the half node `kh` (position
`j + 13/2`) to the mark `j + 9`, own mark at `j + 8`, `p₁` the mark `j + 6`, three unit chunks back to `j + 3`; the
mirror of `not_pos_one_fwd_last` through `w ↦ conj w`. -/
theorem not_pos_one_rev_last {j kh : ℕ} (hh : H kh) (hj : I (j + 9)) (hk : 2 * kh = ρ * (2 * j + 13))
    (hS : S kh (ρ * (j + 9))) (h0 : (j + 8) % 6 = 0) (h6 : I (j + 6)) : False := by
  have hk6 : 2 * kh = ρ * (2 * (j + 6) + 1) := by rw [hk]; ring
  obtain ⟨w, s, A⟩ := W.apexR (j + 6) kh hh hj hk6 hS
  have hρ := W.rpos
  have hS' := W.straight _ _ hS
  have hk' := W.cast_half hk
  push_cast at hk'
  have hl := W.straight_len hS'
  have hd : ((ρ * (j + 9) - kh : ℕ) : ℝ) = 5 / 2 * ρ := by
    rw [Nat.cast_sub (by ring_nf at hk ⊢; omega), hk']; push_cast; ring
  rw [hd, show 5 / 2 * (ρ : ℝ) / ρ = 5 / 2 by field_simp] at hl
  -- the sweeps
  have hper : ang b (ρ * (j + 9)) = ang b (ρ * (j + 3)) + 2 * π := W.ang_period6 (j + 3)
  have hown : ang b (ρ * (j + 9)) - ang b kh < π :=
    W.conv.sweep_lt_pi_of_cross (by ring_nf at hk ⊢; omega) hS'.2.1
  have hhalf : ang b kh - ang b (ρ * (j + 6)) ≤ π / 6 := W.half_sw_after (j := j + 6) hk6 (by omega)
  have u34 : ang b (ρ * (j + 4)) - ang b (ρ * (j + 3)) ≤ π / 3 := W.unit_sw (j := j + 3) (by omega) (by omega)
  have u45 : ang b (ρ * (j + 5)) - ang b (ρ * (j + 4)) ≤ π / 3 := W.unit_sw (j := j + 4) (by omega) (by omega)
  have u56 : ang b (ρ * (j + 6)) - ang b (ρ * (j + 5)) ≤ π / 3 := W.unit_sw (j := j + 5) (by omega) (by omega)
  obtain ⟨hd0, h3c⟩ := W.wide_view (k := kh) (k' := ρ * (j + 9)) (by linarith) hown
  -- the points
  have hQ : b (ρ * (j + 7)) = b (ρ * (j + 9)) + ((4 / 5 : ℝ) : ℂ) * (b kh - b (ρ * (j + 9))) := by
    rw [W.straight_frac hS' (i := ρ * (j + 7)) (by ring_nf at hk ⊢; omega) (by ring_nf; omega) (t := 1 / 5)
      (by rw [hd, Nat.cast_sub (by ring_nf at hk ⊢; omega), hk']; push_cast; ring)]
    push_cast; ring
  have hle6 : ρ * (j + 6) < kh := by ring_nf at hk ⊢; omega
  have hc6 : ((ρ * (j + 6) : ℕ) : ℝ) = ρ * ((j : ℝ) + 6) := by push_cast; ring
  have harc := W.arc_pos hle6.le hc6 hk'
  have hPL := W.chord_le hle6.le hc6 hk'
  have hf6 := W.far (j + 6) (by omega)
  have hbper : b (ρ * (j + 9)) = b (ρ * (j + 3)) := by
    rw [show ρ * (j + 9) = ρ * (j + 3) + 6 * ρ by ring, W.conv.periodic]
  have hn6 := W.conv.norm_pos' (ρ * (j + 6))
  have nc := fun a b => norm_conj_sub a b
  have dc : ∀ u v : ℂ, dot u v = dot v u := fun u v => by simp only [dot]; ring
  have cs : ∀ u v : ℂ, cross u v ^ 2 = cross v u ^ 2 := fun u v => by simp only [cross]; ring
  have hB : conj (b (ρ * (j + 9))) - conj 0 = ((‖b (ρ * (j + 3))‖ / ‖b (ρ * (j + 6))‖ : ℝ) : ℂ) *
      ((conj (b (ρ * (j + 6))) - conj 0) *
        cis ((ang b (ρ * (j + 6)) - ang b (ρ * (j + 5))) + (ang b (ρ * (j + 5)) - ang b (ρ * (j + 3))))) := by
    rw [map_zero, sub_zero, sub_zero, hbper]
    have e3 := W.conv.polar_ang (ρ * (j + 3))
    have e6 := W.conv.polar_ang (ρ * (j + 6))
    have hn6' := hn6
    generalize ‖b (ρ * (j + 3))‖ = n3 at e3 ⊢
    generalize ‖b (ρ * (j + 6))‖ = n6 at e6 hn6' ⊢
    have hc : cis (-ang b (ρ * (j + 3))) = cis (-ang b (ρ * (j + 6))) *
        cis ((ang b (ρ * (j + 6)) - ang b (ρ * (j + 5))) + (ang b (ρ * (j + 5)) - ang b (ρ * (j + 3)))) := by
      rw [← cis_add]; congr 1; ring
    rw [e3, e6, map_mul, map_mul, conj_cis, conj_cis, Complex.conj_ofReal, Complex.conj_ofReal, hc]
    have : (n6 : ℂ) ≠ 0 := by exact_mod_cast hn6'.ne'
    push_cast
    field_simp
  have hM6 : kh < ρ * (j + 6) + 6 * ρ := by ring_nf at hk ⊢; omega
  have hPJ := W.chord_cont hle6 hM6 A.cont (Or.inr (by rw [harc, A.dl]; linarith [A.one_le]))
  have hPz := W.chord_zero hle6 hM6 (Or.inl (by rw [harc]; linarith))
  exact pos_one_chart (K := conj (b (ρ * (j + 9)))) (L := conj (b kh)) (P := conj (b (ρ * (j + 6))))
    (Q := conj (b (ρ * (j + 7)))) (z := conj 0) (wJ := conj w)
    (by rw [nc, norm_sub_rev]; exact hl)
    (by rw [hQ, map_add, map_mul, map_sub, Complex.conj_ofReal]; push_cast; ring)
    (by rw [orient_conj]; exact W.left_zero hS) (by rw [nc, sub_zero]; exact W.far _ (by omega))
    (by rw [← map_sub, ← map_sub, dot_conj, sub_zero, sub_zero, dc]; exact hd0)
    (by rw [← map_sub, ← map_sub, dot_conj, cross_conj, neg_sq, sub_zero, sub_zero, dc, cs]; exact h3c)
    (by rw [nc]; exact A.dl) (by rw [orient_conj]; exact W.left_cont hS A.cont) A.one_le W.hq
    (by rw [nc]; exact A.marks (j + 6) h6 (by omega)) (by rw [orient_conj]; exact W.left_vert hS _)
    (by rw [nc, norm_sub_rev]; linarith)
    (by rw [orient_conj]; exact hPJ) (by rw [orient_conj]; exact hPz)
    hB (div_pos (W.conv.norm_pos' _) hn6) (W.conv.sweep_nonneg (by ring_nf; omega))
    (fun hD => (W.far_chunk (j := j + 5) (by omega) (Or.inr (by rw [nc, sub_zero] at hD; exact hD))).2)
    (W.conv.sweep_nonneg (by ring_nf; omega)) (by linarith)

/-- **§6, the own mark is not at position 1** of a long side run backward (half end `kh` at position `j + 13/2`,
integer end at the mark `j + 9`): the mirror of `not_pos_one_fwd`, the rest of length `7/2` walked back from `l`. -/
theorem not_pos_one_rev {j kh : ℕ} (hh : H kh) (hj : I (j + 9)) (hk : 2 * kh = ρ * (2 * j + 13))
    (hS : S kh (ρ * (j + 9))) (h0 : (j + 8) % 6 = 0) : False := by
  have hρ := W.rpos
  have hS' := W.straight _ _ hS
  have hper : ang b (ρ * (j + 9)) = ang b (ρ * (j + 3)) + 2 * π := W.ang_period6 (j + 3)
  have hown : ang b (ρ * (j + 9)) - ang b kh < π :=
    W.conv.sweep_lt_pi_of_cross (by ring_nf at hk ⊢; omega) hS'.2.1
  have hend : I (j + 3) := (W.Iper (j + 3)).1 hj
  have ovr := fun (k k' : ℕ) (hS : S k k') (h1 : k < ρ * (j + 3)) (h2 : ρ * (j + 3) < k') =>
    W.noI k k' _ hS h1 h2 hend
  rcases W.revH kh (j + 4) hh (by rw [hk]; ring) with h6 | ⟨h4, hL⟩
  · have hhalf : ang b kh - ang b (ρ * (j + 6)) ≤ π / 6 :=
      W.half_sw_after (j := j + 6) (by rw [hk]; ring) (by omega)
    rcases W.rev_node (j := j + 3) h6 with h5 | ⟨h4, hT⟩ | ⟨k, hHk, hk', hL⟩ | ⟨k, -, hk', h3, hL⟩
    · -- a unit chunk back to `j + 5`
      have u56 : ang b (ρ * (j + 6)) - ang b (ρ * (j + 5)) ≤ π / 3 :=
        W.unit_sw (j := j + 5) (by omega) (by omega)
      rcases W.rev_node (j := j + 2) h5 with h4 | ⟨h3, hT⟩ | ⟨k, -, hk', hL⟩ | ⟨k, -, hk', -, hL⟩
      · rcases W.rev_node (j := j + 1) h4 with h3 | ⟨-, hT⟩ | ⟨k, -, hk', hL⟩ | ⟨k, -, hk', -, hL⟩
        · exact W.not_pos_one_rev_last hh hj hk hS h0 h6
        · exact ovr _ _ hT (by ring_nf; omega) (by ring_nf; omega)
        · exact ovr _ _ hL (by ring_nf at hk' ⊢; omega) (by ring_nf; omega)
        · exact ovr _ _ hL (by ring_nf; omega) (by ring_nf at hk' ⊢; omega)
      · -- `H U T`
        have t : ang b (ρ * (j + 5)) - ang b (ρ * (j + 3)) ≤ π / 2 := W.two_sw (j := j + 3) hT (by omega)
        linarith
      · exact ovr _ _ hL (by ring_nf at hk' ⊢; omega) (by ring_nf; omega)
      · exact ovr _ _ hL (by ring_nf; omega) (by ring_nf at hk' ⊢; omega)
    · -- `H T U`
      have t : ang b (ρ * (j + 6)) - ang b (ρ * (j + 4)) ≤ π / 2 := W.two_sw (j := j + 4) hT (by omega)
      rcases W.rev_node (j := j + 1) h4 with h3 | ⟨-, hT⟩ | ⟨k, -, hk', hL⟩ | ⟨k, -, hk', -, hL⟩
      · have u : ang b (ρ * (j + 4)) - ang b (ρ * (j + 3)) ≤ π / 3 := W.unit_sw (j := j + 3) (by omega) (by omega)
        linarith
      · exact ovr _ _ hT (by ring_nf; omega) (by ring_nf; omega)
      · exact ovr _ _ hL (by ring_nf at hk' ⊢; omega) (by ring_nf; omega)
      · exact ovr _ _ hL (by ring_nf; omega) (by ring_nf at hk' ⊢; omega)
    · -- `H L H`
      have l : ang b (ρ * (j + 6)) - ang b k < 2 * π / 3 :=
        W.long_sw_r (j := j + 3) hL hk' (by omega) (by omega) (by omega)
      rcases W.revH k (j + 1) hHk (by rw [hk']; ring) with h3 | ⟨-, hL'⟩
      · have h : ang b k - ang b (ρ * (j + 3)) ≤ π / 6 :=
          W.half_sw_after (j := j + 3) (by rw [hk']) (by omega)
        linarith
      · exact ovr _ _ hL' (by ring_nf; omega) (by ring_nf at hk' ⊢; omega)
    · -- `H H L`
      have h : ang b (ρ * (j + 6)) - ang b k ≤ π / 6 := W.half_sw_before (j := j + 5) (by rw [hk']; ring) (by omega)
      have l : ang b k - ang b (ρ * (j + 3)) < 2 * π / 3 :=
        W.long_sw_f (j := j + 3) hL hk' (by omega) (by omega) (by omega)
      linarith
  · -- `L U`
    have l : ang b kh - ang b (ρ * (j + 4)) < 2 * π / 3 :=
      W.long_sw_f (j := j + 4) hL (by rw [hk]; ring) (by omega) (by omega) (by omega)
    rcases W.rev_node (j := j + 1) h4 with h3 | ⟨-, hT⟩ | ⟨k, -, hk', hL⟩ | ⟨k, -, hk', -, hL⟩
    · have u : ang b (ρ * (j + 4)) - ang b (ρ * (j + 3)) ≤ π / 3 := W.unit_sw (j := j + 3) (by omega) (by omega)
      linarith
    · exact ovr _ _ hT (by ring_nf; omega) (by ring_nf; omega)
    · exact ovr _ _ hL (by ring_nf at hk' ⊢; omega) (by ring_nf; omega)
    · exact ovr _ _ hL (by ring_nf; omega) (by ring_nf at hk' ⊢; omega)

/-! ## The kite (6.2), four unit chunks, the extra pieces -/

theorem frac_at {k k' i : ℕ} (hS : S k k') {x x' y t : ℝ} (hk : (k : ℝ) = ρ * x) (hk' : (k' : ℝ) = ρ * x')
    (hi : (i : ℝ) = ρ * y) (hki : k ≤ i) (hik : i ≤ k') (ht : y - x = t * (x' - x)) :
    b i = b k + (t : ℂ) * (b k' - b k) :=
  W.straight_frac (W.straight _ _ hS) hki hik (by
    rw [Nat.cast_sub hki, Nat.cast_sub (hki.trans hik), hk, hk', hi,
      show (ρ : ℝ) * y - ρ * x = ρ * (y - x) by ring, ht]; ring)

theorem len_at {k k' : ℕ} (hS : S k k') {x x' : ℝ} (hk : (k : ℝ) = ρ * x) (hk' : (k' : ℝ) = ρ * x') :
    ‖b k' - b k‖ = x' - x := by
  have h := W.straight_len (W.straight _ _ hS)
  rw [Nat.cast_sub (W.straight _ _ hS).1.le, hk, hk'] at h
  rw [h]; field_simp [W.rpos'.ne']

theorem chord_int (a d : ℕ) : ‖b (ρ * (a + d)) - b (ρ * a)‖ ≤ d := by
  have h := W.chord_le (Nat.mul_le_mul_left ρ (Nat.le_add_right a d)) (cast_pos_eq a) (cast_pos_eq (a + d))
  push_cast at h; linarith

omit W in
theorem conj_comb (a c : ℂ) (s : ℝ) :
    starRingEnd ℂ (a + (s : ℂ) * (c - a)) = starRingEnd ℂ a + (s : ℂ) * (starRingEnd ℂ c - starRingEnd ℂ a) := by
  simp only [map_add, map_mul, map_sub, Complex.conj_ofReal]

/-- **(6.2)**, the own sweep: with `L(y,k) = L(y,l) = 1` (`q|k|² = q|l|² = 1`) and `|k − l| = 2`, `z` sees the own
2-side at `π − β` with `cos (π − β) = 1 − 2q` (the inscribed angle; `kite_frame` gives the chart `z = (0, t)`,
`q (1 + t²) = 1`). -/
theorem kite_cos {j : ℕ} (hS : S (ρ * j) (ρ * (j + 2))) (hk : q * ‖b (ρ * (j + 2))‖ ^ 2 = 1)
    (hl : q * ‖b (ρ * j)‖ ^ 2 = 1) : Real.cos (ang b (ρ * (j + 2)) - ang b (ρ * j)) = 1 - 2 * q := by
  have hlen := W.len_at hS (cast_pos_eq j) (cast_pos_eq (j + 2))
  push_cast at hlen
  rw [show (j : ℝ) + 2 - j = 2 by ring] at hlen
  have hc := W.conv.sweep_cos (ρ * j) (ρ * (j + 2))
  have hdot : dot (b (ρ * j)) (b (ρ * (j + 2))) =
      (‖b (ρ * j)‖ ^ 2 + ‖b (ρ * (j + 2))‖ ^ 2 - ‖b (ρ * (j + 2)) - b (ρ * j)‖ ^ 2) / 2 := by
    rw [norm_sq_eq_re_im, norm_sq_eq_re_im, norm_sq_eq_re_im]
    simp only [dot, Complex.sub_re, Complex.sub_im]; ring
  rw [hdot, hlen] at hc
  have hA := W.conv.norm_pos' (ρ * j)
  have hB := W.conv.norm_pos' (ρ * (j + 2))
  generalize ‖b (ρ * j)‖ = A at hA hc hl
  generalize ‖b (ρ * (j + 2))‖ = B at hB hc hk
  have hAB : A = B := by
    have hq0 : 0 < q := by linarith [W.hq]
    have : A ^ 2 = B ^ 2 := by nlinarith
    exact (pow_left_inj₀ hA.le hB.le (by norm_num)).1 this
  subst hAB
  linear_combination q * hc.symm - (Real.cos (ang b (ρ * (j + 2)) - ang b (ρ * j)) - 1) * hl

theorem kite_bend_pos {j : ℕ} (hS : S (ρ * j) (ρ * (j + 2))) : 0 < kiteBend b ρ j := by
  have hρ := W.rpos
  have := W.conv.sweep_lt_pi_of_cross (k := ρ * j) (k' := ρ * (j + 2)) (by ring_nf; omega) (W.straight _ _ hS).2.1
  unfold kiteBend; linarith

/-- The rest of `∂Q_x`, from `k` back to `l`, sweeps `π + β`. -/
theorem kite_rest (j : ℕ) : ang b (ρ * (j + 6)) - ang b (ρ * (j + 2)) = π + kiteBend b ρ j := by
  have := W.ang_period6 j
  unfold kiteBend; linarith

/-- **§6, four unit chunks**: they sweep at most `4 · 60°`, so `β ≤ π/3`. -/
theorem pattern_units {j : ℕ} (h0 : (j + 1) % 6 = 0) : kiteBend b ρ j ≤ π / 3 := by
  have := W.kite_rest j
  have u2 : ang b (ρ * (j + 3)) - ang b (ρ * (j + 2)) ≤ π / 3 := W.unit_sw (j := j + 2) (by omega) (by omega)
  have u3 : ang b (ρ * (j + 4)) - ang b (ρ * (j + 3)) ≤ π / 3 := W.unit_sw (j := j + 3) (by omega) (by omega)
  have u4 : ang b (ρ * (j + 5)) - ang b (ρ * (j + 4)) ≤ π / 3 := W.unit_sw (j := j + 4) (by omega) (by omega)
  have u5 : ang b (ρ * (j + 6)) - ang b (ρ * (j + 5)) ≤ π / 3 := W.unit_sw (j := j + 5) (by omega) (by omega)
  linarith

/-- **§6, a 2-side with two unit chunks** (any order): at most `210°`, so `β ≤ π/6`. -/
theorem pattern_two {j : ℕ} (h0 : (j + 1) % 6 = 0)
    (hT : S (ρ * (j + 2)) (ρ * (j + 4)) ∨ S (ρ * (j + 3)) (ρ * (j + 5)) ∨ S (ρ * (j + 4)) (ρ * (j + 6))) :
    kiteBend b ρ j ≤ π / 6 := by
  have := W.kite_rest j
  have u2 : ang b (ρ * (j + 3)) - ang b (ρ * (j + 2)) ≤ π / 3 := W.unit_sw (j := j + 2) (by omega) (by omega)
  have u3 : ang b (ρ * (j + 4)) - ang b (ρ * (j + 3)) ≤ π / 3 := W.unit_sw (j := j + 3) (by omega) (by omega)
  have u4 : ang b (ρ * (j + 5)) - ang b (ρ * (j + 4)) ≤ π / 3 := W.unit_sw (j := j + 4) (by omega) (by omega)
  have u5 : ang b (ρ * (j + 6)) - ang b (ρ * (j + 5)) ≤ π / 3 := W.unit_sw (j := j + 5) (by omega) (by omega)
  rcases hT with hT | hT | hT
  · have t : ang b (ρ * (j + 4)) - ang b (ρ * (j + 2)) ≤ π / 2 := W.two_sw (j := j + 2) hT (by omega)
    linarith
  · have t : ang b (ρ * (j + 5)) - ang b (ρ * (j + 3)) ≤ π / 2 := W.two_sw (j := j + 3) hT (by omega)
    linarith
  · have t : ang b (ρ * (j + 6)) - ang b (ρ * (j + 4)) ≤ π / 2 := W.two_sw (j := j + 4) hT (by omega)
    linarith

/-- **§6, two 2-sides**: at most `180°`, so `β ≤ 0`, impossible. -/
theorem pattern_twotwo {j : ℕ} (h0 : (j + 1) % 6 = 0) (hT : S (ρ * (j + 2)) (ρ * (j + 4)))
    (hT' : S (ρ * (j + 4)) (ρ * (j + 6))) : kiteBend b ρ j ≤ 0 := by
  have := W.kite_rest j
  have t : ang b (ρ * (j + 4)) - ang b (ρ * (j + 2)) ≤ π / 2 := W.two_sw (j := j + 2) hT (by omega)
  have t' : ang b (ρ * (j + 6)) - ang b (ρ * (j + 4)) ≤ π / 2 := W.two_sw (j := j + 4) hT' (by omega)
  linarith

/-- **§6, a long side with a half-chunk and a unit chunk** (the four orders `LHU`, `HLU`, `ULH`, `UHL`): less than
`210°`, so `β < π/6`. -/
theorem pattern_long {j kh : ℕ} (h0 : (j + 1) % 6 = 0)
    (h : (S (ρ * (j + 2)) kh ∧ 2 * kh = ρ * (2 * (j + 2) + 5)) ∨ (S kh (ρ * (j + 5)) ∧ 2 * kh = ρ * (2 * (j + 2) + 1)) ∨
      (S (ρ * (j + 3)) kh ∧ 2 * kh = ρ * (2 * (j + 3) + 5)) ∨ (S kh (ρ * (j + 6)) ∧ 2 * kh = ρ * (2 * (j + 3) + 1))) :
    kiteBend b ρ j < π / 6 := by
  have := W.kite_rest j
  rcases h with ⟨hL, hk⟩ | ⟨hL, hk⟩ | ⟨hL, hk⟩ | ⟨hL, hk⟩
  · have l : ang b kh - ang b (ρ * (j + 2)) < 2 * π / 3 :=
      W.long_sw_f (j := j + 2) hL hk (by omega) (by omega) (by omega)
    have h : ang b (ρ * (j + 5)) - ang b kh ≤ π / 6 := W.half_sw_before (j := j + 4) (by rw [hk]; ring) (by omega)
    have u : ang b (ρ * (j + 6)) - ang b (ρ * (j + 5)) ≤ π / 3 := W.unit_sw (j := j + 5) (by omega) (by omega)
    linarith
  · have h : ang b kh - ang b (ρ * (j + 2)) ≤ π / 6 := W.half_sw_after (j := j + 2) hk (by omega)
    have l : ang b (ρ * (j + 5)) - ang b kh < 2 * π / 3 :=
      W.long_sw_r (j := j + 2) hL hk (by omega) (by omega) (by omega)
    have u : ang b (ρ * (j + 6)) - ang b (ρ * (j + 5)) ≤ π / 3 := W.unit_sw (j := j + 5) (by omega) (by omega)
    linarith
  · have u : ang b (ρ * (j + 3)) - ang b (ρ * (j + 2)) ≤ π / 3 := W.unit_sw (j := j + 2) (by omega) (by omega)
    have l : ang b kh - ang b (ρ * (j + 3)) < 2 * π / 3 :=
      W.long_sw_f (j := j + 3) hL hk (by omega) (by omega) (by omega)
    have h : ang b (ρ * (j + 6)) - ang b kh ≤ π / 6 := W.half_sw_before (j := j + 5) (by rw [hk]; ring) (by omega)
    linarith
  · have u : ang b (ρ * (j + 3)) - ang b (ρ * (j + 2)) ≤ π / 3 := W.unit_sw (j := j + 2) (by omega) (by omega)
    have h : ang b kh - ang b (ρ * (j + 3)) ≤ π / 6 := W.half_sw_after (j := j + 3) hk (by omega)
    have l : ang b (ρ * (j + 6)) - ang b kh < 2 * π / 3 :=
      W.long_sw_r (j := j + 3) hL hk (by omega) (by omega) (by omega)
    linarith

/-- **§6, four unit chunks**: the rest from `k` to `l` (length 4) is one of the patterns `UUUU`, `TUU`, `UTU`, `UUT`,
`TT`, `LHU`, `HLU`, `ULH`, `UHL`; by their sweeps `β ≤ π/3`, so `cos (π − β) = 1 − 2q ≤ −½` and `q ≥ 3/4`. -/
theorem four_chunks {j : ℕ} (hj : I j) (h2 : I (j + 2)) (hS : S (ρ * j) (ρ * (j + 2))) (h0 : (j + 1) % 6 = 0)
    (hk : q * ‖b (ρ * (j + 2))‖ ^ 2 = 1) (hl : q * ‖b (ρ * j)‖ ^ 2 = 1) : 3 / 4 ≤ q := by
  have hρ := W.rpos
  have hpi := Real.pi_pos
  have hend : I (j + 6) := (W.Iper j).2 hj
  have ovr := fun (k k' : ℕ) (hS : S k k') (h1 : k < ρ * (j + 6)) (h2 : ρ * (j + 6) < k') => W.noI k k' _ hS h1 h2 hend
  have hβ : kiteBend b ρ j ≤ π / 3 := by
    rcases W.fwd_node h2 with h3 | ⟨h4, hT⟩ | ⟨k, hHk, hk', hL⟩ | ⟨k, -, hk', h5, hL⟩
    · rcases W.fwd_node h3 with h4 | ⟨h5, hT⟩ | ⟨k, hHk, hk', hL⟩ | ⟨k, -, hk', -, hL⟩
      · rcases W.fwd_node h4 with h5 | ⟨-, hT⟩ | ⟨k, -, hk', hL⟩ | ⟨k, -, hk', -, hL⟩
        · exact W.pattern_units h0
        · linarith [W.pattern_two h0 (Or.inr (Or.inr hT))]
        · exact (ovr _ _ hL (by ring_nf; omega) (by ring_nf at hk' ⊢; omega)).elim
        · exact (ovr _ _ hL (by ring_nf at hk' ⊢; omega) (by ring_nf; omega)).elim
      · linarith [W.pattern_two h0 (Or.inr (Or.inl hT))]
      · rcases W.fwdH k (j + 5) hHk (by rw [hk']; ring) with - | ⟨-, hL'⟩
        · linarith [W.pattern_long (kh := k) h0 (Or.inr (Or.inr (Or.inl ⟨hL, hk'⟩)))]
        · exact (ovr _ _ hL' (by ring_nf at hk' ⊢; omega) (by ring_nf; omega)).elim
      · linarith [W.pattern_long (kh := k) h0 (Or.inr (Or.inr (Or.inr ⟨hL, hk'⟩)))]
    · rcases W.fwd_node h4 with - | ⟨-, hT'⟩ | ⟨k, -, hk', hL⟩ | ⟨k, -, hk', -, hL⟩
      · linarith [W.pattern_two h0 (Or.inl hT)]
      · linarith [W.pattern_twotwo h0 hT hT']
      · exact (ovr _ _ hL (by ring_nf; omega) (by ring_nf at hk' ⊢; omega)).elim
      · exact (ovr _ _ hL (by ring_nf at hk' ⊢; omega) (by ring_nf; omega)).elim
    · rcases W.fwdH k (j + 4) hHk (by rw [hk']; ring) with - | ⟨-, hL'⟩
      · linarith [W.pattern_long (kh := k) h0 (Or.inl ⟨hL, hk'⟩)]
      · exact (ovr _ _ hL' (by ring_nf at hk' ⊢; omega) (by ring_nf; omega)).elim
    · linarith [W.pattern_long (kh := k) h0 (Or.inr (Or.inl ⟨hL, hk'⟩))]
  have hpos := W.kite_bend_pos hS
  have hc := W.kite_cos hS hk hl
  unfold kiteBend at hβ hpos
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (x := 2 * π / 3)
    (y := ang b (ρ * (j + 2)) - ang b (ρ * j)) (by positivity) (by linarith) (by linarith)
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three] at h
  linarith

open ComplexConjugate in
/-- **§6, the extra pieces removed**: with `q ≥ 3/4` (`four_chunks`), a second 2-side next to the own side (at `k`
or, mirrored, at `l`), a second 2-side not next to it, a long side next to it (at `k` or `l`) and a long side not next
to it (either orientation) each put a mark nearer than 1 to `z`; two 2-sides sweep too little. What remains is four
unit chunks between retained marks: the marks `j + 3`, `j + 4`, `j + 5` (the text's `A, B, A'`) are retained. -/
theorem kite_marks {j : ℕ} (hj : I j) (h2 : I (j + 2)) (hS : S (ρ * j) (ρ * (j + 2))) (h0 : (j + 1) % 6 = 0)
    (hk : q * ‖b (ρ * (j + 2))‖ ^ 2 = 1) (hl : q * ‖b (ρ * j)‖ ^ 2 = 1) : I (j + 3) ∧ I (j + 4) ∧ I (j + 5) := by
  have hρ := W.rpos
  have hq34 := W.four_chunks hj h2 hS h0 hk hl
  have hend : I (j + 6) := (W.Iper j).2 hj
  have ovr := fun (k k' : ℕ) (hS : S k k') (h1 : k < ρ * (j + 6)) (h2 : ρ * (j + 6) < k') => W.noI k k' _ hS h1 h2 hend
  have hbper : b (ρ * (j + 6)) = b (ρ * j) := by
    rw [show ρ * (j + 6) = ρ * j + 6 * ρ by ring, W.conv.periodic]
  have c := fun a => cast_pos_eq (ρ := ρ) a
  have hKL : ‖b (ρ * (j + 2)) - b (ρ * j)‖ = 2 := by
    rw [W.len_at hS (c j) (c (j + 2))]; push_cast; ring
  have ho : 0 < orient (b (ρ * j)) (b (ρ * (j + 2))) 0 := W.left_zero hS
  have hmid : b (ρ * (j + 1)) = (b (ρ * (j + 2)) + b (ρ * j)) / 2 := by
    rw [W.frac_at hS (c j) (c (j + 2)) (c (j + 1)) (by ring_nf; omega) (by ring_nf; omega) (t := 1 / 2)
      (by push_cast; ring)]
    push_cast; ring
  have hne : ∀ i, j + 1 < i → i < j + 7 → b (ρ * i) ≠ (b (ρ * (j + 2)) + b (ρ * j)) / 2 := by
    intro i h1 h2
    rw [← hmid]
    exact (W.conv.inj (Nat.mul_lt_mul_of_pos_left h1 hρ)
      (by rw [show ρ * (j + 1) + 6 * ρ = ρ * (j + 7) by ring]; exact Nat.mul_lt_mul_of_pos_left h2 hρ)).symm
  have hlv : ∀ i, 0 ≤ orient (b (ρ * j)) (b (ρ * (j + 2))) (b i) := W.left_vert hS
  have hfar := fun i (hi : i % 6 ≠ 0) => W.far i hi
  have ch := fun a d => W.chord_int (ρ := ρ) a d
  have nc := fun a b => norm_conj_sub a b
  have hcz : (0 : ℂ) = conj 0 := (map_zero _).symm
  -- the mirrored frame data
  have hKLc : ‖conj (b (ρ * j)) - conj (b (ρ * (j + 2)))‖ = 2 := by rw [nc, norm_sub_rev]; exact hKL
  have hkc : q * ‖conj (b (ρ * j))‖ ^ 2 = 1 := by rw [Complex.norm_conj]; exact hl
  have hlc : q * ‖conj (b (ρ * (j + 2)))‖ ^ 2 = 1 := by rw [Complex.norm_conj]; exact hk
  have hoc : 0 < orient (conj (b (ρ * (j + 2)))) (conj (b (ρ * j))) 0 := by rw [hcz, orient_conj]; exact ho
  have hlvc : ∀ i, 0 ≤ orient (conj (b (ρ * (j + 2)))) (conj (b (ρ * j))) (conj (b i)) := fun i => by
    rw [orient_conj]; exact hlv i
  have hnec : ∀ i, j + 1 < i → i < j + 7 → conj (b (ρ * i)) ≠ (conj (b (ρ * j)) + conj (b (ρ * (j + 2)))) / 2 := by
    intro i h1 h2 h
    apply hne i h1 h2
    apply star_injective
    change conj (b (ρ * i)) = conj ((b (ρ * (j + 2)) + b (ρ * j)) / 2)
    rw [h, map_div₀, map_add, map_ofNat]; ring
  -- the pieces
  have two_next : S (ρ * (j + 2)) (ρ * (j + 4)) → False := fun hT => by
    have := two_next_chart (N := b (ρ * (j + 4))) (C := b (ρ * (j + 3))) hKL hk hl ho
      (by rw [W.frac_at hT (c (j + 2)) (c (j + 4)) (c (j + 3)) (by ring_nf; omega) (by ring_nf; omega) (t := 1 / 2)
        (by push_cast; ring)]; push_cast; ring)
      (by rw [W.len_at hT (c (j + 2)) (c (j + 4))]; push_cast; ring)
      (by have := ch (j + 4) 2; rw [show j + 4 + 2 = j + 6 by ring, hbper, norm_sub_rev] at this
          push_cast at this; exact this)
      (W.left_zero hT)
    linarith [hfar (j + 3) (by omega)]
  have two_last : S (ρ * (j + 4)) (ρ * (j + 6)) → False := fun hT => by
    have e := W.frac_at hT (c (j + 4)) (c (j + 6)) (c (j + 5)) (by ring_nf; omega) (by ring_nf; omega) (t := 1 / 2)
      (by push_cast; ring)
    rw [hbper] at e
    have := two_next_chart (N := conj (b (ρ * (j + 4)))) (C := conj (b (ρ * (j + 5)))) hKLc hkc hlc hoc
      (by rw [e, conj_comb]; push_cast; ring)
      (by rw [nc, norm_sub_rev, ← hbper, W.len_at hT (c (j + 4)) (c (j + 6))]; push_cast; ring)
      (by rw [nc]; have := ch (j + 2) 2; rw [show j + 2 + 2 = j + 4 by ring] at this; push_cast at this; exact this)
      (by have := W.left_zero hT; rw [hbper] at this; rw [hcz, orient_conj]; exact this)
    rw [Complex.norm_conj] at this
    linarith [hfar (j + 5) (by omega)]
  have two_mid : S (ρ * (j + 3)) (ρ * (j + 5)) → False := fun hT => by
    have := two_far_chart (P := b (ρ * (j + 3))) (P' := b (ρ * (j + 5))) (C := b (ρ * (j + 4))) hKL hk hl ho
      (by have := ch (j + 2) 1; rw [show j + 2 + 1 = j + 3 by ring] at this; push_cast at this; exact this)
      (by have := ch (j + 5) 1; rw [show j + 5 + 1 = j + 6 by ring, hbper, norm_sub_rev] at this
          push_cast at this; exact this)
      (hlv _) (hlv _) (hne _ (by omega) (by omega)) (hne _ (by omega) (by omega)) (W.left_zero hT)
      (by rw [W.frac_at hT (c (j + 3)) (c (j + 5)) (c (j + 4)) (by ring_nf; omega) (by ring_nf; omega) (t := 1 / 2)
        (by push_cast; ring)]; push_cast; ring)
    linarith [hfar (j + 4) (by omega)]
  have long_first : ∀ kh, S (ρ * (j + 2)) kh → 2 * kh = ρ * (2 * (j + 2) + 5) → False := fun kh hL hk' => by
    have hc := W.cast_half hk'
    have := long_next_chart (R := b kh) (V := b (ρ * (j + 3))) hKL hk hl ho hq34
      (by rw [W.len_at hL (c (j + 2)) hc]; push_cast; ring)
      (by rw [W.frac_at hL (c (j + 2)) hc (c (j + 3)) (by ring_nf; omega) (by ring_nf at hk' ⊢; omega) (t := 2 / 5)
        (by push_cast; ring)]; push_cast; ring)
      (hlv _)
      (by have := W.chord_le (by ring_nf at hk' ⊢; omega) hc (c (j + 6))
          rw [hbper, norm_sub_rev] at this; push_cast at this; linarith)
    linarith [hfar (j + 3) (by omega)]
  have long_last : ∀ kh, S kh (ρ * (j + 6)) → 2 * kh = ρ * (2 * (j + 3) + 1) → False := fun kh hL hk' => by
    have hc := W.cast_half hk'
    have e := W.frac_at hL hc (c (j + 6)) (c (j + 5)) (by ring_nf at hk' ⊢; omega) (by ring_nf; omega) (t := 3 / 5)
      (by push_cast; ring)
    rw [hbper] at e
    have := long_next_chart (R := conj (b kh)) (V := conj (b (ρ * (j + 5)))) hKLc hkc hlc hoc hq34
      (by rw [nc, ← hbper, norm_sub_rev, W.len_at hL hc (c (j + 6))]; push_cast; ring)
      (by rw [e, conj_comb]; push_cast; ring)
      (hlvc _)
      (by rw [nc]; have := W.chord_le (by ring_nf at hk' ⊢; omega) (c (j + 2)) hc
          push_cast at this; linarith)
    rw [Complex.norm_conj] at this
    linarith [hfar (j + 5) (by omega)]
  have long_mid : ∀ kh, S (ρ * (j + 3)) kh → 2 * kh = ρ * (2 * (j + 3) + 5) → False := fun kh hL hk' => by
    have hc := W.cast_half hk'
    exact long_far_chart (P := b (ρ * (j + 3))) (R := b kh) hKL hk hl ho hq34
      (by have := ch (j + 2) 1; rw [show j + 2 + 1 = j + 3 by ring] at this; push_cast at this; exact this)
      (by have := W.chord_le (by ring_nf at hk' ⊢; omega) hc (c (j + 6))
          rw [hbper, norm_sub_rev] at this; push_cast at this; linarith)
      (hlv _) (hlv _) (by rw [W.len_at hL (c (j + 3)) hc]; push_cast; ring) (hne _ (by omega) (by omega))
      (by have e := W.frac_at hL (c (j + 3)) hc (c (j + 4)) (by ring_nf; omega) (by ring_nf at hk' ⊢; omega)
            (t := 2 / 5) (by push_cast; ring)
          have h := hfar (j + 4) (by omega); rw [e] at h; push_cast at h; exact h)
      (by have e := W.frac_at hL (c (j + 3)) hc (c (j + 5)) (by ring_nf; omega) (by ring_nf at hk' ⊢; omega)
            (t := 4 / 5) (by push_cast; ring)
          have h := hfar (j + 5) (by omega); rw [e] at h; push_cast at h; exact h)
  have long_mid' : ∀ kh, S kh (ρ * (j + 5)) → 2 * kh = ρ * (2 * (j + 2) + 1) → False := fun kh hL hk' => by
    have hc := W.cast_half hk'
    have e4 := W.frac_at hL hc (c (j + 5)) (c (j + 4)) (by ring_nf at hk' ⊢; omega) (by ring_nf; omega) (t := 3 / 5)
      (by push_cast; ring)
    have e3 := W.frac_at hL hc (c (j + 5)) (c (j + 3)) (by ring_nf at hk' ⊢; omega) (by ring_nf; omega) (t := 1 / 5)
      (by push_cast; ring)
    exact long_far_chart (P := conj (b (ρ * (j + 5)))) (R := conj (b kh)) hKLc hkc hlc hoc hq34
      (by rw [nc]; have := ch (j + 5) 1; rw [show j + 5 + 1 = j + 6 by ring, hbper, norm_sub_rev] at this
          push_cast at this; exact this)
      (by rw [nc]; have := W.chord_le (by ring_nf at hk' ⊢; omega) (c (j + 2)) hc
          push_cast at this; linarith)
      (hlvc _) (hlvc _) (by rw [nc, norm_sub_rev, W.len_at hL hc (c (j + 5))]; push_cast; ring)
      (hnec _ (by omega) (by omega))
      (by have h := hfar (j + 4) (by omega); rw [e4, ← Complex.norm_conj, conj_comb] at h
          convert h using 2; push_cast; ring)
      (by have h := hfar (j + 3) (by omega); rw [e3, ← Complex.norm_conj, conj_comb] at h
          convert h using 2; push_cast; ring)
  -- the walk from `k`
  rcases W.fwd_node h2 with h3 | ⟨-, hT⟩ | ⟨k, hHk, hk', hL⟩ | ⟨k, -, hk', -, hL⟩
  · rcases W.fwd_node h3 with h4 | ⟨-, hT⟩ | ⟨k, hHk, hk', hL⟩ | ⟨k, -, hk', -, hL⟩
    · rcases W.fwd_node h4 with h5 | ⟨-, hT⟩ | ⟨k, -, hk', hL⟩ | ⟨k, -, hk', -, hL⟩
      · exact ⟨h3, h4, h5⟩
      · exact (two_last hT).elim
      · exact (ovr _ _ hL (by ring_nf; omega) (by ring_nf at hk' ⊢; omega)).elim
      · exact (ovr _ _ hL (by ring_nf at hk' ⊢; omega) (by ring_nf; omega)).elim
    · exact (two_mid hT).elim
    · exact (long_mid k hL hk').elim
    · exact (long_last k hL hk').elim
  · exact (two_next hT).elim
  · exact (long_first k hL hk').elim
  · exact (long_mid' k hL hk').elim

end Walk

end IdealPrime.Informal
