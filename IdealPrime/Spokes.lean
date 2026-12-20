import IdealPrime.LongSide
import IdealPrime.ClosureCell

/-! # Stage 2 of the localization: the other spokes at a closest pair are kept

Spec `notes/g1-specs/2026-11-05-idealprime-localization.md` §6. -/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset ComplexConjugate
open scoped Real

noncomputable section

/-- A fan side `[Q, P]` of a small face (`P α, Q γ` integers, length `β / (α γ)`) with an integer strictly inside is a
2-side or a 5/2-side, so it contains three consecutive integers `c − 1, c, c + 1`. -/
theorem chunk_of_inside {α β γ : ℤ} (hs : Small α β γ) {P Q : ℝ} {p q : ℤ} (hP : P * α = p) (hQ : Q * γ = q)
    (hβ : (β : ℝ) = α * γ * (P - Q)) {m : ℤ} (h1 : Q < m) (h2 : m < P) :
    ∃ c : ℤ, Q ≤ c - 1 ∧ (c : ℝ) + 1 ≤ P := by
  obtain ⟨hα, -, hγ, -⟩ := id hs
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  have hγ' : (0 : ℝ) < γ := by exact_mod_cast hγ
  have e : p * γ - q * α = β := by
    have : ((p * γ - q * α : ℤ) : ℝ) = β := by push_cast; rw [← hP, ← hQ, hβ]; ring
    exact_mod_cast this
  have i1 : q < m * γ := by
    have : (q : ℝ) < m * γ := by rw [← hQ]; exact mul_lt_mul_of_pos_right h1 hγ'
    exact_mod_cast this
  have i2 : m * α < p := by
    have : (m : ℝ) * α < p := by rw [← hP]; exact mul_lt_mul_of_pos_right h2 hα'
    exact_mod_cast this
  have key : ∃ c : ℤ, q ≤ (c - 1) * γ ∧ (c + 1) * α ≤ p := by
    rw [small_iff] at hs
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      first | exact ⟨p - 1, by omega, by omega⟩ | exact ⟨q + 1, by omega, by omega⟩
  obtain ⟨c, hc1, hc2⟩ := key
  refine ⟨c, ?_, ?_⟩
  · have : (q : ℝ) ≤ ((c : ℝ) - 1) * γ := by exact_mod_cast hc1
    rw [← hQ] at this; exact le_of_mul_le_mul_right this hγ'
  · have : ((c : ℝ) + 1) * α ≤ p := by exact_mod_cast hc2
    rw [← hP] at this; exact le_of_mul_le_mul_right this hα'

variable {N : Net} {R : RivinWitness N}

/-- A fan side with an integer strictly inside carries three consecutive integer positions. -/
theorem fan_chunk (hsmall : ∀ t ∈ R.T, SmallT R t) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
    (s : ℕ) {m : ℤ} (h1 : fanB F₀ Y₀ (s + 1) < m) (h2 : m < fanB F₀ Y₀ s) :
    ∃ c : ℤ, fanB F₀ Y₀ (s + 1) ≤ c - 1 ∧ (c : ℝ) + 1 ≤ fanB F₀ Y₀ s := by
  have hs := (fseq F₀ s).small hsmall
  obtain ⟨hB, hC, -⟩ := fan_face hXY (fseq F₀ s) (fseq_X F₀ s)
  have e := det2_fan hXY hB hC
  have hP : fanB F₀ Y₀ s = fanCoord F₀.pts.1 Y₀ (fseq F₀ s).pts.2.1 := rfl
  have hQ : fanB F₀ Y₀ (s + 1) = fanCoord F₀.pts.1 Y₀ (fseq F₀ s).pts.2.2 := fanB_succ F₀ s
  rw [hQ] at h1 ⊢; rw [hP] at h2 ⊢
  have hB' : (det2 F₀.pts.1 (fseq F₀ s).pts.2.1 : ℝ) ≠ 0 := by exact_mod_cast hB
  have hC' : (det2 F₀.pts.1 (fseq F₀ s).pts.2.2 : ℝ) ≠ 0 := by exact_mod_cast hC
  rcases fseq_X F₀ s with hX | hX
  · rw [hX, det2_comm F₀.pts.1 (fseq F₀ s).pts.2.2] at hs
    refine chunk_of_inside hs (p := det2 Y₀ (fseq F₀ s).pts.2.1) (q := -det2 Y₀ (fseq F₀ s).pts.2.2) ?_ ?_ ?_ h1 h2
    · simp only [fanCoord]; field_simp
    · simp only [fanCoord]; push_cast; field_simp
    · rw [e]; push_cast; ring
  · rw [hX, det2_neg_left, det2_neg_right, det2_comm F₀.pts.1 (fseq F₀ s).pts.2.2, neg_neg] at hs
    refine chunk_of_inside hs (p := -det2 Y₀ (fseq F₀ s).pts.2.1) (q := det2 Y₀ (fseq F₀ s).pts.2.2) ?_ ?_ ?_ h1 h2
    · simp only [fanCoord]; push_cast; field_simp
    · simp only [fanCoord]; field_simp
    · rw [e]; push_cast; ring

/-- The fan side containing a position at most `fanB 0`. -/
theorem exists_side (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) {m : ℝ} (hm : m ≤ fanB F₀ Y₀ 0) :
    ∃ s, fanB F₀ Y₀ (s + 1) < m ∧ m ≤ fanB F₀ Y₀ s := by
  classical
  have hanti : StrictAnti (fanB F₀ Y₀) := strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)
  set n := nper R F₀.labs.1
  have hdeg : (0 : ℝ) < N.deg F₀.labs.1 := by
    have h := fanB_period F₀ hXY 0
    have := hanti (nper_pos F₀)
    rw [zero_add] at h; linarith
  have hex : ∃ s, fanB F₀ Y₀ (s + 1) < m := by
    obtain ⟨k, hk⟩ := exists_nat_gt (fanB F₀ Y₀ 0 - m)
    refine ⟨n * k, ?_⟩
    have h := fanB_period_mul F₀ hXY 0 k
    rw [zero_add] at h
    have h' := hanti (Nat.lt_succ_self (n * k))
    have : (k : ℝ) ≤ k * N.deg F₀.labs.1 := by
      have : (1 : ℝ) ≤ N.deg F₀.labs.1 := by
        have : 0 < N.deg F₀.labs.1 := by exact_mod_cast hdeg
        exact_mod_cast this
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; exact hm
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at this
    rwa [Nat.sub_add_cancel hpos] at this

/-- A fan vertex at the integer position `−j` is the spoke `n_j`, at height `1`. -/
theorem kept_corner (hN : N.ClosedOriented) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (s j : ℕ)
    (h : fanB F₀ Y₀ s = -(j : ℝ)) :
    -mink (R.vec F₀.labs.1) (R.vec (N.linkIter (R.lab F₀.pts.1) (R.lab Y₀) j)) = 1 := by
  obtain ⟨hB, -, -⟩ := fan_face hXY (fseq F₀ s) (fseq_X F₀ s)
  have hV := (fseq F₀ s).primitive.2.1
  have hB' : (det2 F₀.pts.1 (fseq F₀ s).pts.2.1 : ℝ) ≠ 0 := by exact_mod_cast hB
  have hfc : det2 Y₀ (fseq F₀ s).pts.2.1 = -(j : ℤ) * det2 F₀.pts.1 (fseq F₀ s).pts.2.1 := by
    have h' : fanCoord F₀.pts.1 Y₀ (fseq F₀ s).pts.2.1 = -(j : ℝ) := h
    simp only [fanCoord] at h'
    rw [div_eq_iff hB'] at h'
    exact_mod_cast h'
  have h1 := natAbs_eq_one_of_dvd hXY hV ⟨-(j : ℤ), by rw [hfc]; ring⟩
  have hVeq := eq_of_coords hXY (V := (fseq F₀ s).pts.2.1) rfl rfl
  have hlab : R.lab (fseq F₀ s).pts.2.1 = N.linkIter (R.lab F₀.pts.1) (R.lab Y₀) j := by
    rw [← lab_line hN hXY j, hVeq, hfc]
    rcases Int.natAbs_eq (det2 F₀.pts.1 (fseq F₀ s).pts.2.1) with e | e <;> rw [h1] at e <;> rw [e]
    · congr 1; simp only [Nat.cast_one, one_smul, mul_one, neg_smul, sub_neg_eq_add]
    · rw [← R.farey.neg]; congr 1; simp only [Nat.cast_one, neg_smul, one_smul, mul_neg, mul_one, neg_neg]; abel
  have hsq : (det2 F₀.pts.1 (fseq F₀ s).pts.2.1 : ℝ) ^ 2 = 1 := by
    have : (det2 F₀.pts.1 (fseq F₀ s).pts.2.1) ^ 2 = 1 := by
      rcases Int.natAbs_eq (det2 F₀.pts.1 (fseq F₀ s).pts.2.1) with e | e <;> rw [e, h1] <;> norm_num
    exact_mod_cast this
  have hht := ((fseq F₀ s).heights (fseq_X F₀ s)).1
  rw [hsq] at hht
  simp only [TFace.vecs, ht, fseq_x] at hht
  rw [← (fseq F₀ s).lab_pts.2.1, hlab, mink_comm] at hht
  exact hht

/-- Stage 2 at the first mark after `k = 1`: a straight double chunk `1, 1 + e, 1 + 2e` closing to `l = −1` within `2`,
with `it` strictly on its left, puts its middle mark within `1` of `it`. -/
theorem straight_first {t : ℝ} (ht : 0 < t) {e : ℂ} (he : ‖e‖ = 1) (hc : ‖1 + 2 * e - (-1)‖ ≤ 2)
    (hW : 0 < orient 1 (1 + 2 * e) (t * Complex.I)) : ‖1 + e - t * Complex.I‖ < 1 := by
  have he2 : e.re ^ 2 + e.im ^ 2 = 1 := by
    have h := Complex.sq_norm e
    rw [he, Complex.normSq_apply] at h; nlinarith [h]
  have hc2 : (2 + 2 * e.re) ^ 2 + (2 * e.im) ^ 2 ≤ 4 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hc 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simp at h; nlinarith [h]
  simp only [orient] at hW
  simp at hW
  have hre : e.re ≤ -1 / 2 := by nlinarith
  have him : t < 2 * e.im := by nlinarith
  rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  simp
  nlinarith

/-- The mirror, at the last mark before `l = −1`. -/
theorem straight_last {t : ℝ} (ht : 0 < t) {e : ℂ} (he : ‖e‖ = 1) (hc : ‖-1 - 2 * e - 1‖ ≤ 2)
    (hW : 0 < orient (-1 - 2 * e) (-1) (t * Complex.I)) : ‖-1 - e - t * Complex.I‖ < 1 := by
  have he2 : e.re ^ 2 + e.im ^ 2 = 1 := by
    have h := Complex.sq_norm e
    rw [he, Complex.normSq_apply] at h; nlinarith [h]
  have hc2 : (2 + 2 * e.re) ^ 2 + (2 * e.im) ^ 2 ≤ 4 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hc 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simp at h; nlinarith [h]
  simp only [orient] at hW
  simp at hW
  have hre : e.re ≤ -1 / 2 := by nlinarith
  have him : t < -2 * e.im := by nlinarith
  rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  simp
  nlinarith

/-- Stage 2 in the middle: a straight double chunk `m, (m + m')/2, m'` with `m` within `1` of `k = 1`, `m'` within `1`
of `l = −1`, both in the closed upper half plane, `it` strictly on its left: the middle mark is within `1` of `it`. -/
theorem straight_mid {t : ℝ} (ht : 0 < t) {m m' : ℂ} (hm : ‖m - 1‖ ≤ 1) (hm' : ‖m' - -1‖ ≤ 1) (him : 0 ≤ m.im)
    (him' : 0 ≤ m'.im) (h2 : ‖m - m'‖ = 2) (hW : 0 < orient m m' (t * Complex.I)) :
    ‖(m + m') / 2 - t * Complex.I‖ < 1 := by
  have hm2 : (m.re - 1) ^ 2 + m.im ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hm 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h; simp at h; nlinarith [h]
  have hm2' : (m'.re + 1) ^ 2 + m'.im ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hm' 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h; simp at h; nlinarith [h]
  have hd : (m.re - m'.re) ^ 2 + (m.im - m'.im) ^ 2 = 4 := by
    have h := congrArg (· ^ 2) h2
    simp only [Complex.sq_norm, Complex.normSq_apply] at h; simp at h; nlinarith [h]
  simp only [orient] at hW
  simp at hW
  have hx : 0 ≤ m.re := by nlinarith
  have hx' : m'.re ≤ 0 := by nlinarith
  have hpos : 0 < m.re - m'.re := by
    rcases (sub_nonneg.2 (le_trans hx' hx)).lt_or_eq with h | h
    · exact h
    · exfalso
      have e1 : m.re = 0 := by linarith
      have e2 : m'.re = 0 := by linarith
      have : m.im = 0 := by nlinarith
      have : m'.im = 0 := by nlinarith
      nlinarith
  have hty : t < m.im + m'.im := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hx him, mul_nonneg (neg_nonneg.2 hx') him']
  rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  simp
  nlinarith [sq_nonneg ((m.re - 1) - (m'.re + 1)), sq_nonneg (m.im - m'.im), mul_pos ht (sub_pos.2 hty)]

theorem orient_aff {u : ℂ} (hu : ‖u‖ = 1) (v a b c : ℂ) :
    orient (u * a + v) (u * b + v) (u * c + v) = orient a b c := by
  have h2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hu] at h2
  simp only [orient, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
  linear_combination (-((b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re))) * h2

theorem norm_aff {u : ℂ} (hu : ‖u‖ = 1) (v a b : ℂ) : ‖(u * a + v) - (u * b + v)‖ = ‖a - b‖ := by
  rw [show u * a + v - (u * b + v) = u * (a - b) by ring, norm_mul, hu, one_mul]

theorem orient_im (w : ℂ) : orient (-1) 1 w = 2 * w.im := by
  simp only [orient, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
    Complex.one_im]; ring

/-- **Stage 2 in the plane.** Marks `m 1 = d(1 − it)` (`k`), `m 5 = d(−1 − it)` (`l`), unit spaced along the polygon,
the polygon left of `l → k`, the marks `2, 3, 4` at least `1` from `W = 0`: no straight double chunk
`m (i−1), m i, m (i+1)` (`2 ≤ i ≤ 4`) with `W` strictly on its left. -/
theorem chunk_far {t : ℝ} (ht : 0 < t) {d : ℂ} (hd : ‖d‖ = 1) {m : ℕ → ℂ}
    (hzk : m 1 = d * (1 - t * Complex.I)) (hzl : m 5 = d * (-1 - t * Complex.I))
    (harc : ∀ i j, i ≤ j → ‖m j - m i‖ ≤ (j : ℝ) - i) (hup : ∀ j, 0 ≤ orient (m 5) (m 1) (m j))
    (hfar : ∀ i, 2 ≤ i → i ≤ 4 → 1 ≤ ‖m i‖) {i : ℕ} (hi2 : 2 ≤ i) (hi4 : i ≤ 4) {e : ℂ} (he : ‖e‖ = 1)
    (hmi : m i = m (i - 1) + e) (hmi1 : m (i + 1) = m (i - 1) + 2 * e)
    (hW : 0 < orient (m (i - 1)) (m (i + 1)) 0) : False := by
  set u := conj d with hudef
  have hu : ‖u‖ = 1 := by rw [hudef, Complex.norm_conj, hd]
  have hud : u * d = 1 := by
    rw [hudef, Complex.conj_mul', hd]; norm_num
  have he' : ‖u * e‖ = 1 := by rw [norm_mul, hu, he, one_mul]
  have hnu : ∀ w, ‖u * w‖ = ‖w‖ := fun w => by rw [norm_mul, hu, one_mul]
  have k1 : u * m 1 + t * Complex.I = 1 := by rw [hzk]; linear_combination (1 - t * Complex.I) * hud
  have k5 : u * m 5 + t * Complex.I = -1 := by rw [hzl]; linear_combination (-1 - t * Complex.I) * hud
  have k0 : u * 0 + t * Complex.I = t * Complex.I := by ring
  interval_cases i
  · norm_num at hmi hmi1 hW
    have h := straight_first ht he' (by
        have e1 : (1 : ℂ) + 2 * (u * e) - (-1) = u * (m 3 - m 5) := by
          rw [hmi1]; linear_combination k5 - k1
        rw [e1, hnu, norm_sub_rev]; have := harc 3 5 (by norm_num); norm_num at this; linarith)
      (by
        have h := orient_aff hu (t * Complex.I) (m 1) (m 3) 0
        rw [k1, k0, show u * m 3 + t * Complex.I = 1 + 2 * (u * e) by rw [hmi1]; linear_combination k1] at h
        rw [h]; exact hW)
    have e2 : (1 : ℂ) + u * e - t * Complex.I = u * m 2 := by rw [hmi]; linear_combination -k1
    rw [e2, hnu] at h
    linarith [hfar 2 le_rfl (by norm_num)]
  · norm_num at hmi hmi1 hW
    have a2 : u * m 2 + t * Complex.I - 1 = u * (m 2 - m 1) := by linear_combination k1
    have a4 : u * m 4 + t * Complex.I - -1 = u * (m 4 - m 5) := by linear_combination k5
    have hup2 := hup 2
    have hup4 := hup 4
    rw [← orient_aff hu (t * Complex.I), k1, k5, orient_im] at hup2 hup4
    have h := straight_mid ht (m := u * m 2 + t * Complex.I) (m' := u * m 4 + t * Complex.I)
      (by rw [a2, hnu]; have := harc 1 2 (by norm_num); norm_num at this; linarith)
      (by rw [a4, hnu, norm_sub_rev]; have := harc 4 5 (by norm_num); norm_num at this; linarith)
      (by linarith) (by linarith)
      (by rw [norm_aff hu, hmi1, show m 2 - (m 2 + 2 * e) = -(2 * e) by ring, norm_neg, norm_mul, he]; norm_num)
      (by have h := orient_aff hu (t * Complex.I) (m 2) (m 4) 0; rw [k0] at h; rw [h]; exact hW)
    have e3 : (u * m 2 + t * Complex.I + (u * m 4 + t * Complex.I)) / 2 - t * Complex.I = u * m 3 := by
      rw [hmi, hmi1]; ring
    rw [e3, hnu] at h
    linarith [hfar 3 (by norm_num) (by norm_num)]
  · norm_num at hmi hmi1 hW
    have h := straight_last ht he' (by
        have e1 : (-1 : ℂ) - 2 * (u * e) - 1 = u * (m 3 - m 1) := by
          have : u * m 3 + t * Complex.I = -1 - 2 * (u * e) := by
            linear_combination k5 - u * hmi1
          linear_combination k1 - this
        rw [e1, hnu]; have := harc 1 3 (by norm_num); norm_num at this; linarith)
      (by
        have h := orient_aff hu (t * Complex.I) (m 3) (m 5) 0
        rw [k5, k0, show u * m 3 + t * Complex.I = -1 - 2 * (u * e) by
          linear_combination k5 - u * hmi1] at h
        rw [h]; exact hW)
    have e2 : (-1 : ℂ) - u * e - t * Complex.I = u * m 4 := by
      linear_combination -u * hmi - k5 + u * hmi1
    rw [e2, hnu] at h
    linarith [hfar 4 (by norm_num) le_rfl]

variable {e₁ e₂ : Fin 4 → ℝ}

set_option maxHeartbeats 1000000 in
/-- **The other spokes are kept** (stage 2): at a closest pair `x y` with `deg x = 6`, own face F0 at `x`
(`B = Y₀ − X`, `C = −Y₀ − X`) and `−⟨y, n₁⟩ = −⟨y, n₅⟩ = 1`, the spokes `n₂, n₃, n₄` have height `1`. -/
theorem spokes_kept (hN : N.ClosedOriented) (hL : ∀ v, N.linkCycleB v = true)
    (hsmall : ∀ t ∈ R.T, SmallT R t) {y : Fin N.V} (F₀ : TFace R) (hyx : y ≠ F₀.labs.1)
    (hdx : N.deg F₀.labs.1 = 6) (hq1 : -mink (R.vec F₀.labs.1) (R.vec y) < 1)
    (hmin : ∀ u v, u ≠ v → -mink (R.vec F₀.labs.1) (R.vec y) ≤ -mink (R.vec u) (R.vec v))
    (hF : CuspFrame (R.vec F₀.labs.1) ((-mink (R.vec F₀.labs.1) (R.vec y))⁻¹ • R.vec y) e₁ e₂)
    {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (hlY : R.lab Y₀ = y)
    (hd : SampleData (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (nper R F₀.labs.1) (N.deg F₀.labs.1 * rhoF F₀))
    (hstep : ∀ k, ‖sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (k + 1) - sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) k‖ =
      1 / rhoF F₀)
    (harm : ∀ j v, v ≠ F₀.labs.1 → -mink (R.vec (N.linkIter F₀.labs.1 y j)) (R.vec v) ≤
      ht (R.vec F₀.labs.1) (R.vec v) * ‖sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (rhoF F₀ * j) -
        chart (R.vec F₀.labs.1) e₁ e₂ (R.vec v)‖ ^ 2)
    (hB : F₀.pts.2.1 = (1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1) (hC : F₀.pts.2.2 = (-1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1)
    (hyk : -mink (R.vec y) (R.vec (N.linkIter F₀.labs.1 y 1)) = 1)
    (hyl : -mink (R.vec y) (R.vec (N.linkIter F₀.labs.1 y 5)) = 1) {j : ℕ} (hj2 : 2 ≤ j) (hj4 : j ≤ 4) :
    -mink (R.vec F₀.labs.1) (R.vec (N.linkIter F₀.labs.1 y j)) = 1 := by
  set x := F₀.labs.1 with hxdef
  set q := -mink (R.vec x) (R.vec y) with hqdef
  have hq0 : 0 < q := neg_mink_pos R hyx.symm
  have hlX : R.lab F₀.pts.1 = x := F₀.lab_pts.1
  have hy0 : chart (R.vec x) e₁ e₂ (R.vec y) = 0 := by
    have := chart_smul_m hF q
    rwa [smul_inv_smul₀ hq0.ne'] at this
  set z : Fin N.V → ℂ := fun v => chart (R.vec x) e₁ e₂ (R.vec v) with hzdef
  set H : Fin N.V → ℝ := fun v => ht (R.vec x) (R.vec v) with hHdef
  have hzy : z y = 0 := hy0
  have hmk : ∀ u v, u ≠ x → v ≠ x → -mink (R.vec u) (R.vec v) = H u * H v * ‖z u - z v‖ ^ 2 :=
    fun u v hu hv => hF.neg_mink_chart (R.null u) (R.null v) (ht_pos R hu).ne' (ht_pos R hv).ne'
  have hHy : H y = q := by simp only [hHdef, ht]; rw [mink_comm]
  set nn : ℕ → Fin N.V := fun j => N.linkIter x y j with hndef
  have hne : ∀ i j, i % 6 ≠ j % 6 → nn i ≠ nn j := fun i j hij => by
    have := line_ne (R := R) hN hXY (by rw [hlX]; exact hL x) (by rw [hlX]; exact hdx) hij
    rwa [hlX, hlY] at this
  have hn0 : nn 0 = y := by simp [hndef, Net.linkIter]
  have hl1 : R.lab ((-1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1) = nn 1 := by
    have e : (-1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1 = -(Y₀ + ((1 : ℕ) : ℤ) • F₀.pts.1) := by
      simp only [Nat.cast_one, neg_smul, one_smul]; abel
    rw [e, R.farey.neg, lab_line hN hXY 1, hlX, hlY]
  have hl5 : R.lab ((1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1) = nn 5 := by
    set W := (1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1 with hW
    have hXW : det2 F₀.pts.1 W = 1 := by rw [hW, det2_X_comb, hXY]; norm_num
    have h1 : R.lab (W + ((1 : ℕ) : ℤ) • F₀.pts.1) = y := by
      rw [← hlY]; congr 1; rw [hW]; simp only [Nat.cast_one, one_smul]; abel
    rw [lab_line hN hXW 1, hlX] at h1
    have hp := line_period (R := R) hN hXW (by rw [hlX]; exact hL x) (by rw [hlX]; exact hdx) 0
    rw [hlX] at hp
    show R.lab W = N.linkIter x y 5
    rw [← h1, ← linkIter_add, show 1 + 5 = 0 + 6 from rfl, hp]; rfl
  set c := cpt F₀ e₁ e₂ with hcdef
  set κ := kposD F₀ Y₀ with hκdef
  set ρ := rhoF F₀ with hρdef
  set b := sample c κ with hbdef
  rw [hdx] at hd
  have hb := hd.convexAround
  have hρ : 0 < ρ := rhoF_pos F₀ hXY
  have hρr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hκ := kposD_eq F₀ hXY
  have hfar : ∀ i, i % 6 ≠ 0 → 1 ≤ ‖b (ρ * i)‖ := by
    intro i hi
    have h1 := harm i y hyx
    rw [hy0, sub_zero] at h1
    have h2 := hmin _ _ (show nn i ≠ y from hn0 ▸ hne i 0 (by simpa using hi))
    have h3 : q ≤ q * ‖b (ρ * i)‖ ^ 2 := by
      have e : ht (R.vec x) (R.vec y) = q := hHy
      rw [e] at h1; linarith
    have : 1 ≤ ‖b (ρ * i)‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (b (ρ * i))]
  set n := nper R x with hndef'
  have hanti : StrictAnti (fanB F₀ Y₀) := strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)
  have hb0 : fanB F₀ Y₀ 0 = 1 := by
    show fanCoord F₀.pts.1 Y₀ F₀.pts.2.1 = 1; rw [hB, fanCoord_comb hXY]; norm_num
  have hb1 : fanB F₀ Y₀ 1 = -1 := by
    rw [fanB_succ F₀ 0]; show fanCoord F₀.pts.1 Y₀ F₀.pts.2.2 = -1; rw [hC, fanCoord_comb hXY]; norm_num
  have hbn : fanB F₀ Y₀ n = -5 := by
    have := fanB_period F₀ hXY 0; rw [zero_add, hdx] at this; rw [this, hb0]; norm_num
  have hcn : c n = c 0 := by have := hd.cper 0; rwa [zero_add] at this
  -- the side through a position
  have hmark : ∀ (s i : ℕ) (e : ℂ), (∀ σ, sidePt F₀ Y₀ e₁ e₂ s σ = c s + ((fanB F₀ Y₀ s - σ : ℝ) : ℂ) * e) →
      fanB F₀ Y₀ (s + 1) ≤ -(i : ℝ) → -(i : ℝ) ≤ fanB F₀ Y₀ s →
      b (ρ * i) = c s + ((fanB F₀ Y₀ s + i : ℝ) : ℂ) * e := fun s i e hside h1 h2 => by
    have h := mark_sidePt F₀ hXY hd h1 h2
    rw [hside, sub_neg_eq_add] at h; exact h
  have hsamp : ∀ (s k : ℕ) (e : ℂ), (∀ σ, sidePt F₀ Y₀ e₁ e₂ s σ = c s + ((fanB F₀ Y₀ s - σ : ℝ) : ℂ) * e) →
      (kposD F₀ Y₀ s : ℝ) ≤ k → (k : ℝ) ≤ kposD F₀ Y₀ (s + 1) →
      b k = c s + ((fanB F₀ Y₀ s + k / ρ : ℝ) : ℂ) * e := fun s k e hside h1 h2 => by
    have h := sample_sidePt F₀ hXY hd (j := s) (k := k) (by exact_mod_cast h1) (by exact_mod_cast h2)
    rw [hside] at h; refine h.trans ?_; congr 3; ring
  -- side 0 and the pair `l = m 5`, `k = m 1`
  obtain ⟨e0, he0, hside0⟩ := sidePt_dir F₀ hXY hF 0
  have hc1 : c 1 = c 0 + (((2 : ℝ)) : ℂ) * e0 := by
    have h := sidePt_right (e₁ := e₁) (e₂ := e₂) F₀ hXY 0
    rw [hside0, zero_add, hb0, hb1] at h
    refine h.symm.trans ?_; norm_num; rfl
  have hm1 : b (ρ * 1) = c 1 := by
    rw [hmark 0 1 e0 hside0 (by rw [hb1]; norm_num) (by rw [hb0]; norm_num), hb0, hc1]; norm_num
  have hm5 : b (ρ * 5) = c 0 := by
    obtain ⟨en, -, hsiden⟩ := sidePt_dir F₀ hXY hF n
    rw [hmark n 5 en hsiden (by have := hanti (Nat.lt_succ_self n); rw [hbn] at this; push_cast; linarith) (by rw [hbn]; norm_num), hbn, ← hcn]
    norm_num
  have hup : ∀ j', 0 ≤ orient (b (ρ * 5)) (b (ρ * 1)) (b (ρ * j')) := fun j' => by
    have hb0' : b 0 = c 0 + ((1 : ℝ) : ℂ) * e0 := by
      rw [hsamp 0 0 e0 hside0 (by rw [hκ, hb0]; push_cast; linarith) (by rw [hκ, hb1]; push_cast; linarith), hb0]
      norm_num
    have hb1' : b 1 = c 0 + ((1 + 1 / ρ : ℝ) : ℂ) * e0 := by
      rw [hsamp 0 1 e0 hside0 (by rw [hκ, hb0]; push_cast; linarith) (by rw [hκ, hb1]; push_cast; linarith), hb0]
      norm_num
    have h : 0 ≤ orient (b 0) (b (0 + 1)) (b (ρ * j')) := hb.convex _ _
    rw [zero_add, hb0', hb1', orient_dir] at h
    have o := orient_dir (c 0) e0 (b (ρ * j')) 0 2
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at o
    rw [hm5, hm1, hc1, o]
    have : 0 ≤ cross e0 (b (ρ * j') - c 0) := by
      have h1 : (0 : ℝ) < 1 + 1 / ρ - 1 := by have := one_div_pos.2 hρr; linarith
      exact (mul_nonneg_iff_of_pos_left h1).1 h
    linarith
  -- the normal form of the pair
  have hlab1 : F₀.labs.2.2 = nn 1 := by rw [← F₀.lab_pts.2.2, hC, hl1]
  have hlab5 : F₀.labs.2.1 = nn 5 := by rw [← F₀.lab_pts.2.1, hB, hl5]
  obtain ⟨hBx, -, hCx⟩ := F₀.labs_ne
  have hHB : H F₀.labs.2.1 = (det2 F₀.pts.1 F₀.pts.2.1 : ℝ) ^ 2 := (F₀.heights (PEq.refl _)).1
  have hHC : H F₀.labs.2.2 = (det2 F₀.pts.1 F₀.pts.2.2 : ℝ) ^ 2 := (F₀.heights (PEq.refl _)).2
  rw [hB, det2_X_comb, hXY] at hHB
  rw [hC, det2_X_comb, hXY] at hHC
  have hz1 : z F₀.labs.2.2 = c 1 := by
    show chart _ _ _ (R.vec F₀.labs.2.2) = chart _ _ _ (R.vec (ell F₀ 1))
    rw [← fseq_far F₀ 0]; rfl
  have hz0 : z F₀.labs.2.1 = c 0 := rfl
  have hk : q * ‖c 1‖ ^ 2 = 1 := by
    have h := hmk F₀.labs.2.2 y hCx hyx
    rw [hzy, sub_zero, hz1, hHC, hHy, mink_comm, hlab1, hyk] at h
    norm_num at h; linarith
  have hl : q * ‖c 0‖ ^ 2 = 1 := by
    have h := hmk F₀.labs.2.1 y hBx.symm hyx
    rw [hzy, sub_zero, hz0, hHB, hHy, mink_comm, hlab5, hyl] at h
    norm_num at h; linarith
  have hkl : ‖c 1 - c 0‖ ^ 2 = 4 := by
    rw [hc1, add_sub_cancel_left, norm_mul, he0]; norm_num
  have hqi : 1 < q⁻¹ := by rw [lt_inv_comm₀ one_pos hq0]; simpa using hq1
  set t := √(q⁻¹ - 1) with htdef
  have ht : 0 < t := Real.sqrt_pos.2 (by linarith)
  have htq : q * (1 + t ^ 2) = 1 := by
    rw [htdef, Real.sq_sqrt (by linarith)]; field_simp; ring
  obtain ⟨dd, hdd, hzk, hzl⟩ := pair_normal ht htq hkl hk hl (hd.inside 0).le
  -- the chunk
  by_contra hj
  obtain ⟨s, hs1, hs2⟩ := exists_side F₀ hXY (m := -(j : ℝ)) (by rw [hb0]; linarith)
  rcases hs2.lt_or_eq with hlt | heq
  swap
  · have := kept_corner hN F₀ hXY s j heq.symm
    rw [hlX, hlY] at this; exact hj this
  obtain ⟨cc, hc1', hc2'⟩ := fan_chunk hsmall F₀ hXY s (m := -(j : ℤ)) (by push_cast; exact hs1)
    (by push_cast; exact hlt)
  have hj2' : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hj4' : (j : ℝ) ≤ 4 := by exact_mod_cast hj4
  have hs0 : 1 ≤ s := by
    by_contra h0; push Not at h0
    have : s = 0 := by omega
    rw [this, zero_add, hb1] at hs1; linarith
  have hsn : s + 1 ≤ n := by
    by_contra h0; push Not at h0
    have := hanti.antitone (show n ≤ s by omega)
    rw [hbn] at this; linarith
  have hcs : fanB F₀ Y₀ s ≤ -1 := by rw [← hb1]; exact hanti.antitone hs0
  have hcs1 : -5 ≤ fanB F₀ Y₀ (s + 1) := by rw [← hbn]; exact hanti.antitone hsn
  have hcc1 : cc ≤ -2 := by
    have : (cc : ℝ) ≤ -2 := by linarith
    exact_mod_cast this
  have hcc2 : -4 ≤ cc := by
    have : (-4 : ℝ) ≤ cc := by linarith
    exact_mod_cast this
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = -cc := ⟨(-cc).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hi2 : 2 ≤ i := by omega
  have hi4 : i ≤ 4 := by omega
  have hir : (i : ℝ) = -cc := by exact_mod_cast hi
  obtain ⟨e, he, hside⟩ := sidePt_dir F₀ hXY hF s
  have hcast : ((i - 1 : ℕ) : ℝ) = i - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hA : b (ρ * (i - 1)) = c s + ((fanB F₀ Y₀ s + (i - 1) : ℝ) : ℂ) * e := by
    rw [hmark s (i - 1) e hside (by rw [hcast]; linarith) (by rw [hcast]; linarith), hcast]
  have hmi : b (ρ * i) = b (ρ * (i - 1)) + e := by
    rw [hmark s i e hside (by linarith) (by linarith), hA]; push_cast; ring
  have hmi1 : b (ρ * (i + 1)) = b (ρ * (i - 1)) + 2 * e := by
    rw [hmark s (i + 1) e hside (by push_cast; linarith) (by push_cast; linarith), hA]; push_cast; ring
  have hW : 0 < orient (b (ρ * (i - 1))) (b (ρ * (i + 1))) 0 := by
    have hkr : (((ρ * (i - 1) + 1 : ℕ)) : ℝ) = ρ * (i - 1) + 1 := by push_cast; rw [hcast]
    have hk1 : b (ρ * (i - 1) + 1) = b (ρ * (i - 1)) + ((1 / ρ : ℝ) : ℂ) * e := by
      rw [hsamp s (ρ * (i - 1) + 1) e hside (by rw [hκ, hkr]; nlinarith) (by rw [hκ, hkr]; nlinarith), hA, hkr]
      have : (fanB F₀ Y₀ s + (ρ * (i - 1) + 1) / ρ : ℝ) = (fanB F₀ Y₀ s + (i - 1)) + 1 / ρ := by
        field_simp; ring
      rw [this]; push_cast; ring
    have o1 := orient_dir (b (ρ * (i - 1))) e 0 0 (1 / ρ)
    have o2 := orient_dir (b (ρ * (i - 1))) e 0 0 2
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at o1 o2
    push_cast at o2
    have h : 0 < orient (b (ρ * (i - 1))) (b (ρ * (i - 1) + 1)) 0 := hb.inside _
    rw [hk1, o1] at h
    rw [hmi1, o2]
    have h1 : (0 : ℝ) < 1 / ρ := one_div_pos.2 hρr
    nlinarith
  have harc : ∀ i j : ℕ, i ≤ j → ‖b (ρ * j) - b (ρ * i)‖ ≤ (j : ℝ) - i := fun i j hij => by
    have := arc_le hstep (Nat.mul_le_mul_left ρ hij)
    refine this.trans (le_of_eq ?_); push_cast; field_simp
  exact chunk_far (m := fun i => b (ρ * i)) ht hdd (by rw [← hzk]; exact hm1) (by rw [← hzl]; exact hm5) harc hup
    (fun i h2 h4 => hfar i (by omega)) hi2 hi4 he hmi hmi1 hW

end

end IdealPrime
