import IdealPrime.NoFive
import IdealPrime.Spokes

/-!
# The corner at a retained unit edge

Second proof, package S, nw2920 §6. At a unit neighbour `Y` of `x`, the two supplied vertices `A, B` beside `Y` in
the link of `x` lie in the cusp polygon of `x`, so in the angle of its corner at `Y`; their distances from `Y`,
normalized by the roots, lie in `[q, 1]`, and `−⟨A, B⟩ ≥ q`. If `c` is the cosine of the corner, this gives
`q ≤ 2(1 − c)` (`box_corner`). The far ends of the two sides at `Y`, of lengths `h, k`, are within the rest of the
perimeter `d − h − k`, so `q h k ≤ (d − 2h)(d − 2k)` (`unit_corner`). Hence a long corner `h ≥ 5/2` cannot meet
a corner `k ≥ 2` at a unit end, and at degree five two corners `≥ 2` cannot meet.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset

noncomputable section

/-! ## The angle of a cone -/

/-- Lagrange's identity: the inner product and the cross product of two plane vectors. -/
theorem inner_sq_add_cross_sq (A B : ℂ) :
    (A.re * B.re + A.im * B.im) ^ 2 + cross B A ^ 2 = ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  simp only [norm_sq_eq_re_im, cross]; ring

/-- Cauchy–Schwarz in the plane. -/
theorem abs_inner_le (A B : ℂ) : |A.re * B.re + A.im * B.im| ≤ ‖A‖ * ‖B‖ := by
  have h := inner_sq_add_cross_sq A B
  have h0 : 0 ≤ ‖A‖ * ‖B‖ := by positivity
  apply abs_le_of_sq_le_sq _ h0
  nlinarith [sq_nonneg (cross B A)]

/-- **Two points of a convex cone make at most its angle** (nw2920 §6): for `a, b` in the cone spanned by `A, B`
(`cross B A > 0`), `⟨A, B⟩ |a| |b| ≤ ⟨a, b⟩ |A| |B|`. -/
theorem wedge_cos {A B a b : ℂ} (hD : 0 < cross B A) (ha1 : 0 ≤ cross a A) (ha2 : 0 ≤ cross B a)
    (hb1 : 0 ≤ cross b A) (hb2 : 0 ≤ cross B b) :
    (A.re * B.re + A.im * B.im) * (‖a‖ * ‖b‖) ≤ (a.re * b.re + a.im * b.im) * (‖A‖ * ‖B‖) := by
  obtain ⟨D, hDd⟩ : ∃ D, D = cross B A := ⟨_, rfl⟩
  rw [← hDd] at hD
  obtain ⟨α, hαd⟩ : ∃ α, α = cross a A / D := ⟨_, rfl⟩
  obtain ⟨β, hβd⟩ : ∃ β, β = cross B a / D := ⟨_, rfl⟩
  obtain ⟨γ, hγd⟩ : ∃ γ, γ = cross b A / D := ⟨_, rfl⟩
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = cross B b / D := ⟨_, rfl⟩
  have hα : 0 ≤ α := hαd ▸ div_nonneg ha1 hD.le
  have hβ : 0 ≤ β := hβd ▸ div_nonneg ha2 hD.le
  have hγ : 0 ≤ γ := hγd ▸ div_nonneg hb1 hD.le
  have hδ : 0 ≤ δ := hδd ▸ div_nonneg hb2 hD.le
  have hDe : D = B.re * A.im - B.im * A.re := hDd
  have hD0 : D ≠ 0 := hD.ne'
  have ea : a.re = α * B.re + β * A.re ∧ a.im = α * B.im + β * A.im := by
    rw [hαd, hβd]; simp only [cross]
    constructor <;> field_simp <;> rw [hDe] <;> ring
  have eb : b.re = γ * B.re + δ * A.re ∧ b.im = γ * B.im + δ * A.im := by
    rw [hγd, hδd]; simp only [cross]
    constructor <;> field_simp <;> rw [hDe] <;> ring
  obtain ⟨P, hPd⟩ : ∃ P, P = A.re * B.re + A.im * B.im := ⟨_, rfl⟩
  rw [← hPd]
  set nA := ‖A‖
  set nB := ‖B‖
  set na := ‖a‖
  set nb := ‖b‖
  have hA2 : A.re ^ 2 + A.im ^ 2 = nA ^ 2 := (norm_sq_eq_re_im A).symm
  have hB2 : B.re ^ 2 + B.im ^ 2 = nB ^ 2 := (norm_sq_eq_re_im B).symm
  have hna : na ^ 2 = α ^ 2 * nB ^ 2 + β ^ 2 * nA ^ 2 + 2 * α * β * P := by
    rw [norm_sq_eq_re_im a, ea.1, ea.2]
    linear_combination α ^ 2 * hB2 + β ^ 2 * hA2 - 2 * α * β * hPd
  have hnb : nb ^ 2 = γ ^ 2 * nB ^ 2 + δ ^ 2 * nA ^ 2 + 2 * γ * δ * P := by
    rw [norm_sq_eq_re_im b, eb.1, eb.2]
    linear_combination γ ^ 2 * hB2 + δ ^ 2 * hA2 - 2 * γ * δ * hPd
  have hI : a.re * b.re + a.im * b.im = α * γ * nB ^ 2 + β * δ * nA ^ 2 + (α * δ + β * γ) * P := by
    rw [ea.1, ea.2, eb.1, eb.2]
    linear_combination α * γ * hB2 + β * δ * hA2 - (α * δ + β * γ) * hPd
  rw [hI]
  have hP := abs_inner_le A B
  rw [← hPd] at hP
  have hPn := neg_abs_le P
  have hPp := le_abs_self P
  have hnA : 0 ≤ nA := norm_nonneg _
  have hnB : 0 ≤ nB := norm_nonneg _
  have hna0 : 0 ≤ na := norm_nonneg _
  have hnb0 : 0 ≤ nb := norm_nonneg _
  set n := nA * nB with hn
  -- the coordinates along the two unit sides
  obtain ⟨u, hu⟩ : ∃ u, u = α * nB := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = β * nA := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = γ * nB := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = δ * nA := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := hu ▸ mul_nonneg hα hnB
  have hv0 : 0 ≤ v := hv ▸ mul_nonneg hβ hnA
  have hu0' : 0 ≤ u' := hu' ▸ mul_nonneg hγ hnB
  have hv0' : 0 ≤ v' := hv' ▸ mul_nonneg hδ hnA
  have huv : 0 ≤ α * β := mul_nonneg hα hβ
  have huv' : 0 ≤ γ * δ := mul_nonneg hγ hδ
  have hs1 : na ^ 2 ≤ (u + v) ^ 2 := by
    have : (u + v) ^ 2 = α ^ 2 * nB ^ 2 + β ^ 2 * nA ^ 2 + 2 * (α * β) * n := by rw [hu, hv, hn]; ring
    rw [this, hna]
    have := mul_le_mul_of_nonneg_left (hPp.trans hP) huv
    linarith
  have hs1' : nb ^ 2 ≤ (u' + v') ^ 2 := by
    have : (u' + v') ^ 2 = γ ^ 2 * nB ^ 2 + δ ^ 2 * nA ^ 2 + 2 * (γ * δ) * n := by rw [hu', hv', hn]; ring
    rw [this, hnb]
    have := mul_le_mul_of_nonneg_left (hPp.trans hP) huv'
    linarith
  have hs2 : (u - v) ^ 2 ≤ na ^ 2 := by
    have : (u - v) ^ 2 = α ^ 2 * nB ^ 2 + β ^ 2 * nA ^ 2 - 2 * (α * β) * n := by rw [hu, hv, hn]; ring
    rw [this, hna]
    have := mul_le_mul_of_nonneg_left (show -n ≤ P by linarith) huv
    linarith
  have hs2' : (u' - v') ^ 2 ≤ nb ^ 2 := by
    have : (u' - v') ^ 2 = γ ^ 2 * nB ^ 2 + δ ^ 2 * nA ^ 2 - 2 * (γ * δ) * n := by rw [hu', hv', hn]; ring
    rw [this, hnb]
    have := mul_le_mul_of_nonneg_left (show -n ≤ P by linarith) huv'
    linarith
  have h1 : na ≤ u + v := abs_le_of_sq_le_sq' hs1 (by linarith) |>.2
  have h1' : nb ≤ u' + v' := abs_le_of_sq_le_sq' hs1' (by linarith) |>.2
  have h2 := abs_le_of_sq_le_sq' hs2 hna0
  have h2' := abs_le_of_sq_le_sq' hs2' hnb0
  have X1 : 0 ≤ (u + v) * (u' + v') - na * nb := by
    have := mul_le_mul h1 h1' hnb0 (by linarith); linarith
  have X2 : 0 ≤ (u - v) * (u' - v') + na * nb := by
    have : |(u - v) * (u' - v')| ≤ na * nb := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 h2) (abs_le.2 h2') (abs_nonneg _) hna0
    linarith [neg_abs_le ((u - v) * (u' - v'))]
  have e : (α * γ * nB ^ 2 + β * δ * nA ^ 2 + (α * δ + β * γ) * P) * n - P * (na * nb) =
      ((u + v) * (u' + v') - na * nb) * ((n + P) / 2) + ((u - v) * (u' - v') + na * nb) * ((n - P) / 2) := by
    rw [hu, hv, hu', hv', hn]; ring
  have : 0 ≤ (α * γ * nB ^ 2 + β * δ * nA ^ 2 + (α * δ + β * γ) * P) * n - P * (na * nb) := by
    rw [e]
    exact add_nonneg (mul_nonneg X1 (by linarith)) (mul_nonneg X2 (by linarith))
  linarith

/-! ## The box -/

/-- A monic quadratic below `M` at both ends of `[q, 1]` is below `M` on it. -/
theorem quad_lt {q x β γ M : ℝ} (hx0 : q ≤ x) (hx1 : x ≤ 1) (hq : q ^ 2 + β * q + γ < M)
    (h1 : 1 + β + γ < M) : x ^ 2 + β * x + γ < M := by
  rcases (hx0.trans hx1).eq_or_lt with e | hlt
  · obtain rfl : x = 1 := le_antisymm hx1 (e ▸ hx0)
    linarith
  have e : (1 - q) * (x ^ 2 + β * x + γ) =
      (1 - x) * (q ^ 2 + β * q + γ) + (x - q) * (1 + β + γ) - (1 - q) * (x - q) * (1 - x) := by ring
  have hp : 0 ≤ (1 - q) * (x - q) * (1 - x) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hw : (1 - x) * (q ^ 2 + β * q + γ) + (x - q) * (1 + β + γ) < (1 - q) * M := by
    rcases le_total (q ^ 2 + β * q + γ) (1 + β + γ) with h | h
    · have := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - x by linarith)
      have := mul_lt_mul_of_pos_left h1 (show 0 < 1 - q by linarith)
      nlinarith
    · have := mul_le_mul_of_nonneg_left h (show 0 ≤ x - q by linarith)
      have := mul_lt_mul_of_pos_left hq (show 0 < 1 - q by linarith)
      nlinarith
  have : (1 - q) * (x ^ 2 + β * x + γ) < (1 - q) * M := by linarith
  exact lt_of_mul_lt_mul_left this (by linarith)

/-- **The box** (nw2920 §6): with `r, s ∈ [q, 1]`, `q > 1/2`, `q ≤ M ≤ r² + s² − 2rsc` and `c ≤ 1`, the corner
satisfies `M ≤ 2(1 − c)`, that is `sin²(θ/2) ≥ M/4`. -/
theorem box_corner {q r s M c : ℝ} (hq : 1 / 2 < q) (hr0 : q ≤ r) (hr1 : r ≤ 1) (hs0 : q ≤ s) (hs1 : s ≤ 1)
    (hM : q ≤ M) (hc : c ≤ 1) (h : M ≤ r ^ 2 + s ^ 2 - 2 * r * s * c) : M ≤ 2 * (1 - c) := by
  by_contra hlt
  push Not at hlt
  have hq1 : q ≤ 1 := hr0.trans hr1
  -- the four corners
  have c11 : 1 ^ 2 + (-2 * 1 * c) * 1 + 1 ^ 2 < M := by nlinarith
  have cq1 : 1 + q ^ 2 - 2 * q * c < M := by
    have e : 1 + q ^ 2 - 2 * q * c = (1 - q) ^ 2 + q * (2 * (1 - c)) := by ring
    have h1 : (1 - q) ^ 2 ≤ (1 - q) * M := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : q * (2 * (1 - c)) < q * M := mul_lt_mul_of_pos_left hlt (by linarith)
    nlinarith
  have cqq : 2 * q ^ 2 * (1 - c) < M := by
    have : q ^ 2 ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ 2 * (1 - c) by linarith)
    linarith
  -- in `s` at `r = q` and `r = 1`, then in `r`
  have hsq : s ^ 2 + (-2 * q * c) * s + q ^ 2 < M :=
    quad_lt hs0 hs1 (by nlinarith) (by nlinarith)
  have hs1' : s ^ 2 + (-2 * 1 * c) * s + 1 ^ 2 < M :=
    quad_lt hs0 hs1 (by nlinarith) (by nlinarith)
  have : r ^ 2 + (-2 * s * c) * r + s ^ 2 < M :=
    quad_lt hr0 hr1 (by nlinarith) (by nlinarith)
  nlinarith

/-! ## The corner rule -/

section Net

variable {N : Net} {R : RivinWitness N}

/-- A fan vertex at the integer position `−j` is the spoke `n_j` (as in `kept_corner`). -/
theorem kept_lab (hN : N.ClosedOriented) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (s j : ℕ)
    (h : fanB F₀ Y₀ s = -(j : ℝ)) : ell F₀ s = N.linkIter F₀.labs.1 (R.lab Y₀) j := by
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
  rw [← F₀.lab_pts.1, ← hlab, (fseq F₀ s).lab_pts.2.1, fseq_labs]

/-- **The corner at a unit neighbour** (nw2920 §6): if the fan corner `j + 1` at `x` is a unit neighbour, its two
sides `h, k` satisfy `q h k ≤ (d − 2h)(d − 2k)`, `d = deg x`. -/
theorem unit_corner (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 1 / 2 < q)
    (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (hb0 : 0 ≤ fanB F₀ Y₀ 0) (hb1 : fanB F₀ Y₀ 0 < 1)
    {j : ℕ} (hk : tlam R (fseq F₀ (j + 1)).t (fseq F₀ (j + 1)).i = 1) (h3 : 3 ≤ N.deg F₀.labs.1) :
    q * ((fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1)) * (fanB F₀ Y₀ (j + 1) - fanB F₀ Y₀ (j + 2))) ≤
      (N.deg F₀.labs.1 - 2 * (fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1))) *
        (N.deg F₀.labs.1 - 2 * (fanB F₀ Y₀ (j + 1) - fanB F₀ Y₀ (j + 2))) := by
  set X := F₀.labs.1 with hXdef
  set d := N.deg X with hddef
  set h := fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1) with hhdef
  set k := fanB F₀ Y₀ (j + 1) - fanB F₀ Y₀ (j + 2) with hkdef
  have hh0 : 0 < h := by have := fanB_lt F₀ hXY j; rw [hhdef]; linarith
  have hk0 : 0 < k := by have := fanB_lt F₀ hXY (j + 1); rw [hkdef]; linarith
  have hvx : ell F₀ (j + 1) ≠ X := (ell_ne_x F₀ (j + 1)).symm
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hvx
  obtain ⟨g, hd, hside, -, -, hcon, -⟩ := cusp_from hN hP hF F₀ Y₀ rfl hXY hb0
  -- the unit corner is the spoke `m₀`
  obtain ⟨n0, hn0⟩ := fan_num F₀ hXY (j + 1)
  rw [hk, Int.cast_one, mul_one] at hn0
  have hanti : fanB F₀ Y₀ (j + 1) ≤ fanB F₀ Y₀ 0 :=
    (strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)).antitone (Nat.zero_le _)
  have hn00 : 0 ≤ n0 := by
    have : (-1 : ℝ) < n0 := by linarith
    have : (-1 : ℤ) < n0 := by exact_mod_cast this
    omega
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, (m₀ : ℤ) = n0 := ⟨_, Int.toNat_of_nonneg hn00⟩
  have hbj : fanB F₀ Y₀ (j + 1) = -(m₀ : ℝ) := by
    have : (m₀ : ℝ) = n0 := by exact_mod_cast hm₀
    linarith
  have hYW := kept_lab hN F₀ hXY (j + 1) m₀ hbj
  have hHY := kept_corner hN F₀ hXY (j + 1) m₀ hbj
  rw [F₀.lab_pts.1] at hHY
  -- the sides
  have hsd : ∀ i, ‖(fun i => cpt F₀ e₁ e₂ i - g) (i + 1) - (fun i => cpt F₀ e₁ e₂ i - g) i‖ =
      fanB F₀ Y₀ i - fanB F₀ Y₀ (i + 1) := fun i => by
    show ‖(cpt F₀ e₁ e₂ (i + 1) - g) - (cpt F₀ e₁ e₂ i - g)‖ = _
    rw [sub_sub_sub_cancel_right, hside i, fanB_drop F₀ hXY i]
  have hzv : chart (R.vec X) e₁ e₂ (R.vec (ell F₀ (j + 1))) - g = (fun i => cpt F₀ e₁ e₂ i - g) (j + 1) := rfl
  have hκ := kposD_eq F₀ hXY
  have hρ := rhoF_pos F₀ hXY
  have hper := fanB_period F₀ hXY j
  have hbj0 : fanB F₀ Y₀ j < 1 :=
    lt_of_le_of_lt ((strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)).antitone (Nat.zero_le _)) hb1
  generalize (fun i => cpt F₀ e₁ e₂ i - g) = c at hd hcon hsd hzv
  generalize kposD F₀ Y₀ = κ at hd hcon hκ
  generalize rhoF F₀ = ρ at hd hcon hκ hρ
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast h3
  -- positions: the side `j` is read one period on, the side `j + 1` where it is
  have hκj : 0 ≤ κ (j + nper R X) := by
    have : (0 : ℝ) ≤ κ (j + nper R X) := by
      rw [hd.kper j]; push_cast; rw [hκ]
      nlinarith
    exact_mod_cast this
  have hκ1 : 0 ≤ κ (j + 1) := by
    have : (0 : ℝ) ≤ κ (j + 1) := by rw [hκ, hbj, neg_mul_neg]; positivity
    exact_mod_cast this
  have hu : ‖c j - c (j + 1)‖ = h := by rw [norm_sub_rev, hsd j]
  have hv : ‖c (j + 2) - c (j + 1)‖ = k := by rw [hsd (j + 1)]
  -- the perimeter
  have hn2 : 2 ≤ nper R X := by
    by_contra hc
    push Not at hc
    have h1 : nper R X = 1 := by have := hd.pos; omega
    have := hd.cper j
    rw [h1] at this
    rw [this, sub_self, norm_zero] at hu
    linarith
  have hAB : ‖c j - c (j + 2)‖ ≤ d - h - k := by
    have h' := norm_sub_le_drop c (fanB F₀ Y₀) hsd (show j + 2 ≤ j + nper R X by omega)
    rw [hd.cper j, hper] at h'
    linarith
  have hpoly : h ^ 2 + k ^ 2 - (d - h - k) ^ 2 ≤
      2 * ((c j - c (j + 1)).re * (c (j + 2) - c (j + 1)).re + (c j - c (j + 1)).im * (c (j + 2) - c (j + 1)).im) := by
    have e : ‖c j - c (j + 2)‖ ^ 2 = h ^ 2 + k ^ 2 -
        2 * ((c j - c (j + 1)).re * (c (j + 2) - c (j + 1)).re +
          (c j - c (j + 1)).im * (c (j + 2) - c (j + 1)).im) := by
      rw [← hu, ← hv, norm_sq_eq_re_im, norm_sq_eq_re_im, norm_sq_eq_re_im]
      simp only [Complex.sub_re, Complex.sub_im]; ring
    have h0 := norm_nonneg (c j - c (j + 2))
    have : ‖c j - c (j + 2)‖ ^ 2 ≤ (d - h - k) ^ 2 := pow_le_pow_left₀ h0 hAB 2
    linarith
  -- the supplied vertices `A = n_p`, `Y = n_(p+1)`, `B = n_(p+2)` around `x`
  set W : ℕ → Fin N.V := fun i => N.linkIter X (R.lab Y₀) i with hWdef
  have harc : ∀ i, (W i, W (i + 1)) ∈ N.linkArcs X := fun i => by
    have := line_arc (R := R) hN hXY i; rwa [F₀.lab_pts.1] at this
  have hWx : ∀ i, W i ≠ X := fun i => ((ne_of_mem_linkArcs hN (harc i)).1).symm
  have hstep : ∀ i r, r % d ≠ 0 → W (i + r) ≠ W i := fun i r hr => by
    have := linkIter_ne hN (hL X) (harc i) hr
    rwa [hWdef, ← linkIter_add] at this
  have hperW : W (m₀ + d) = W m₀ := by
    have hp := (linkIter_exact_period hN (hL X) (harc m₀)).1
    rw [length_linkArcs hN] at hp
    show N.linkIter X (R.lab Y₀) (m₀ + d) = _
    rw [linkIter_add]; exact hp
  set p := m₀ + d - 1 with hpdef
  have hp1 : p + 1 = m₀ + d := by omega
  have hY : W (p + 1) = ell F₀ (j + 1) := by rw [hp1, hperW, hYW]
  have hAY : W p ≠ W (p + 1) := (hstep p 1 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)).symm
  have hYB : W (p + 1) ≠ W (p + 1 + 1) := (hstep (p + 1) 1 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)).symm
  have hAB' : W p ≠ W (p + 2) := (hstep p 2 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)).symm
  -- heights and the chart
  set z : Fin N.V → ℂ := fun v => chart (R.vec X) e₁ e₂ (R.vec v) - g with hzdef
  set H : Fin N.V → ℝ := fun v => ht (R.vec X) (R.vec v) with hHdef
  have hmk : ∀ u v, u ≠ X → v ≠ X → -mink (R.vec u) (R.vec v) = H u * H v * ‖z u - z v‖ ^ 2 := by
    intro u v hu hv
    rw [hF.neg_mink_chart (R.null u) (R.null v) (ht_pos R hu).ne' (ht_pos R hv).ne']
    simp only [hzdef, hHdef, sub_sub_sub_cancel_right]
  have hH := hingeCmp_of_poly hP
  have hHn : ∀ i, H (W i) ≤ 1 := fun i => by
    have := edge_upper hH hN (hL X) (dedges_of_mem_linkArcs (harc i)).1 (by omega)
    simp only [hHdef, ht]; rw [mink_comm]; exact this
  have hHq : ∀ i, q ≤ H (W i) := fun i => by
    simp only [hHdef, ht]; exact hmin _ _ (hWx i)
  have hedge : ∀ i, -mink (R.vec (W i)) (R.vec (W (i + 1))) ≤ 1 := fun i => by
    have hd' := (dedges_of_mem_linkArcs (harc i)).2.1
    exact edge_upper hH hN (hL _) hd' (deg_ne_zero_of_dedge hN hd')
  have hHY1 : H (ell F₀ (j + 1)) = 1 := by
    simp only [hHdef, ht]; rw [mink_comm, hYW]; exact hHY
  have hzY : z (ell F₀ (j + 1)) = c (j + 1) := hzv
  -- the two vertices in the corner
  have hwedge : ∀ i, 0 ≤ cross (z (W i) - c (j + 1)) (c j - c (j + 1)) ∧
      0 ≤ cross (c (j + 2) - c (j + 1)) (z (W i) - c (j + 1)) := fun i => by
    have hc := hcon (W i) (hWx i)
    have l0 := hd.left_side hc hκj
    have l1 := hd.left_side hc hκ1
    rw [show j + nper R X + 1 = j + 1 + nper R X by ring, hd.cper, hd.cper] at l0
    rw [show j + 1 + 1 = j + 2 from rfl] at l1
    refine ⟨?_, l1⟩
    have : cross (z (W i) - c (j + 1)) (c j - c (j + 1)) = cross (c (j + 1) - c j) (z (W i) - c j) := by
      simp only [cross, Complex.sub_re, Complex.sub_im]; ring
    rw [this]; exact l0
  obtain ⟨P, hPd⟩ : ∃ P, P = (c j - c (j + 1)).re * (c (j + 2) - c (j + 1)).re +
      (c j - c (j + 1)).im * (c (j + 2) - c (j + 1)).im := ⟨_, rfl⟩
  have hhk : 0 < h * k := mul_pos hh0 hk0
  have hPle : P ≤ h * k := by
    have := abs_inner_le (c j - c (j + 1)) (c (j + 2) - c (j + 1))
    rw [← hPd, hu, hv] at this
    exact (abs_le.1 this).2
  have hpoly' : h ^ 2 + k ^ 2 - (d - h - k) ^ 2 ≤ 2 * P := by rw [hPd]; exact hpoly
  -- the cone inequality, the flat corner allowed
  have hcos : ∀ a b : ℂ, 0 ≤ cross a (c j - c (j + 1)) → 0 ≤ cross (c (j + 2) - c (j + 1)) a →
      0 ≤ cross b (c j - c (j + 1)) → 0 ≤ cross (c (j + 2) - c (j + 1)) b →
      P * (‖a‖ * ‖b‖) ≤ (a.re * b.re + a.im * b.im) * (h * k) := by
    intro a b ha1 ha2 hb1 hb2
    rw [hPd, ← hu, ← hv]
    have hcv : 0 ≤ cross (c (j + 2) - c (j + 1)) (c j - c (j + 1)) := hd.cv (j + 1) j
    rcases hcv.lt_or_eq with hD | hD
    · exact wedge_cos hD ha1 ha2 hb1 hb2
    rw [hu, hv, ← hPd]
    have hl := inner_sq_add_cross_sq (c j - c (j + 1)) (c (j + 2) - c (j + 1))
    rw [← hD, hu, hv, ← hPd] at hl
    have e0 : (P + h * k) * (P - h * k) = 0 := by linear_combination hl
    rcases le_or_gt P 0 with hneg | hpos
    · -- opposite sides: the cone is a half-plane
      have e : P = -(h * k) := by
        rcases mul_eq_zero.1 e0 with e | e
        · linarith
        · linarith
      rw [e]
      have h1 := neg_le_of_abs_le (abs_inner_le a b)
      have := mul_le_mul_of_nonneg_right h1 hhk.le
      linarith
    · -- one direction: then the polygon is not around `0`
      exfalso
      have e : P = h * k := by
        rcases mul_eq_zero.1 e0 with e | e
        · linarith
        · linarith
      have hu2 : (c j - c (j + 1)).re ^ 2 + (c j - c (j + 1)).im ^ 2 = h ^ 2 := by
        rw [← norm_sq_eq_re_im, hu]
      have hv2 : (c (j + 2) - c (j + 1)).re ^ 2 + (c (j + 2) - c (j + 1)).im ^ 2 = k ^ 2 := by
        rw [← norm_sq_eq_re_im, hv]
      have hz : (k * (c j - c (j + 1)).re - h * (c (j + 2) - c (j + 1)).re) ^ 2 +
          (k * (c j - c (j + 1)).im - h * (c (j + 2) - c (j + 1)).im) ^ 2 = 0 := by
        linear_combination k ^ 2 * hu2 + h ^ 2 * hv2 + 2 * h * k * hPd - 2 * h * k * e
      obtain ⟨z1, z2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hz
      rw [pow_eq_zero_iff two_ne_zero] at z1 z2
      have i0 := hd.inside j
      have i1 := hd.inside (j + 1)
      rw [show j + 1 + 1 = j + 2 from rfl] at i1
      have : k * orient (c j) (c (j + 1)) 0 + h * orient (c (j + 1)) (c (j + 2)) 0 = 0 := by
        simp only [Complex.sub_re, Complex.sub_im] at z1 z2
        simp only [orient, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im]
        linear_combination (c (j + 1)).im * z1 - (c (j + 1)).re * z2
      linarith [mul_pos hk0 i0, mul_pos hh0 i1]
  -- the heights
  have hA := hWx p
  have hB := hWx (p + 2)
  have hcA := hwedge p
  have hcB := hwedge (p + 2)
  have hab := hcos _ _ hcA.1 hcA.2 hcB.1 hcB.2
  have eM : -mink (R.vec (W p)) (R.vec (W (p + 2))) =
      H (W p) * H (W (p + 2)) * ‖(z (W p) - c (j + 1)) - (z (W (p + 2)) - c (j + 1))‖ ^ 2 := by
    rw [hmk _ _ hA hB, sub_sub_sub_cancel_right (z (W p)) (z (W (p + 2))) (c (j + 1))]
  have eYA : -mink (R.vec (W (p + 1))) (R.vec (W p)) = H (W p) * ‖z (W p) - c (j + 1)‖ ^ 2 := by
    rw [hmk _ _ (hWx _) hA, hY, hHY1, hzY, norm_sub_rev]; ring
  have eYB : -mink (R.vec (W (p + 1))) (R.vec (W (p + 2))) =
      H (W (p + 2)) * ‖z (W (p + 2)) - c (j + 1)‖ ^ 2 := by
    rw [hmk _ _ (hWx _) hB, hY, hHY1, hzY, norm_sub_rev]; ring
  have hM := hmin _ _ hAB'
  rw [eM] at hM
  have hYA0 := hmin _ _ hAY.symm
  rw [eYA] at hYA0
  have hYA1 := hedge p
  rw [mink_comm, eYA] at hYA1
  have hYB0 := hmin _ _ hYB
  rw [show p + 1 + 1 = p + 2 from rfl, eYB] at hYB0
  have hYB1 := hedge (p + 1)
  rw [show p + 1 + 1 = p + 2 from rfl, eYB] at hYB1
  generalize z (W p) - c (j + 1) = a at hab hM hYA0 hYA1
  generalize z (W (p + 2)) - c (j + 1) = b at hab hM hYB0 hYB1
  have hqA := hHq p
  have hqB := hHq (p + 2)
  have h1A := hHn p
  have h1B := hHn (p + 2)
  generalize H (W p) = HA at hM hYA0 hYA1 hqA h1A
  generalize H (W (p + 2)) = HB at hM hYB0 hYB1 hqB h1B
  have hq0 : 0 < q := by linarith
  have hHAB : 0 ≤ HA * HB := mul_nonneg (by linarith) (by linarith)
  set σ := Real.sqrt (HA * HB) with hσ
  have hσ2 : σ * σ = HA * HB := Real.mul_self_sqrt hHAB
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hr2 : (σ * ‖a‖) ^ 2 = (HA * ‖a‖ ^ 2) * HB := by rw [mul_pow, sq σ, hσ2]; ring
  have hs2 : (σ * ‖b‖) ^ 2 = (HB * ‖b‖ ^ 2) * HA := by rw [mul_pow, sq σ, hσ2]; ring
  have hr0 : 0 ≤ σ * ‖a‖ := by positivity
  have hs0 : 0 ≤ σ * ‖b‖ := by positivity
  have hrq : q ≤ σ * ‖a‖ := by
    have : q ^ 2 ≤ (σ * ‖a‖) ^ 2 := by rw [hr2, sq]; exact mul_le_mul hYA0 hqB hq0.le (by linarith)
    exact (pow_le_pow_iff_left₀ hq0.le hr0 two_ne_zero).1 this
  have hr1 : σ * ‖a‖ ≤ 1 := by
    have : (σ * ‖a‖) ^ 2 ≤ 1 ^ 2 := by
      rw [hr2, one_pow]; exact mul_le_one₀ hYA1 (by linarith) h1B
    exact (pow_le_pow_iff_left₀ hr0 zero_le_one two_ne_zero).1 this
  have hsq : q ≤ σ * ‖b‖ := by
    have : q ^ 2 ≤ (σ * ‖b‖) ^ 2 := by rw [hs2, sq]; exact mul_le_mul hYB0 hqA hq0.le (by linarith)
    exact (pow_le_pow_iff_left₀ hq0.le hs0 two_ne_zero).1 this
  have hs1 : σ * ‖b‖ ≤ 1 := by
    have : (σ * ‖b‖) ^ 2 ≤ 1 ^ 2 := by
      rw [hs2, one_pow]; exact mul_le_one₀ hYB1 (by linarith) h1A
    exact (pow_le_pow_iff_left₀ hs0 zero_le_one two_ne_zero).1 this
  -- `M ≤ r² + s² − 2 r s c` with `c = P / (h k)`
  have hnab : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a.re * b.re + a.im * b.im) := by
    rw [norm_sq_eq_re_im, norm_sq_eq_re_im a, norm_sq_eq_re_im b]
    simp only [Complex.sub_re, Complex.sub_im]; ring
  have hcle : P / (h * k) ≤ 1 := (div_le_one hhk).2 hPle
  have hcab : P / (h * k) * (‖a‖ * ‖b‖) ≤ a.re * b.re + a.im * b.im := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hhk]; exact hab
  have hMle : HA * HB * ‖a - b‖ ^ 2 ≤
      (σ * ‖a‖) ^ 2 + (σ * ‖b‖) ^ 2 - 2 * (σ * ‖a‖) * (σ * ‖b‖) * (P / (h * k)) := by
    have e1 : (σ * ‖a‖) ^ 2 + (σ * ‖b‖) ^ 2 - 2 * (σ * ‖a‖) * (σ * ‖b‖) * (P / (h * k)) =
        HA * HB * (‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (P / (h * k) * (‖a‖ * ‖b‖))) := by
      have e2 : 2 * (σ * ‖a‖) * (σ * ‖b‖) * (P / (h * k)) = 2 * (σ * σ) * (‖a‖ * ‖b‖) * (P / (h * k)) := by
        ring
      rw [e2, mul_pow, mul_pow, sq σ, hσ2]; ring
    rw [e1, hnab]
    exact mul_le_mul_of_nonneg_left (by linarith) hHAB
  have hbox := box_corner hq hrq hr1 hsq hs1 hM hcle hMle
  have hq2 : q ≤ 2 * (1 - P / (h * k)) := hM.trans hbox
  have : q * (h * k) ≤ 2 * (h * k) - 2 * P := by
    have := mul_le_mul_of_nonneg_right hq2 hhk.le
    rw [show 2 * (1 - P / (h * k)) * (h * k) = 2 * (h * k) - 2 * P by field_simp] at this
    exact this
  have e : ((d : ℝ) - 2 * h) * (d - 2 * k) = 2 * (h * k) - h ^ 2 - k ^ 2 + (d - h - k) ^ 2 := by ring
  linarith

/-- **No long corner against a corner `≥ 2` at a unit end** (nw2920 §6): at degree `≤ 6`, the two corners at a unit
neighbour are not `≥ 5/2` and `≥ 2`. -/
theorem no_long_two (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 1 / 2 < q)
    (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (hb0 : 0 ≤ fanB F₀ Y₀ 0) (hb1 : fanB F₀ Y₀ 0 < 1)
    {j : ℕ} (hk : tlam R (fseq F₀ (j + 1)).t (fseq F₀ (j + 1)).i = 1)
    (h1 : 5 / 2 ≤ fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1) ∧ 2 ≤ fanB F₀ Y₀ (j + 1) - fanB F₀ Y₀ (j + 2) ∨
      2 ≤ fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1) ∧ 5 / 2 ≤ fanB F₀ Y₀ (j + 1) - fanB F₀ Y₀ (j + 2)) : False := by
  have c1 := corner_le_deg hN hP F₀ hXY hb0 j
  have c2 := corner_le_deg hN hP F₀ hXY hb0 (j + 1)
  have hd6 : (N.deg F₀.labs.1 : ℝ) ≤ 6 := by exact_mod_cast (deg_le_maxDeg _).trans hM
  have h3 : 3 ≤ N.deg F₀.labs.1 := by
    have : (3 : ℝ) ≤ N.deg F₀.labs.1 := by rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
    exact_mod_cast this
  have u := unit_corner hN hP hL hmin hq F₀ hXY hb0 hb1 hk h3
  generalize fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1) = h at u c1 h1
  generalize fanB F₀ Y₀ (j + 1) - fanB F₀ Y₀ (j + 2) = k at u c2 h1
  generalize (N.deg F₀.labs.1 : ℝ) = d at u c1 c2 hd6
  have hA : 0 ≤ d - 2 * h := by linarith
  have hB : 0 ≤ d - 2 * k := by linarith
  rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
  · have e1 : (d - 2 * h) * (d - 2 * k) ≤ 1 * 2 := mul_le_mul (by linarith) (by linarith) hB (by norm_num)
    have e2 : 5 / 2 * 2 ≤ h * k := mul_le_mul a b (by norm_num) (by linarith)
    nlinarith
  · have e1 : (d - 2 * h) * (d - 2 * k) ≤ 2 * 1 := mul_le_mul (by linarith) (by linarith) hB (by norm_num)
    have e2 : 2 * (5 / 2) ≤ h * k := mul_le_mul a b (by norm_num) (by linarith)
    nlinarith

/-- **Two corners `≥ 2` at a unit end of a degree-five vertex are impossible** (nw2920 §6). -/
theorem deg_five_two (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 1 / 2 < q)
    (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (hb0 : 0 ≤ fanB F₀ Y₀ 0) (hb1 : fanB F₀ Y₀ 0 < 1)
    {j : ℕ} (hk : tlam R (fseq F₀ (j + 1)).t (fseq F₀ (j + 1)).i = 1) (h5 : N.deg F₀.labs.1 = 5)
    (h1 : 2 ≤ fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1)) (h2 : 2 ≤ fanB F₀ Y₀ (j + 1) - fanB F₀ Y₀ (j + 2)) : False := by
  have c1 := corner_le_deg hN hP F₀ hXY hb0 j
  have c2 := corner_le_deg hN hP F₀ hXY hb0 (j + 1)
  have u := unit_corner hN hP hL hmin hq F₀ hXY hb0 hb1 hk (by omega)
  rw [h5] at u c1 c2
  generalize fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1) = h at u c1 h1
  generalize fanB F₀ Y₀ (j + 1) - fanB F₀ Y₀ (j + 2) = k at u c2 h2
  push_cast at u c1 c2
  have hA : 0 ≤ 5 - 2 * h := by linarith
  have hB : 0 ≤ 5 - 2 * k := by linarith
  have e1 : (5 - 2 * h) * (5 - 2 * k) ≤ 1 * 1 := mul_le_mul (by linarith) (by linarith) hB (by norm_num)
  have e2 : 2 * 2 ≤ h * k := mul_le_mul h1 h2 (by norm_num) (by linarith)
  nlinarith

end Net

end

end IdealPrime
