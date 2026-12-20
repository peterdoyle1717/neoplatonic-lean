import IdealPrime.Sectors

/-!
# No sector of length five

Second proof, package S, nw2920 §2. A unit sector of length five at `x` is two faces `(1,2,5)` through the
neighbour `v` of label two (`Ladder.sector_five`). In the cusp polygon of `x` its two sides at `v` have length `5/2`
and the rest of the perimeter at most `1`, so the polygon lies in the wedge at `v` of angle `< π/3`. The supplied
marks two and three are at distance `1/2` from `v` along the two sides; the arms against `v` put their vertices
`W₂, W₃` within `w/2` of `v`, `w ≥ 1` their roots, and two points of the narrow wedge are no farther apart than the
farther of them from its apex (`wedge_sub`). So `−⟨W₂, W₃⟩ ≤ 1/4`, against the minimum.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset

noncomputable section

/-! ## Two points in a narrow wedge -/

/-- **Two points in a narrow wedge** (nw2920 §2): for `A, B` of equal length at angle at most `π/3`
(`|A − B|² ≤ |A|²`), two points `a, b` of the cone they span satisfy `|a − b|² ≤ max(|a|², |b|²)`. -/
theorem wedge_sub {A B a b : ℂ} (hAB : ‖A‖ = ‖B‖) (hn : ‖A - B‖ ^ 2 ≤ ‖A‖ ^ 2) (hD : 0 < cross B A)
    (ha1 : 0 ≤ cross a A) (ha2 : 0 ≤ cross B a) (hb1 : 0 ≤ cross b A) (hb2 : 0 ≤ cross B b) :
    ‖a - b‖ ^ 2 ≤ max (‖a‖ ^ 2) (‖b‖ ^ 2) := by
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
  obtain ⟨S, hSd⟩ : ∃ S, S = A.re ^ 2 + A.im ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P, P = A.re * B.re + A.im * B.im := ⟨_, rfl⟩
  have hS : ‖A‖ ^ 2 = S := by rw [norm_sq_eq_re_im, hSd]
  have hSB : B.re ^ 2 + B.im ^ 2 = S := by rw [← norm_sq_eq_re_im B, ← hAB, hS]
  have hnAB : ‖A - B‖ ^ 2 = 2 * S - 2 * P := by
    rw [norm_sq_eq_re_im]; simp only [Complex.sub_re, Complex.sub_im]
    linear_combination (-1 : ℝ) * hSd + hSB + 2 * hPd
  have hP1 : S ≤ 2 * P := by linarith
  have hP2 : P ≤ S := by nlinarith [sq_nonneg (A.re - B.re), sq_nonneg (A.im - B.im)]
  have hna : ‖a‖ ^ 2 = S * (α ^ 2 + β ^ 2) + 2 * P * α * β := by
    rw [norm_sq_eq_re_im, ea.1, ea.2]
    linear_combination α ^ 2 * hSB - β ^ 2 * hSd - 2 * α * β * hPd
  have hnb : ‖b‖ ^ 2 = S * (γ ^ 2 + δ ^ 2) + 2 * P * γ * δ := by
    rw [norm_sq_eq_re_im, eb.1, eb.2]
    linear_combination γ ^ 2 * hSB - δ ^ 2 * hSd - 2 * γ * δ * hPd
  obtain ⟨I, hId⟩ : ∃ I, I = a.re * b.re + a.im * b.im := ⟨_, rfl⟩
  have hI : I = S * (α * γ + β * δ) + P * (α * δ + β * γ) := by
    rw [hId, ea.1, ea.2, eb.1, eb.2]
    linear_combination α * γ * hSB - β * δ * hSd - (α * δ + β * γ) * hPd
  have hnab : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * I := by
    rw [norm_sq_eq_re_im, norm_sq_eq_re_im a, norm_sq_eq_re_im b]
    simp only [Complex.sub_re, Complex.sub_im]; rw [hId]; ring
  have hS0 : 0 ≤ S := by rw [hSd]; positivity
  have hP0 : 0 ≤ P := by linarith
  have hI0 : 0 ≤ I := by rw [hI]; positivity
  have key : ‖a‖ ^ 2 * ‖b‖ ^ 2 ≤ 4 * I ^ 2 := by
    rw [hna, hnb, hI]
    have e : 4 * (S * (α * γ + β * δ) + P * (α * δ + β * γ)) ^ 2 -
        (S * (α ^ 2 + β ^ 2) + 2 * P * α * β) * (S * (γ ^ 2 + δ ^ 2) + 2 * P * γ * δ) =
        3 * S ^ 2 * (α * γ + β * δ) ^ 2 + 6 * S * P * (α * γ + β * δ) * (α * δ + β * γ) +
          (4 * P ^ 2 - S ^ 2) * (α * δ + β * γ) ^ 2 + 4 * (S ^ 2 - P ^ 2) * (α * β * γ * δ) := by ring
    have h1 : 0 ≤ 4 * P ^ 2 - S ^ 2 := by
      have := mul_nonneg (show 0 ≤ 2 * P - S by linarith) (show 0 ≤ 2 * P + S by linarith)
      exact this.trans_eq (by ring)
    have h2 : 0 ≤ S ^ 2 - P ^ 2 := by
      have := mul_nonneg (show 0 ≤ S - P by linarith) (show 0 ≤ S + P by linarith)
      exact this.trans_eq (by ring)
    have hX : 0 ≤ α * γ + β * δ := by positivity
    have hY : 0 ≤ α * δ + β * γ := by positivity
    have t1 : 0 ≤ 3 * S ^ 2 * (α * γ + β * δ) ^ 2 := by positivity
    have t2 : 0 ≤ 6 * S * P * (α * γ + β * δ) * (α * δ + β * γ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hS0) hP0) hX) hY
    have t3 : 0 ≤ (4 * P ^ 2 - S ^ 2) * (α * δ + β * γ) ^ 2 := mul_nonneg h1 (sq_nonneg _)
    have t4 : 0 ≤ 4 * (S ^ 2 - P ^ 2) * (α * β * γ * δ) :=
      mul_nonneg (mul_nonneg (by norm_num) h2) (by positivity)
    rw [← sub_nonneg, e]
    exact add_nonneg (add_nonneg (add_nonneg t1 t2) t3) t4
  have h2I : ‖a‖ * ‖b‖ ≤ 2 * I := by
    have h0 : 0 ≤ ‖a‖ * ‖b‖ := by positivity
    have : (‖a‖ * ‖b‖) ^ 2 ≤ (2 * I) ^ 2 := by rw [mul_pow, mul_pow]; linarith
    exact (pow_le_pow_iff_left₀ h0 (by linarith) two_ne_zero).1 this
  rw [hnab]
  rcases le_total ‖a‖ ‖b‖ with h | h
  · have : ‖a‖ ^ 2 ≤ ‖a‖ * ‖b‖ := by rw [sq]; exact mul_le_mul_of_nonneg_left h (norm_nonneg a)
    exact le_max_of_le_right (by linarith)
  · have : ‖b‖ ^ 2 ≤ ‖a‖ * ‖b‖ := by rw [sq]; exact mul_le_mul_of_nonneg_right h (norm_nonneg b)
    exact le_max_of_le_left (by linarith)

/-! ## The sampled polygon -/

section Sample

variable {c : ℕ → ℂ} {κ : ℕ → ℤ} {n M : ℕ}

/-- A point of the sampled polygon is on the left of each side of the corner polygon. -/
theorem SampleData.left_side (hd : SampleData c κ n M) {z : ℂ} (hz : Contains (sample c κ) M z) {i : ℕ}
    (h0 : 0 ≤ κ i) : 0 ≤ cross (c (i + 1) - c i) (z - c i) := by
  set k := (κ i).toNat with hkdef
  have hk : (k : ℤ) = κ i := Int.toNat_of_nonneg h0
  have h1 := hd.sample_corner i h0
  have hlt := hd.mono i
  have h2 := hd.sample_eq i (k + 1) (by push_cast; omega) (by push_cast; omega)
  have ht := hd.tpar_pos (j := i) (k := ((k + 1 : ℕ) : ℤ)) (by push_cast; omega)
  have := hz k
  rw [← hkdef] at h1
  rw [h1, h2, onSide] at this
  simp only [orient, cross, add_sub_cancel_left, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] at this ⊢
  by_contra hn
  push Not at hn
  nlinarith

end Sample


/-- Along the corner polygon, `‖c b − c a‖` is at most the drop of any `f` that measures the sides. -/
theorem norm_sub_le_drop (c : ℕ → ℂ) (f : ℕ → ℝ) (hf : ∀ i, ‖c (i + 1) - c i‖ = f i - f (i + 1)) {a b : ℕ}
    (hab : a ≤ b) : ‖c b - c a‖ ≤ f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    calc ‖c (b + 1) - c a‖ = ‖(c (b + 1) - c b) + (c b - c a)‖ := by ring_nf
      _ ≤ ‖c (b + 1) - c b‖ + ‖c b - c a‖ := norm_add_le _ _
      _ ≤ _ := by rw [hf b]; linarith

/-- Lagrange's identity in the plane, in the form used for two sides of equal length. -/
theorem norm_sub_mul_norm_add (u v : ℂ) :
    ‖u - v‖ ^ 2 * ‖u + v‖ ^ 2 = (‖u‖ ^ 2 - ‖v‖ ^ 2) ^ 2 + 4 * cross v u ^ 2 := by
  simp only [norm_sq_eq_re_im, cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  ring

/-! ## No sector of length five -/

section Net

variable {N : Net} {R : RivinWitness N}

/-- **No length-five sector** (nw2920 §2). In the cusp polygon of `x`, from an aligned start, a unit corner `j`
followed by two drops of `5/2` is impossible when every `−⟨u, v⟩ > 1/4`. -/
theorem no_five (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 1 / 4 < q)
    (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (hb0 : 0 ≤ fanB F₀ Y₀ 0) (hb1 : fanB F₀ Y₀ 0 < 1)
    {j : ℕ} (hk0 : tlam R (fseq F₀ j).t (fseq F₀ j).i = 1)
    (hd0 : fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1) = 5 / 2)
    (hd1 : fanB F₀ Y₀ (j + 1) - fanB F₀ Y₀ (j + 2) = 5 / 2) : False := by
  set X := F₀.labs.1 with hXdef
  have hvx : ell F₀ (j + 1) ≠ X := (ell_ne_x F₀ (j + 1)).symm
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hvx
  obtain ⟨g, hd, hside, -, -, hcon, harm⟩ := cusp_from hN hP hF F₀ Y₀ rfl hXY hb0
  -- the unit corner sits at a mark
  obtain ⟨n0, hn0⟩ := fan_num F₀ hXY j
  rw [hk0, Int.cast_one, mul_one] at hn0
  have hanti : fanB F₀ Y₀ j ≤ fanB F₀ Y₀ 0 :=
    (strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)).antitone (Nat.zero_le j)
  have hn00 : 0 ≤ n0 := by
    have : (-1 : ℝ) < n0 := by linarith
    have : (-1 : ℤ) < n0 := by exact_mod_cast this
    omega
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, (m₀ : ℤ) = n0 := ⟨_, Int.toNat_of_nonneg hn00⟩
  have hbj : fanB F₀ Y₀ j = -(m₀ : ℝ) := by
    have : (m₀ : ℝ) = n0 := by exact_mod_cast hm₀
    linarith
  -- the sides
  have hsd : ∀ i, ‖(fun i => cpt F₀ e₁ e₂ i - g) (i + 1) - (fun i => cpt F₀ e₁ e₂ i - g) i‖ =
      fanB F₀ Y₀ i - fanB F₀ Y₀ (i + 1) := fun i => by
    show ‖(cpt F₀ e₁ e₂ (i + 1) - g) - (cpt F₀ e₁ e₂ i - g)‖ = _
    rw [sub_sub_sub_cancel_right, hside i, fanB_drop F₀ hXY i]
  have hzv : chart (R.vec X) e₁ e₂ (R.vec (ell F₀ (j + 1))) - g = (fun i => cpt F₀ e₁ e₂ i - g) (j + 1) := rfl
  have hκ := kposD_eq F₀ hXY
  have hρ := rhoF_pos F₀ hXY
  have hper := fanB_period F₀ hXY j
  generalize (fun i => cpt F₀ e₁ e₂ i - g) = c at hd hcon harm hsd hzv
  generalize kposD F₀ Y₀ = κ at hd hcon harm hκ
  generalize rhoF F₀ = ρ at hd hcon harm hκ hρ
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hκj : (κ j : ℝ) = ρ * m₀ := by rw [hκ, hbj]; ring
  have hκ1 : (κ (j + 1) : ℝ) = ρ * m₀ + 5 / 2 * ρ := by
    rw [hκ, show fanB F₀ Y₀ (j + 1) = -(m₀ : ℝ) - 5 / 2 by linarith]; ring
  have hκ2 : (κ (j + 1 + 1) : ℝ) = ρ * m₀ + 5 * ρ := by
    rw [hκ, show fanB F₀ Y₀ (j + 1 + 1) = -(m₀ : ℝ) - 5 by linarith]; ring
  have hκj0 : 0 ≤ κ j := by
    have : (0 : ℝ) ≤ κ j := by rw [hκj]; positivity
    exact_mod_cast this
  have hκ10 : 0 ≤ κ (j + 1) := hκj0.trans (hd.mono j).le
  -- the marks two and three, at `1/2` from the corner `j + 1`
  have hA : ‖c j - c (j + 1)‖ = 5 / 2 := by rw [norm_sub_rev, hsd j, hd0]
  have hB : ‖c (j + 2) - c (j + 1)‖ = 5 / 2 := by rw [hsd (j + 1), hd1]
  have hm2 : ‖sample c κ (ρ * (m₀ + 2)) - c (j + 1)‖ ^ 2 = 1 / 4 := by
    have h1 : κ j ≤ ((ρ * (m₀ + 2) : ℕ) : ℤ) := by
      have : (κ j : ℝ) ≤ ((ρ * (m₀ + 2) : ℕ) : ℝ) := by push_cast; rw [hκj]; nlinarith
      exact_mod_cast this
    have h2 : ((ρ * (m₀ + 2) : ℕ) : ℤ) ≤ κ (j + 1) := by
      have : ((ρ * (m₀ + 2) : ℕ) : ℝ) ≤ (κ (j + 1) : ℝ) := by push_cast; rw [hκ1]; nlinarith
      exact_mod_cast this
    have ht : tpar κ j ((ρ * (m₀ + 2) : ℕ) : ℤ) = 4 / 5 := by
      simp only [tpar]; push_cast; rw [hκj, hκ1, div_eq_iff (ne_of_gt (by linarith))]; ring
    rw [hd.sample_eq j _ h1 h2, onSide, ht,
      show c j + ((4 / 5 : ℝ) : ℂ) * (c (j + 1) - c j) - c (j + 1) = ((1 / 5 : ℝ) : ℂ) * (c j - c (j + 1)) by
        push_cast; ring,
      norm_mul, Complex.norm_of_nonneg (by norm_num), hA]
    norm_num
  have hm3 : ‖sample c κ (ρ * (m₀ + 3)) - c (j + 1)‖ ^ 2 = 1 / 4 := by
    have h1 : κ (j + 1) ≤ ((ρ * (m₀ + 3) : ℕ) : ℤ) := by
      have : (κ (j + 1) : ℝ) ≤ ((ρ * (m₀ + 3) : ℕ) : ℝ) := by push_cast; rw [hκ1]; nlinarith
      exact_mod_cast this
    have h2 : ((ρ * (m₀ + 3) : ℕ) : ℤ) ≤ κ (j + 1 + 1) := by
      have : ((ρ * (m₀ + 3) : ℕ) : ℝ) ≤ (κ (j + 1 + 1) : ℝ) := by push_cast; rw [hκ2]; nlinarith
      exact_mod_cast this
    have ht : tpar κ (j + 1) ((ρ * (m₀ + 3) : ℕ) : ℤ) = 1 / 5 := by
      simp only [tpar]; push_cast; rw [hκ1, hκ2, div_eq_iff (ne_of_gt (by linarith))]; ring
    rw [hd.sample_eq (j + 1) _ h1 h2, onSide, ht, show j + 1 + 1 = j + 2 from rfl, add_sub_cancel_left,
      norm_mul, Complex.norm_of_nonneg (by norm_num), hB]
    norm_num
  -- the perimeter: the other sides add to `deg x − 5 ≤ 1`
  have hn2 : 2 ≤ nper R X := by
    by_contra h
    push Not at h
    have h1 : nper R X = 1 := by have := hd.pos; omega
    have := hd.cper j
    rw [h1] at this
    rw [this, sub_self, norm_zero] at hA
    norm_num at hA
  have hdeg6 : (N.deg X : ℝ) ≤ 6 := by exact_mod_cast (deg_le_maxDeg X).trans hM
  have hAB : ‖c j - c (j + 2)‖ ≤ N.deg X - 5 := by
    have h := norm_sub_le_drop c (fanB F₀ Y₀) hsd (show j + 2 ≤ j + nper R X by omega)
    rw [hd.cper j, hper] at h
    have : fanB F₀ Y₀ (j + 2) = fanB F₀ Y₀ j - 5 := by linarith
    linarith
  have hdeg2 : 2 ≤ N.deg X := by
    have : (2 : ℝ) ≤ N.deg X := by linarith [norm_nonneg (c j - c (j + 2))]
    exact_mod_cast this
  -- the angle at the corner `j + 1` is positive
  have hD : 0 < cross (c (j + 2) - c (j + 1)) (c j - c (j + 1)) := by
    have hcv : 0 ≤ cross (c (j + 2) - c (j + 1)) (c j - c (j + 1)) := hd.cv (j + 1) j
    rcases hcv.lt_or_eq with h | h
    · exact h
    exfalso
    have h0 := norm_sub_mul_norm_add (c j - c (j + 1)) (c (j + 2) - c (j + 1))
    rw [hA, hB, ← h] at h0
    norm_num at h0
    rcases h0 with h0 | h0
    · have e : c (j + 2) = c j := by
        have := sub_eq_zero.1 h0
        linear_combination -this
      have i0 := hd.inside j
      have i1 := hd.inside (j + 1)
      rw [show j + 1 + 1 = j + 2 from rfl, e] at i1
      have : orient (c (j + 1)) (c j) 0 = -orient (c j) (c (j + 1)) 0 := by
        simp only [orient, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im]; ring
      linarith
    · have e : c j - c (j + 2) = (2 : ℂ) * (c j - c (j + 1)) := by
        linear_combination (-1 : ℂ) * h0
      rw [e, norm_mul, hA] at hAB
      norm_num at hAB
      linarith
  -- the arms against the corner `j + 1`
  set W : ℕ → Fin N.V := fun i => N.linkIter X (R.lab Y₀) i with hWdef
  have harc : ∀ i, (W i, W (i + 1)) ∈ N.linkArcs X := fun i => by
    have := line_arc (R := R) hN hXY i; rwa [F₀.lab_pts.1] at this
  have hWx : ∀ i, W i ≠ X := fun i => ((ne_of_mem_linkArcs hN (harc i)).1).symm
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
  have hH0 : ∀ i, 0 ≤ H (W i) := fun i => (ht_pos R (hWx i)).le
  have hHv := ht_pos R hvx
  have harm' : ∀ m, ‖sample c κ (ρ * m) - c (j + 1)‖ ^ 2 = 1 / 4 →
      H (W m) * ‖z (W m) - c (j + 1)‖ ^ 2 ≤ 1 / 4 := fun m hm => by
    have h := harm m _ hvx
    rw [hzv, hm, hmk _ _ (hWx m) hvx] at h
    have hz : z (ell F₀ (j + 1)) = c (j + 1) := hzv
    rw [hz] at h
    have : H (ell F₀ (j + 1)) * (H (W m) * ‖z (W m) - c (j + 1)‖ ^ 2) ≤ H (ell F₀ (j + 1)) * (1 / 4) := by
      linarith
    exact le_of_mul_le_mul_left this hHv
  have ha := harm' (m₀ + 2) hm2
  have hb := harm' (m₀ + 3) hm3
  -- both vertices lie in the wedge at the corner `j + 1`
  have hwedge : ∀ i, 0 ≤ cross (z (W i) - c (j + 1)) (c j - c (j + 1)) ∧
      0 ≤ cross (c (j + 2) - c (j + 1)) (z (W i) - c (j + 1)) := fun i => by
    have hc := hcon (W i) (hWx i)
    have l0 := hd.left_side hc hκj0
    have l1 := hd.left_side hc hκ10
    rw [show j + 1 + 1 = j + 2 from rfl] at l1
    refine ⟨?_, l1⟩
    have : cross (z (W i) - c (j + 1)) (c j - c (j + 1)) = cross (c (j + 1) - c j) (z (W i) - c j) := by
      simp only [cross, Complex.sub_re, Complex.sub_im]; ring
    rw [this]; exact l0
  have hn : ‖(c j - c (j + 1)) - (c (j + 2) - c (j + 1))‖ ^ 2 ≤ ‖c j - c (j + 1)‖ ^ 2 := by
    rw [sub_sub_sub_cancel_right, hA]
    have h0 := norm_nonneg (c j - c (j + 2))
    nlinarith
  have hw := wedge_sub (hA.trans hB.symm) hn hD (hwedge (m₀ + 2)).1 (hwedge (m₀ + 2)).2
    (hwedge (m₀ + 3)).1 (hwedge (m₀ + 3)).2
  rw [sub_sub_sub_cancel_right] at hw
  -- the two vertices are distinct, and too close
  have hne : W (m₀ + 2) ≠ W (m₀ + 3) := by
    have h := linkIter_ne hN (hL X) (harc (m₀ + 2)) (j := 1) (by rw [Nat.one_mod_eq_one.2 (by omega)]; omega)
    intro e
    apply h
    show N.linkIter X (W (m₀ + 2)) 1 = W (m₀ + 2)
    rw [hWdef, ← linkIter_add]
    exact e.symm
  have hq' := hmin _ _ hne
  rw [hmk _ _ (hWx _) (hWx _)] at hq'
  have h2 := hH0 (m₀ + 2)
  have h3 := hH0 (m₀ + 3)
  have h2' := hHn (m₀ + 2)
  have h3' := hHn (m₀ + 3)
  have hp : H (W (m₀ + 2)) * H (W (m₀ + 3)) * ‖z (W (m₀ + 2)) - z (W (m₀ + 3))‖ ^ 2 ≤
      H (W (m₀ + 2)) * H (W (m₀ + 3)) *
        max (‖z (W (m₀ + 2)) - c (j + 1)‖ ^ 2) (‖z (W (m₀ + 3)) - c (j + 1)‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hw (mul_nonneg h2 h3)
  rcases le_total (‖z (W (m₀ + 2)) - c (j + 1)‖ ^ 2) (‖z (W (m₀ + 3)) - c (j + 1)‖ ^ 2) with h | h
  · rw [max_eq_right h] at hp
    have : H (W (m₀ + 2)) * (H (W (m₀ + 3)) * ‖z (W (m₀ + 3)) - c (j + 1)‖ ^ 2) ≤ 1 * (1 / 4) :=
      mul_le_mul h2' hb (mul_nonneg h3 (sq_nonneg _)) zero_le_one
    have e : H (W (m₀ + 2)) * H (W (m₀ + 3)) * ‖z (W (m₀ + 3)) - c (j + 1)‖ ^ 2 =
        H (W (m₀ + 2)) * (H (W (m₀ + 3)) * ‖z (W (m₀ + 3)) - c (j + 1)‖ ^ 2) := by ring
    linarith
  · rw [max_eq_left h] at hp
    have : H (W (m₀ + 3)) * (H (W (m₀ + 2)) * ‖z (W (m₀ + 2)) - c (j + 1)‖ ^ 2) ≤ 1 * (1 / 4) :=
      mul_le_mul h3' ha (mul_nonneg h2 (sq_nonneg _)) zero_le_one
    have e : H (W (m₀ + 2)) * H (W (m₀ + 3)) * ‖z (W (m₀ + 2)) - c (j + 1)‖ ^ 2 =
        H (W (m₀ + 3)) * (H (W (m₀ + 2)) * ‖z (W (m₀ + 2)) - c (j + 1)‖ ^ 2) := by ring
    linarith

/-- **Sector lengths** (nw2920 §2 with Theorem X): at `1/2 < q < 1`, from an aligned start, a unit sector at `x`
(unit corners `j < j'`, none between) has length `1`, `2` or `3`. -/
theorem sector_len_three (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 1 / 2 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
    (hb0 : 0 ≤ fanB F₀ Y₀ 0) (hb1 : fanB F₀ Y₀ 0 < 1) {j j' : ℕ} (hjj : j < j')
    (h1 : tlam R (fseq F₀ j).t (fseq F₀ j).i = 1) (h2 : tlam R (fseq F₀ j').t (fseq F₀ j').i = 1)
    (hmid : ∀ i, j < i → i < j' → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i) :
    fanB F₀ Y₀ j - fanB F₀ Y₀ j' = 1 ∨ fanB F₀ Y₀ j - fanB F₀ Y₀ j' = 2 ∨
      fanB F₀ Y₀ j - fanB F₀ Y₀ j' = 3 := by
  obtain ⟨hk, hc, hd, hn, hu, hm, hone⟩ := fan_ladder hN hP hL hM hE hmin hq hq1 F₀ hXY
  rcases Ladder.sector_len hk hc hd hn hu hm hone hjj h1 h2 hmid with h | h | h | h <;> try simp only at h
  · left; linarith
  · right; left; linarith
  · right; right; linarith
  exfalso
  obtain ⟨rfl, hk1, hc0, hc1⟩ := Ladder.sector_five hk hc hd hn hu hm hone hjj h1 h2 hmid h
  have e0 := hd j
  have e1 := hd (j + 1)
  try simp only at e0 e1 hc0 hc1 hk1
  rw [hc0, h1, hk1] at e0
  rw [hc1, hk1, show j + 1 + 1 = j + 2 from rfl, h2] at e1
  push_cast at e0 e1
  exact no_five hN hP hL hM hmin (by linarith) F₀ hXY hb0 hb1 h1 (by linarith) (by linarith)

end Net

end

end IdealPrime
