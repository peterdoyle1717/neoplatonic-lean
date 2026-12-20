import IdealPrime.Polygon

/-!
# The sampled polygon

`notes/g1-specs/2026-11-05-idealprime-cuspgon.md` §3, with fix 3 of its G1 verdict. Corners `c j` at integer
positions `κ j`; `sample c κ k` is the point at position `k` on the side `c j → c (j+1)` holding it. The winding
condition comes from the farthest-corner argument, `ConvexLoop.wind_of_far`: a convex loop around `0` whose farthest
vertex is visited once per period winds once.
-/

namespace IdealPrime

open Complex Finset FixedSep.ConvexTurn
open scoped Real

noncomputable section

/-! ## Convex loops -/

/-- `ConvexAround` without the winding condition. -/
structure ConvexLoop (b : ℕ → ℂ) (M : ℕ) : Prop where
  pos : 0 < M
  periodic : ∀ k, b (k + M) = b k
  inside : ∀ k, 0 < orient (b k) (b (k + 1)) 0
  convex : ∀ k j, 0 ≤ orient (b k) (b (k + 1)) (b j)

/-- A point `u` at least as far from `0` as `a` and `a'`, in the sector from `a` to `a'` and on the closed left of
the chord `a a'`, is `a`. -/
theorem far_eq {a a' u : ℂ} (ha : ‖a‖ ≤ ‖u‖) (ha' : ‖a'‖ ≤ ‖u‖) (h1 : 0 ≤ cross a u) (h2 : 0 < cross u a')
    (h : 0 ≤ orient a a' u) : a = u := by
  have na : a.re ^ 2 + a.im ^ 2 ≤ u.re ^ 2 + u.im ^ 2 := by
    rw [← sq_norm_eq, ← sq_norm_eq]; exact pow_le_pow_left₀ (norm_nonneg _) ha 2
  have na' : a'.re ^ 2 + a'.im ^ 2 ≤ u.re ^ 2 + u.im ^ 2 := by
    rw [← sq_norm_eq, ← sq_norm_eq]; exact pow_le_pow_left₀ (norm_nonneg _) ha' 2
  have hR : 0 ≤ u.re ^ 2 + u.im ^ 2 := by positivity
  have key : (u.re ^ 2 + u.im ^ 2) * orient a a' u =
      (u.re * a'.re + u.im * a'.im - (u.re ^ 2 + u.im ^ 2)) * cross a u +
      (a.re * u.re + a.im * u.im - (u.re ^ 2 + u.im ^ 2)) * cross u a' := by
    simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring
  have hD1 : u.re * a'.re + u.im * a'.im - (u.re ^ 2 + u.im ^ 2) ≤ 0 := by
    nlinarith [sq_nonneg (u.re - a'.re), sq_nonneg (u.im - a'.im)]
  have hX : (u.re * a'.re + u.im * a'.im - (u.re ^ 2 + u.im ^ 2)) * cross a u ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hD1 h1
  have hY : 0 ≤ (a.re * u.re + a.im * u.im - (u.re ^ 2 + u.im ^ 2)) * cross u a' := by
    nlinarith [mul_nonneg hR h]
  have hD2 : 0 ≤ a.re * u.re + a.im * u.im - (u.re ^ 2 + u.im ^ 2) := (mul_nonneg_iff_of_pos_right h2).1 hY
  have hs : (a.re - u.re) ^ 2 + (a.im - u.im) ^ 2 ≤ 0 := by nlinarith
  have e1 : (a.re - u.re) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (a.im - u.im)]) (sq_nonneg _)
  have e2 : (a.im - u.im) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (a.re - u.re)]) (sq_nonneg _)
  apply Complex.ext
  · exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 e1)
  · exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 e2)

namespace ConvexLoop

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexLoop b M)
include hb

theorem cross_pos (k : ℕ) : 0 < cross (b k) (b (k + 1)) := by
  rw [← orient_zero]; exact hb.inside k

theorem ne_zero (k : ℕ) : b k ≠ 0 := by
  intro h; have := hb.cross_pos k; simp [cross, h] at this

theorem ratio_im_pos (k : ℕ) : 0 < (b (k + 1) / b k).im := by
  have h := hb.cross_pos k
  have hn := Complex.normSq_pos.2 (hb.ne_zero k)
  have : (b (k + 1) / b k).im = cross (b k) (b (k + 1)) / Complex.normSq (b k) := by
    rw [Complex.div_im]; simp only [cross]; field_simp
  rw [this]; exact div_pos h hn

theorem step_mem (k : ℕ) : 0 < arg (b (k + 1) / b k) ∧ arg (b (k + 1) / b k) < π :=
  arg_mem_of_im_pos (hb.ratio_im_pos k)

theorem ang_lt_succ (k : ℕ) : ang b k < ang b (k + 1) := by
  rw [ConvexAround.ang_succ]; linarith [(hb.step_mem k).1]

theorem ang_succ_lt (k : ℕ) : ang b (k + 1) < ang b k + π := by
  rw [ConvexAround.ang_succ]; linarith [(hb.step_mem k).2]

theorem ang_strictMono : StrictMono (ang b) := strictMono_nat_of_lt_succ hb.ang_lt_succ

theorem ang_add_period (k : ℕ) : ang b (k + M) = ang b k + ∑ j ∈ range M, arg (b (j + 1) / b j) := by
  simp only [ang]
  rw [sum_range_add_period (f := fun j => arg (b (j + 1) / b j)) (fun j => by
    simp only [show j + M + 1 = (j + 1) + M by omega, hb.periodic]) k]
  ring

theorem polar_ang (k : ℕ) : b k = (‖b k‖ : ℂ) * cis (ang b k) := by
  induction k with
  | zero => simp only [ang, range_zero, sum_empty, add_zero]; exact polar _
  | succ k ih =>
    have hk := hb.ne_zero k
    have hr := polar (b (k + 1) / b k)
    have hn : ‖b (k + 1)‖ = ‖b k‖ * ‖b (k + 1) / b k‖ := by
      rw [norm_div]; field_simp [norm_ne_zero_iff.2 hk]
    rw [ConvexAround.ang_succ, cis_add, hn]
    calc b (k + 1) = b k * (b (k + 1) / b k) := by field_simp
      _ = ((‖b k‖ : ℂ) * cis (ang b k)) * ((‖b (k + 1) / b k‖ : ℂ) * cis (arg (b (k + 1) / b k))) := by
          rw [← ih, ← hr]
      _ = _ := by push_cast; ring

/-- **The farthest-vertex argument.** If vertex `k₀` is a farthest vertex and is not repeated within a period, the
loop winds once. -/
theorem wind_of_far {k₀ : ℕ} (hfar : ∀ k, ‖b k‖ ≤ ‖b k₀‖) (hone : ∀ i, k₀ < i → i < k₀ + M → b i ≠ b k₀) :
    ∑ k ∈ range M, arg (b (k + 1) / b k) = 2 * π := by
  set W := ∑ k ∈ range M, arg (b (k + 1) / b k) with hW
  have hper : ∀ k, ang b (k + M) = ang b k + W := hb.ang_add_period
  have hWpos : 0 < W := sum_pos (fun k _ => (hb.step_mem k).1) (nonempty_range_iff.2 hb.pos.ne')
  have hcis : cis W = 1 := by
    have e := hb.polar_ang (k₀ + M)
    rw [hb.periodic, hper, cis_add] at e
    have e2 := hb.polar_ang k₀
    have hne : (‖b k₀‖ : ℂ) * cis (ang b k₀) ≠ 0 := by rw [← e2]; exact hb.ne_zero k₀
    have : (‖b k₀‖ : ℂ) * cis (ang b k₀) * cis W = (‖b k₀‖ : ℂ) * cis (ang b k₀) * 1 := by
      rw [mul_one, mul_assoc, ← e]; exact e2
    exact mul_left_cancel₀ hne this
  have hcos : Real.cos W = 1 := by have := congrArg Complex.re hcis; simpa [cis] using this
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff W).1 hcos
  have hm1 : 1 ≤ m := by
    by_contra hc
    have : (m : ℝ) ≤ 0 := by exact_mod_cast (by omega : m ≤ 0)
    nlinarith [Real.pi_pos]
  suffices hm2 : m < 2 by
    have : m = 1 := by omega
    rw [← hm, this]; simp
  by_contra hm2
  push Not at hm2
  have h4 : 4 * π ≤ W := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    nlinarith [Real.pi_pos]
  have hw : ang b k₀ + 2 * π < ang b (k₀ + M - 1 + 1) := by
    rw [show k₀ + M - 1 + 1 = k₀ + M by have := hb.pos; omega, hper]; linarith [Real.pi_pos]
  classical
  have hex : ∃ i, ang b k₀ + 2 * π < ang b (i + 1) := ⟨_, hw⟩
  obtain ⟨i, hi1, hmin⟩ : ∃ i, ang b k₀ + 2 * π < ang b (i + 1) ∧
      ∀ j < i, ¬ ang b k₀ + 2 * π < ang b (j + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hik : k₀ < i := by
    by_contra hc
    push Not at hc
    have := hb.ang_strictMono.monotone (Nat.succ_le_succ hc)
    linarith [hb.ang_succ_lt k₀, Real.pi_pos]
  have hiM : i < k₀ + M := by
    by_contra hc
    exact hmin (k₀ + M - 1) (by have := hb.pos; omega) hw
  have hi0 : ang b i ≤ ang b k₀ + 2 * π := by
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have := hmin i' (by omega)
    push Not at this; exact this
  have hu : b k₀ = (‖b k₀‖ : ℂ) * cis (ang b k₀ + 2 * π) := by rw [cis_add_two_pi]; exact hb.polar_ang k₀
  have hc1 : 0 ≤ cross (b i) (b k₀) := by
    have := cross_polar ‖b i‖ ‖b k₀‖ (ang b i) (ang b k₀ + 2 * π)
    rw [← hb.polar_ang i, ← hu] at this
    rw [this]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hb.ang_succ_lt i]))
  have hc2 : 0 < cross (b k₀) (b (i + 1)) := by
    have := cross_polar ‖b k₀‖ ‖b (i + 1)‖ (ang b k₀ + 2 * π) (ang b (i + 1))
    rw [← hb.polar_ang (i + 1), ← hu] at this
    rw [this]
    exact mul_pos (mul_pos (norm_pos_iff.2 (hb.ne_zero k₀)) (norm_pos_iff.2 (hb.ne_zero (i + 1))))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hb.ang_succ_lt i]))
  exact hone i hik hiM (far_eq (hfar i) (hfar (i + 1)) hc1 hc2 (hb.convex i k₀))

theorem toConvexAround {k₀ : ℕ} (hfar : ∀ k, ‖b k‖ ≤ ‖b k₀‖)
    (hone : ∀ i, k₀ < i → i < k₀ + M → b i ≠ b k₀) : ConvexAround b M :=
  ⟨hb.pos, hb.periodic, hb.inside, hb.convex, hb.wind_of_far hfar hone⟩

end ConvexLoop

/-! ## Sampling -/

open Classical in
/-- The side holding sample `k`: the least `j` with `k < κ (j+1)`. -/
def sideOf (κ : ℕ → ℤ) (k : ℕ) : ℕ := if h : ∃ j, (k : ℤ) < κ (j + 1) then Nat.find h else 0

/-- The parameter of position `k` along side `j`. -/
def tpar (κ : ℕ → ℤ) (j : ℕ) (k : ℤ) : ℝ := ((k - κ j : ℤ) : ℝ) / ((κ (j + 1) - κ j : ℤ) : ℝ)

/-- The point at position `k` on the line of side `j`. -/
def onSide (c : ℕ → ℂ) (κ : ℕ → ℤ) (j : ℕ) (k : ℤ) : ℂ := c j + (tpar κ j k : ℂ) * (c (j + 1) - c j)

/-- The sampled polygon. -/
def sample (c : ℕ → ℂ) (κ : ℕ → ℤ) (k : ℕ) : ℂ := onSide c κ (sideOf κ k) k

/-- The data of §3: `n` corners per period, strictly increasing integer positions with `M` per period, the corners
convex around `0` and distinct within a period. -/
structure SampleData (c : ℕ → ℂ) (κ : ℕ → ℤ) (n M : ℕ) : Prop where
  pos : 0 < n
  mono : ∀ j, κ j < κ (j + 1)
  start : κ 0 ≤ 0
  kper : ∀ j, κ (j + n) = κ j + M
  cper : ∀ j, c (j + n) = c j
  cv : ∀ j i, 0 ≤ orient (c j) (c (j + 1)) (c i)
  inside : ∀ j, 0 < orient (c j) (c (j + 1)) 0
  inj : ∀ j j', j < n → j' < n → c j = c j' → j = j'

theorem orient_seg (a b z : ℂ) (t₁ t₂ : ℝ) :
    orient (a + (t₁ : ℂ) * (b - a)) (a + (t₂ : ℂ) * (b - a)) z = (t₂ - t₁) * orient a b z := by
  simp only [orient, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
  ring

theorem orient_collinear (a b : ℂ) (t₁ t₂ t₃ : ℝ) :
    orient (a + (t₁ : ℂ) * (b - a)) (a + (t₂ : ℂ) * (b - a)) (a + (t₃ : ℂ) * (b - a)) = 0 := by
  simp only [orient, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
  ring

theorem norm_sq_interp (a b : ℂ) (t : ℝ) :
    ‖a + (t : ℂ) * (b - a)‖ ^ 2 = (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - t * (1 - t) * ‖b - a‖ ^ 2 := by
  simp only [sq_norm_eq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
  ring

theorem norm_interp_le {a b : ℂ} {t R : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖a + (t : ℂ) * (b - a)‖ ≤ R := by
  have e : a + (t : ℂ) * (b - a) = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b := by push_cast; ring
  rw [e]
  calc _ ≤ ‖((1 - t : ℝ) : ℂ) * a‖ + ‖(t : ℂ) * b‖ := norm_add_le _ _
    _ = (1 - t) * ‖a‖ + t * ‖b‖ := by
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by linarith), Complex.norm_of_nonneg h0]
    _ ≤ (1 - t) * R + t * R := by gcongr; linarith
    _ = R := by ring

namespace SampleData

variable {c : ℕ → ℂ} {κ : ℕ → ℤ} {n M : ℕ} (hd : SampleData c κ n M)
include hd

theorem strictMono : StrictMono κ := strictMono_nat_of_lt_succ hd.mono

theorem le_add (j : ℕ) : κ 0 + j ≤ κ j := by
  induction j with
  | zero => simp
  | succ j ih => have := hd.mono j; push_cast; omega

theorem Mpos : 0 < M := by
  have h1 := hd.kper 0
  have h2 := hd.strictMono hd.pos
  rw [zero_add] at h1
  omega

theorem kper_mul (j q : ℕ) : κ (j + n * q) = κ j + q * M := by
  induction q with
  | zero => simp
  | succ q ih => rw [show j + n * (q + 1) = (j + n * q) + n by ring, hd.kper, ih]; push_cast; ring

theorem cper_mul (j q : ℕ) : c (j + n * q) = c j := by
  induction q with
  | zero => simp
  | succ q ih => rw [show j + n * (q + 1) = (j + n * q) + n by ring, hd.cper, ih]

theorem c_mod (j : ℕ) : c j = c (j % n) := by
  conv_lhs => rw [← Nat.mod_add_div j n]
  exact hd.cper_mul _ _

theorem delta_pos (j : ℕ) : (0 : ℝ) < ((κ (j + 1) - κ j : ℤ) : ℝ) := by
  exact_mod_cast sub_pos.2 (hd.mono j)

theorem sideOf_spec (k : ℕ) : κ (sideOf κ k) ≤ k ∧ (k : ℤ) < κ (sideOf κ k + 1) := by
  have h : ∃ j, (k : ℤ) < κ (j + 1) := by
    refine ⟨k + (-κ 0).toNat, ?_⟩
    have h1 := hd.le_add (k + (-κ 0).toNat + 1)
    have h2 := Int.self_le_toNat (-κ 0)
    push_cast at h1
    linarith
  classical
  unfold sideOf
  rw [dif_pos h]
  refine ⟨?_, Nat.find_spec h⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
  · rw [h0]; have := hd.start; omega
  · have := Nat.find_min h (Nat.sub_lt h0 one_pos)
    rw [show Nat.find h - 1 + 1 = Nat.find h by omega] at this
    push Not at this; exact this

theorem side_unique {j k : ℕ} (h1 : κ j ≤ k) (h2 : (k : ℤ) < κ (j + 1)) : sideOf κ k = j := by
  obtain ⟨s1, s2⟩ := hd.sideOf_spec k
  have a := hd.strictMono.lt_iff_lt.1 (lt_of_le_of_lt h1 s2)
  have b := hd.strictMono.lt_iff_lt.1 (lt_of_le_of_lt s1 h2)
  omega

theorem tpar_mem {j : ℕ} {k : ℤ} (h1 : κ j ≤ k) (h2 : k < κ (j + 1)) : 0 ≤ tpar κ j k ∧ tpar κ j k < 1 := by
  have hΔ := hd.delta_pos j
  refine ⟨div_nonneg (by exact_mod_cast sub_nonneg.2 h1) hΔ.le, (div_lt_one hΔ).2 ?_⟩
  exact_mod_cast (by omega : k - κ j < κ (j + 1) - κ j)

theorem tpar_pos {j : ℕ} {k : ℤ} (h1 : κ j < k) : 0 < tpar κ j k :=
  div_pos (by exact_mod_cast sub_pos.2 h1) (hd.delta_pos j)

theorem sample_eq (j k : ℕ) (h1 : κ j ≤ k) (h2 : (k : ℤ) ≤ κ (j + 1)) : sample c κ k = onSide c κ j k := by
  rcases lt_or_eq_of_le h2 with h | h
  · rw [sample, hd.side_unique h1 h]
  · rw [sample, hd.side_unique (j := j + 1) (le_of_eq h.symm) (by rw [h]; exact hd.mono _)]
    have hΔ := (hd.delta_pos j).ne'
    simp only [onSide, tpar, h, sub_self, Int.cast_zero, zero_div, Complex.ofReal_zero, zero_mul, add_zero,
      div_self hΔ, Complex.ofReal_one, one_mul, add_sub_cancel]

theorem sample_corner (j : ℕ) (h : 0 ≤ κ j) : sample c κ (κ j).toNat = c j := by
  rw [hd.sample_eq j _ (by rw [Int.toNat_of_nonneg h]) (by rw [Int.toNat_of_nonneg h]; exact (hd.mono j).le)]
  simp [onSide, tpar, Int.toNat_of_nonneg h]

theorem sideOf_add (k : ℕ) : sideOf κ (k + M) = sideOf κ k + n := by
  obtain ⟨s1, s2⟩ := hd.sideOf_spec k
  apply hd.side_unique
  · rw [hd.kper]; push_cast; omega
  · rw [show sideOf κ k + n + 1 = (sideOf κ k + 1) + n by omega, hd.kper]; push_cast; omega

theorem sample_periodic (k : ℕ) : sample c κ (k + M) = sample c κ k := by
  rw [sample, hd.sideOf_add, sample]
  set s := sideOf κ k
  simp only [onSide, tpar]
  rw [show s + n + 1 = (s + 1) + n by omega, hd.cper, hd.cper, hd.kper, hd.kper]
  have e1 : ((k + M : ℕ) : ℤ) - (κ s + M) = (k : ℤ) - κ s := by push_cast; ring
  have e2 : κ (s + 1) + M - (κ s + M) = κ (s + 1) - κ s := by ring
  rw [e1, e2]

omit hd in
theorem sample_def (k : ℕ) :
    sample c κ k = c (sideOf κ k) + (tpar κ (sideOf κ k) k : ℂ) * (c (sideOf κ k + 1) - c (sideOf κ k)) := rfl

/-- Consecutive samples lie on one side, a fixed positive multiple of it. -/
theorem step (k : ℕ) : ∃ j, sample c κ (k + 1) - sample c κ k =
    ((1 / ((κ (j + 1) - κ j : ℤ) : ℝ) : ℝ) : ℂ) * (c (j + 1) - c j) ∧
    ∀ z, orient (sample c κ k) (sample c κ (k + 1)) z = 1 / ((κ (j + 1) - κ j : ℤ) : ℝ) * orient (c j) (c (j + 1)) z := by
  obtain ⟨s1, s2⟩ := hd.sideOf_spec k
  set j := sideOf κ k
  have e : sample c κ (k + 1) = onSide c κ j ((k + 1 : ℕ) : ℤ) :=
    hd.sample_eq j (k + 1) (by push_cast; omega) (by push_cast; omega)
  have ht : tpar κ j ((k + 1 : ℕ) : ℤ) - tpar κ j k = 1 / ((κ (j + 1) - κ j : ℤ) : ℝ) := by
    simp only [tpar]; rw [div_sub_div_same]; congr 1; push_cast; ring
  refine ⟨j, ?_, fun z => ?_⟩
  · rw [e, sample, onSide, onSide, ← ht, Complex.ofReal_sub]; ring
  · rw [e, sample, onSide, onSide, orient_seg, ht]

theorem convexLoop : ConvexLoop (sample c κ) M where
  pos := hd.Mpos
  periodic := hd.sample_periodic
  inside k := by
    obtain ⟨j, -, h⟩ := hd.step k
    rw [h]; exact mul_pos (one_div_pos.2 (hd.delta_pos j)) (hd.inside j)
  convex k i := by
    obtain ⟨j, -, h⟩ := hd.step k
    rw [h]
    refine mul_nonneg (one_div_pos.2 (hd.delta_pos j)).le ?_
    obtain ⟨s1, s2⟩ := hd.sideOf_spec i
    obtain ⟨t0, t1⟩ := hd.tpar_mem s1 s2
    rw [sample_def, orient_affine]
    exact add_nonneg (mul_nonneg (by linarith) (hd.cv _ _)) (mul_nonneg t0 (hd.cv _ _))

theorem norm_le {R : ℝ} (hR : ∀ j, ‖c j‖ ≤ R) (k : ℕ) : ‖sample c κ k‖ ≤ R := by
  obtain ⟨s1, s2⟩ := hd.sideOf_spec k
  obtain ⟨t0, t1⟩ := hd.tpar_mem s1 s2
  rw [sample_def]; exact norm_interp_le t0 t1.le (hR _) (hR _)

theorem wind : ∑ k ∈ range M, arg (sample c κ (k + 1) / sample c κ k) = 2 * π := by
  obtain ⟨j₀, -, hmax⟩ := exists_max_image (range n) (fun j => ‖c j‖) (nonempty_range_iff.2 hd.pos.ne')
  have hR : ∀ j, ‖c j‖ ≤ ‖c j₀‖ := fun j => by
    rw [hd.c_mod j]; exact hmax _ (mem_range.2 (Nat.mod_lt _ hd.pos))
  set N := (-κ j₀).toNat
  set js := j₀ + n * N
  have hks : 0 ≤ κ js := by
    have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hd.Mpos
    have h1 : (N : ℤ) * 1 ≤ N * M := mul_le_mul_of_nonneg_left hM1 (by positivity)
    have h2 := Int.self_le_toNat (-κ j₀)
    rw [hd.kper_mul]; linarith
  have hcs : c js = c j₀ := hd.cper_mul _ _
  set k₀ := (κ js).toNat
  have hk₀ : (k₀ : ℤ) = κ js := Int.toNat_of_nonneg hks
  have hb₀ : sample c κ k₀ = c j₀ := by rw [hd.sample_corner js hks, hcs]
  refine hd.convexLoop.wind_of_far (k₀ := k₀) (fun k => by rw [hb₀]; exact hd.norm_le hR k) ?_
  intro i h1 h2 heq
  rw [hb₀] at heq
  obtain ⟨s1, s2⟩ := hd.sideOf_spec i
  set j := sideOf κ i
  rcases lt_or_eq_of_le s1 with hlt | hk
  · -- `i` inside its side: strictly nearer than the farthest corner
    obtain ⟨-, t1⟩ := hd.tpar_mem s1 s2
    have t0 := hd.tpar_pos hlt
    have hne : c (j + 1) - c j ≠ 0 := by
      intro h0
      have := hd.inside j
      rw [show c (j + 1) = c j by linear_combination h0] at this
      simp [orient] at this
    have hpos : 0 < ‖c (j + 1) - c j‖ ^ 2 := by positivity
    have hsq := norm_sq_interp (c j) (c (j + 1)) (tpar κ j i)
    rw [← sample_def, heq] at hsq
    have hA := pow_le_pow_left₀ (norm_nonneg _) (hR j) 2
    have hB := pow_le_pow_left₀ (norm_nonneg _) (hR (j + 1)) 2
    nlinarith [mul_pos t0 (sub_pos.2 t1), mul_pos (mul_pos t0 (sub_pos.2 t1)) hpos]
  · -- `i` a corner position `κ j` with `js < j < js + n`
    have hcj : sample c κ i = c j := by
      have := hd.sample_corner j (by rw [hk]; positivity)
      rwa [show (κ j).toNat = i by omega] at this
    have hlo : js < j := hd.strictMono.lt_iff_lt.1 (by omega)
    have hhi : j < js + n := hd.strictMono.lt_iff_lt.1 (by rw [hd.kper]; omega)
    have hmod := hd.inj (j % n) (js % n) (Nat.mod_lt _ hd.pos) (Nat.mod_lt _ hd.pos)
      (by rw [← hd.c_mod, ← hd.c_mod, ← hcj, heq, hcs])
    have hdvd := (Nat.modEq_iff_dvd' hlo.le).1 hmod.symm
    have := Nat.le_of_dvd (by omega) hdvd
    omega

theorem convexAround : ConvexAround (sample c κ) M :=
  ⟨hd.Mpos, hd.sample_periodic, hd.convexLoop.inside, hd.convexLoop.convex, hd.wind⟩

theorem step_len {δ : ℝ} (h : ∀ j, ‖c (j + 1) - c j‖ = ((κ (j + 1) - κ j : ℤ) : ℝ) * δ) (k : ℕ) :
    ‖sample c κ (k + 1) - sample c κ k‖ = δ := by
  obtain ⟨j, e, -⟩ := hd.step k
  have hΔ := hd.delta_pos j
  rw [e, norm_mul, Complex.norm_of_nonneg (one_div_pos.2 hΔ).le, h]
  field_simp

theorem isCorner_sample {k : ℕ} (h : IsCorner (sample c κ) M k) : ∃ j, sample c κ k = c j := by
  have hM := hd.Mpos
  unfold IsCorner at h
  rw [← hd.sample_periodic k, show k + 1 = (k + 1) + 0 by rfl, ← hd.sample_periodic (k + 1),
    show k + 1 + M = k + M + 1 by omega] at h
  rw [← hd.sample_periodic k]
  obtain ⟨s1, s2⟩ := hd.sideOf_spec (k + M)
  set j := sideOf κ (k + M)
  rcases lt_or_eq_of_le s1 with hlt | hk
  · exfalso
    rw [hd.sample_eq j (k + M - 1) (by omega) (by omega), hd.sample_eq j (k + M) s1 s2.le,
      hd.sample_eq j (k + M + 1) (by push_cast; omega) (by push_cast; omega)] at h
    simp only [onSide, orient_collinear] at h
    exact lt_irrefl _ h
  · refine ⟨j, ?_⟩
    have := hd.sample_corner j (by rw [hk]; positivity)
    rwa [show (κ j).toNat = k + M by omega] at this

end SampleData

end

end IdealPrime
