import IdealPrime.FanCycle

/-!
# The faces of `T`: lambdas, corners, the zero sum, the anchor arithmetic

`notes/g1-specs/2026-11-05-idealprime-faces.md` (nw2720 §§3, 5). A face `t` of `T` has integer lambda lengths
`tlam R t i > 0`; its corner at `(rot3^[i] t).1` is the opposite lambda over the two adjacent ones, so its corners sum
to `σ = (a² + b² + c²)/(abc) = 3 + defect/(abc)`. The corners at a vertex add to its degree (`R.cusp`), and the
degrees of `N` and of `T` both total `6V − 12 = 3|T|`, so `Σ_T (σ − 3) = 0` (`sum_sigma`): some face has positive
defect or all are Markov. A face of nonnegative defect outside 111, 112, 125 has a corner `≥ 13/5` (`long_corner`),
and a nonunit one with corners `< 107/36` has least side 2 or 3 and corner `≥ 29/10` (`nonunit_corner`).
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests Finset

variable {N : Net}

/-! ## Arithmetic -/

/-- The Markov defect. -/
def defect (a b c : ℤ) : ℤ := a ^ 2 + b ^ 2 + c ^ 2 - 3 * a * b * c

/-- The face class 111, 112, 125, in any order (`small_iff`). -/
def Small (a b c : ℤ) : Prop := 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c ≤ 8 ∧ defect a b c = 0

theorem defect_swap (a b c : ℤ) : defect b a c = defect a b c := by simp only [defect]; ring
theorem defect_rot (a b c : ℤ) : defect b c a = defect a b c := by simp only [defect]; ring

theorem small_swap {a b c : ℤ} : Small b a c ↔ Small a b c := by
  simp only [Small, defect_swap]; constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> exact ⟨h2, h1, h3, by omega, h5⟩

theorem small_rot {a b c : ℤ} : Small b c a ↔ Small a b c := by
  simp only [Small, defect_rot]; constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩
  · exact ⟨h3, h1, h2, by omega, h5⟩
  · exact ⟨h2, h3, h1, by omega, h5⟩

/-- A monic quadratic negative at `b` and nonpositive at `m` is negative on `[b, m)`. -/
theorem quad_neg {p r b c m : ℚ} (hb : b ^ 2 + p * b + r < 0) (hm : m ^ 2 + p * m + r ≤ 0) (hbc : b ≤ c)
    (hcm : c < m) : c ^ 2 + p * c + r < 0 := by
  have key : (m - b) * (c ^ 2 + p * c + r) =
      (m - c) * (b ^ 2 + p * b + r) + (c - b) * (m ^ 2 + p * m + r) - (m - b) * (c - b) * (m - c) := by ring
  have h1 : (m - c) * (b ^ 2 + p * b + r) < 0 := mul_neg_of_pos_of_neg (by linarith) hb
  have h2 : (c - b) * (m ^ 2 + p * m + r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hm
  have h3 : 0 ≤ (m - b) * (c - b) * (m - c) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have : (m - b) * (c ^ 2 + p * c + r) < 0 := by linarith
  exact neg_of_mul_neg_right this (by linarith)

/-- With `f z = z² − 3ab z + a² + b²`: `f c ≥ 0`, `f b < 0`, `b ≤ c` and `f m ≤ 0` give `m ≤ c`. -/
theorem le_of_quad {a b c : ℤ} (hd : 0 ≤ defect a b c) (hb : defect a b b < 0) (hbc : b ≤ c) {m : ℚ}
    (hm : m ^ 2 + (-3 * a * b) * m + (a ^ 2 + b ^ 2) ≤ 0) : m ≤ c := by
  by_contra h
  push Not at h
  have hb' : (b : ℚ) ^ 2 + (-3 * a * b) * b + (a ^ 2 + b ^ 2) < 0 := by
    have : ((defect a b b : ℤ) : ℚ) < 0 := by exact_mod_cast hb
    simp only [defect] at this; push_cast at this; linarith
  have := quad_neg hb' hm (by exact_mod_cast hbc) h
  have hd' : (0 : ℚ) ≤ ((defect a b c : ℤ) : ℚ) := by exact_mod_cast hd
  simp only [defect] at hd'; push_cast at hd'
  linarith

theorem defect_bb_neg {a b : ℤ} (ha : 2 ≤ a) (hab : a ≤ b) : defect a b b < 0 := by
  simp only [defect]; nlinarith [mul_le_mul hab hab (by omega) (by omega)]

/-- **The long corner**: a face of nonnegative defect outside 111, 112, 125 has corner `c/(ab) ≥ 13/5`. -/
theorem long_corner {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hd : 0 ≤ defect a b c)
    (hs : ¬ Small a b c) : 13 * a * b ≤ 5 * c := by
  rcases (show a = 1 ∨ 2 ≤ a by omega) with rfl | ha2
  · rcases (show b ≤ 4 ∨ 5 ≤ b by omega) with hb4 | hb5
    · by_contra h
      have hc : c ≤ 10 := by omega
      have hb1 : 1 ≤ b := hab
      interval_cases b <;> interval_cases c <;> simp_all [defect, Small]
    · have hb : defect 1 b b < 0 := by simp only [defect]; nlinarith
      have := le_of_quad hd hb hbc (m := 13 * 1 * b / 5) (by
        have : (25 : ℚ) ≤ b ^ 2 := by have : (5 : ℚ) ≤ b := by exact_mod_cast hb5
                                      nlinarith
        push_cast; nlinarith)
      have : (13 * 1 * b : ℚ) ≤ 5 * c := by linarith
      exact_mod_cast this
  · have hb := defect_bb_neg ha2 hab
    have := le_of_quad hd hb hbc (m := 13 * a * b / 5) (by
      have h2 : (2 : ℚ) ≤ a := by exact_mod_cast ha2
      have h3 : (a : ℚ) ≤ b := by exact_mod_cast hab
      have h4 : (4 : ℚ) * b ^ 2 ≤ a ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      nlinarith)
    have : (13 * a * b : ℚ) ≤ 5 * c := by linarith
    exact_mod_cast this

/-- **Nonunit faces** (nw2720 §3): nonnegative defect, least side `≥ 2` and corner `< 107/36` force least side 2 or 3
and corner `≥ 29/10`. -/
theorem nonunit_corner {a b c : ℤ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hd : 0 ≤ defect a b c)
    (hlt : 36 * c < 107 * a * b) : (a = 2 ∨ a = 3) ∧ 29 * a * b ≤ 10 * c := by
  have hb := defect_bb_neg ha hab
  have hA : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hAB : (a : ℚ) ≤ b := by exact_mod_cast hab
  have hlt' : (36 * c : ℚ) < 107 * a * b := by exact_mod_cast hlt
  -- a value `m` with `f m ≤ 0` and `36 m ≥ 107 ab` contradicts `hlt`
  have no107 : ¬ ((107 * a * b / 36 : ℚ) ^ 2 + (-3 * a * b) * (107 * a * b / 36) + (a ^ 2 + b ^ 2) ≤ 0) := by
    intro hm
    have := le_of_quad hd hb hbc hm
    linarith
  -- the small cases: `c ≤ k b − 1` with `f(k b − 1) < 0`
  have hc_lt : c < 3 * a * b := by nlinarith
  refine ⟨?_, ?_⟩
  · by_contra h4
    have ha4 : 4 ≤ a := by omega
    rcases (show 5 ≤ a ∨ a = 4 by omega) with ha5 | rfl
    · apply no107
      have h5 : (5 : ℚ) ≤ a := by exact_mod_cast ha5
      have : (25 : ℚ) * b ^ 2 ≤ a ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      nlinarith
    · rcases (show 8 ≤ b ∨ b ≤ 7 by omega) with hb8 | hb7
      · apply no107
        have h8 : (8 : ℚ) ≤ b := by exact_mod_cast hb8
        push_cast; nlinarith
      · have hc : c ≤ 12 * b - 1 := by omega
        have hm := le_of_quad hd hb hbc (m := ((12 * b - 1 : ℤ) : ℚ)) (by
          have : defect 4 b (12 * b - 1) < 0 := by
            interval_cases b <;> simp [defect]
          simp only [defect] at this
          have : ((4 ^ 2 + b ^ 2 + (12 * b - 1) ^ 2 - 3 * 4 * b * (12 * b - 1) : ℤ) : ℚ) < 0 := by exact_mod_cast this
          push_cast at this ⊢; nlinarith)
        have : 12 * b - 1 ≤ c := by exact_mod_cast hm
        have hc' : c = 12 * b - 1 := by omega
        subst hc'
        interval_cases b <;> simp [defect] at hd
  · rcases (show a = 2 ∨ 3 ≤ a by omega) with rfl | ha3
    · rcases (show 5 ≤ b ∨ b ≤ 4 by omega) with hb5 | hb4
      · have := le_of_quad hd hb hbc (m := 29 * 2 * b / 10) (by
          have h5 : (5 : ℚ) ≤ b := by exact_mod_cast hb5
          push_cast; nlinarith)
        have : (29 * 2 * b : ℚ) ≤ 10 * c := by linarith
        exact_mod_cast this
      · have hc : c ≤ 6 * b - 1 := by omega
        have hm := le_of_quad hd hb hbc (m := ((6 * b - 1 : ℤ) : ℚ)) (by
          have : defect 2 b (6 * b - 1) < 0 := by
            interval_cases b <;> simp [defect]
          simp only [defect] at this
          have : ((2 ^ 2 + b ^ 2 + (6 * b - 1) ^ 2 - 3 * 2 * b * (6 * b - 1) : ℤ) : ℚ) < 0 := by exact_mod_cast this
          push_cast at this ⊢; nlinarith)
        have : 6 * b - 1 ≤ c := by exact_mod_cast hm
        have hc' : c = 6 * b - 1 := by omega
        subst hc'
        interval_cases b <;> simp [defect] at hd
    · have := le_of_quad hd hb hbc (m := 29 * a * b / 10) (by
        have h3 : (3 : ℚ) ≤ a := by exact_mod_cast ha3
        have : (9 : ℚ) * b ^ 2 ≤ a ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
        nlinarith)
      have : (29 * a * b : ℚ) ≤ 10 * c := by linarith
      exact_mod_cast this

/-- Nonnegative defect in terms of the corner `h = c/(ab)` (nw2720 §§3–4): `h(3 − h) ≤ 1/a² + 1/b²`. -/
theorem defect_nonneg_iff {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ defect a b c ↔
      (c / (a * b) : ℚ) * (3 - c / (a * b)) ≤ 1 / (a : ℚ) ^ 2 + 1 / (b : ℚ) ^ 2 := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have e : (1 / (a : ℚ) ^ 2 + 1 / (b : ℚ) ^ 2) - (c / (a * b) : ℚ) * (3 - c / (a * b)) =
      ((defect a b c : ℤ) : ℚ) / ((a : ℚ) ^ 2 * b ^ 2) := by
    simp only [defect]; push_cast; field_simp; ring
  have hp : (0 : ℚ) < (a : ℚ) ^ 2 * b ^ 2 := by positivity
  conv_rhs => rw [← sub_nonneg, e, div_nonneg_iff]
  constructor
  · intro h; exact Or.inl ⟨by exact_mod_cast h, hp.le⟩
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact_mod_cast h
    · exact absurd h (not_le.2 hp)

set_option maxHeartbeats 1000000 in
/-- `Small` is exactly the permutations of 111, 112, 125. -/
theorem small_iff {a b c : ℤ} : Small a b c ↔ (a, b, c) ∈ ([(1, 1, 1), (1, 1, 2), (1, 2, 1), (2, 1, 1), (1, 2, 5),
    (1, 5, 2), (2, 1, 5), (2, 5, 1), (5, 1, 2), (5, 2, 1)] : List (ℤ × ℤ × ℤ)) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have : a ≤ 6 := by omega
    have : b ≤ 6 := by omega
    have : c ≤ 6 := by omega
    simp only [defect] at h5
    interval_cases a <;> interval_cases b <;> interval_cases c <;> first | omega | (norm_num at h5; done) | decide
  · intro h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      norm_num [Small, defect]

/-- `long_corner` for the two sides at the corner in either order. -/
theorem long_corner' {A B C : ℤ} (hA : 0 < A) (hB : 0 < B) (hAC : A ≤ C) (hBC : B ≤ C) (hd : 0 ≤ defect A B C)
    (hs : ¬ Small A B C) : 13 * A * B ≤ 5 * C := by
  rcases le_total A B with h | h
  · exact long_corner hA h hBC hd hs
  · have := long_corner hB h hAC (by rwa [defect_swap]) (by rwa [small_swap])
    linarith

/-- `nonunit_corner` for the two sides at the corner in either order. -/
theorem nonunit_corner' {A B C : ℤ} (hA : 2 ≤ A) (hB : 2 ≤ B) (hAC : A ≤ C) (hBC : B ≤ C) (hd : 0 ≤ defect A B C)
    (hlt : 36 * C < 107 * A * B) : (min A B = 2 ∨ min A B = 3) ∧ 29 * A * B ≤ 10 * C := by
  rcases le_total A B with h | h
  · rw [min_eq_left h]; exact nonunit_corner hA h hBC hd hlt
  · rw [min_eq_right h]
    have := nonunit_corner hB h hAC (by rwa [defect_swap]) (by linarith)
    exact ⟨this.1, by linarith [this.2]⟩

/-! ## Faces -/

/-- The lambda length of side `i` of `t`: from `(rot3^[i] t).1` to `(rot3^[i] t).2.1` (`R.lambda`). -/
def tlam (R : RivinWitness N) (t : Fin N.V × Fin N.V × Fin N.V) (i : ℕ) : ℤ :=
  det2 (rot3^[i] (R.lift t)).1 (rot3^[i] (R.lift t)).2.1

/-- The face `t` is in the class 111, 112, 125. -/
def SmallT (R : RivinWitness N) (t : Fin N.V × Fin N.V × Fin N.V) : Prop := Small (tlam R t 0) (tlam R t 1) (tlam R t 2)

/-- The defect of `t`. -/
def defectT (R : RivinWitness N) (t : Fin N.V × Fin N.V × Fin N.V) : ℤ := defect (tlam R t 0) (tlam R t 1) (tlam R t 2)

/-- The sum of the three corners of `t`. -/
def sigma (R : RivinWitness N) (t : Fin N.V × Fin N.V × Fin N.V) : ℚ :=
  ∑ i ∈ range 3, cornerLen (rot3^[i] (R.lift t)).1 (rot3^[i] (R.lift t)).2.1 (rot3^[i] (R.lift t)).2.2

variable (R : RivinWitness N)

theorem tlam_add_three (t : Fin N.V × Fin N.V × Fin N.V) (i : ℕ) : tlam R t (i + 3) = tlam R t i := by
  simp only [tlam]; rw [rot3_iter_mod _ (i + 3), rot3_iter_mod _ i, Nat.add_mod_right]

theorem tlam_pos {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) (i : ℕ) : 0 < tlam R t i := by
  obtain ⟨-, -, -, -, -, -, h1, h2, h3⟩ := R.isLift t ht
  simp only [tlam]; rw [rot3_iter_mod]
  have := Nat.mod_lt i (show 0 < 3 by norm_num)
  interval_cases i % 3
  · exact h1
  · exact h2
  · exact h3

theorem neg_mink_tlam {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) (i : ℕ) :
    -mink (R.vec (rot3^[i] t).1) (R.vec (rot3^[i] t).2.1) = ((tlam R t i : ℤ) : ℝ) ^ 2 := R.lambda t ht i

/-- The corner at `(rot3^[i] t).1`: the opposite lambda over the two adjacent ones. -/
theorem corner_eq (t : Fin N.V × Fin N.V × Fin N.V) (i : ℕ) :
    cornerLen (rot3^[i] (R.lift t)).1 (rot3^[i] (R.lift t)).2.1 (rot3^[i] (R.lift t)).2.2 =
      (tlam R t (i + 1) : ℚ) / ((tlam R t i : ℚ) * tlam R t (i + 2)) := by
  simp only [cornerLen, tlam]
  rw [show i + 2 = i + 1 + 1 from rfl]
  simp only [Function.iterate_succ_apply']
  rfl

theorem sigma_sub_three {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) :
    sigma R t - 3 = (defectT R t : ℚ) / ((tlam R t 0 : ℚ) * tlam R t 1 * tlam R t 2) := by
  have h0 := tlam_pos R ht 0
  have h1 := tlam_pos R ht 1
  have h2 := tlam_pos R ht 2
  have e3 : tlam R t 3 = tlam R t 0 := tlam_add_three R t 0
  have e4 : tlam R t 4 = tlam R t 1 := tlam_add_three R t 1
  simp only [sigma, Finset.sum_range_succ, Finset.sum_range_zero, corner_eq, defectT, defect]
  norm_num only [e3, e4]
  have : (0 : ℚ) < tlam R t 0 := by exact_mod_cast h0
  have : (0 : ℚ) < tlam R t 1 := by exact_mod_cast h1
  have : (0 : ℚ) < tlam R t 2 := by exact_mod_cast h2
  push_cast
  field_simp
  ring

/-! ## The zero sum -/

theorem sum_fin_list {V : ℕ} {α : Type*} (l : List α) (g : Fin V → α → ℚ) :
    ∑ v, (l.map (g v)).sum = (l.map fun t => ∑ v, g v t).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- The corners at all vertices are the corners of all faces. -/
theorem sum_cuspLen {V : ℕ} (T : List (Fin V × Fin V × Fin V)) (lift : Fin V × Fin V × Fin V → Z2 × Z2 × Z2) :
    ∑ v, cuspLen T lift v = (T.map fun t => ∑ i ∈ range 3,
      cornerLen (rot3^[i] (lift t)).1 (rot3^[i] (lift t)).2.1 (rot3^[i] (lift t)).2.2).sum := by
  simp only [cuspLen]
  rw [sum_fin_list]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [List.range_succ, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_ite_eq]
  ring

/-- On a sphere triangulation the degrees total `6V − 12`. -/
theorem sum_deg_sphere {M : Net} (hM : M.ClosedOriented) (hE : M.eulerB = true) :
    ∑ v, (M.deg v : ℤ) = 6 * M.V - 12 := by
  have h := sum_six_sub_deg hM hE
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  simp only [nsmul_eq_mul] at h
  linarith

theorem eulerB_of_sphere {M : Net} (h : M.SphereLike) : M.eulerB = true := by
  simp only [Net.SphereLike, Net.sphereLikeB, Bool.and_eq_true] at h
  exact h.2

/-- **The zero sum**: the corner sums of `T`'s faces total `3|T|`. -/
theorem sum_sigma (hN : N.ClosedOriented) (hE : N.eulerB = true) :
    (R.T.map (sigma R)).sum = 3 * R.T.length := by
  have hT := sum_deg_sphere R.closed (eulerB_of_sphere R.sphere)
  have h1 := length_dedges (N := Net.mk N.V R.T)
  have h2 := length_dedges_eq R.closed
  have h3 := sum_deg R.closed
  have hN' := sum_deg_sphere hN hE
  have e : (R.T.map (sigma R)).sum = ∑ v, cuspLen R.T R.lift v := by rw [sum_cuspLen]; rfl
  rw [e]
  simp only [R.cusp]
  have h3' : (∑ v, ((Net.mk N.V R.T).deg v : ℤ)) = 3 * R.T.length := by
    have : (∑ v, (Net.mk N.V R.T).deg v) = 3 * R.T.length := by
      rw [h3, ← h2, h1]
    exact_mod_cast this
  have : (∑ v, (N.deg v : ℤ)) = 3 * R.T.length := by
    rw [hN']; rw [hT] at h3'; simpa using h3'
  exact_mod_cast this

theorem list_eq_zero {α : Type*} (l : List α) (f : α → ℚ) (h0 : ∀ t ∈ l, 0 ≤ f t) (hs : (l.map f).sum = 0) :
    ∀ t ∈ l, f t = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at hs
    have ha := h0 a List.mem_cons_self
    have hl : 0 ≤ (l.map f).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
        exact h0 t (List.mem_cons_of_mem _ ht)
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · linarith
    · exact ih (fun s hs => h0 s (List.mem_cons_of_mem _ hs)) (by linarith) t ht

theorem sum_map_sub {α : Type*} (l : List α) (f : α → ℚ) :
    (l.map fun t => 3 - f t).sum = 3 * l.length - (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

/-- Some face has positive defect, or all are Markov. -/
theorem exists_nonneg (hN : N.ClosedOriented) (hE : N.eulerB = true) :
    (∃ t ∈ R.T, 0 < defectT R t) ∨ ∀ t ∈ R.T, defectT R t = 0 := by
  by_cases h : ∃ t ∈ R.T, 0 < defectT R t
  · exact Or.inl h
  right
  push Not at h
  have hneg : ∀ t ∈ R.T, 0 ≤ 3 - sigma R t := by
    intro t ht
    have e := sigma_sub_three R ht
    have hp : (0 : ℚ) < (tlam R t 0 : ℚ) * tlam R t 1 * tlam R t 2 := by
      have := tlam_pos R ht 0; have := tlam_pos R ht 1; have := tlam_pos R ht 2; positivity
    have : (defectT R t : ℚ) ≤ 0 := by exact_mod_cast h t ht
    have : (defectT R t : ℚ) / ((tlam R t 0 : ℚ) * tlam R t 1 * tlam R t 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hp.le
    linarith
  have hs : (R.T.map fun t => 3 - sigma R t).sum = 0 := by
    rw [sum_map_sub, sum_sigma R hN hE]; ring
  intro t ht
  have e := sigma_sub_three R ht
  have hz := list_eq_zero R.T _ hneg hs t ht
  have hp : (0 : ℚ) < (tlam R t 0 : ℚ) * tlam R t 1 * tlam R t 2 := by
    have := tlam_pos R ht 0; have := tlam_pos R ht 1; have := tlam_pos R ht 2; positivity
  have : (defectT R t : ℚ) / ((tlam R t 0 : ℚ) * tlam R t 1 * tlam R t 2) = 0 := by linarith
  have : (defectT R t : ℚ) = 0 := by
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · exact absurd h hp.ne'
  exact_mod_cast this

/-- **The anchor face.** Unless every face of `T` is 111, 112 or 125, some face of nonnegative defect has its largest
lambda `tlam (i+1)` opposite the corner at `(rot3^[i] t).1`, that corner is `≥ 13/5`, and if both its sides are
nonunit and it is `< 107/36`, its least side is 2 or 3 and it is `≥ 29/10`. -/
theorem exists_anchor (hN : N.ClosedOriented) (hE : N.eulerB = true) (hnot : ¬ ∀ t ∈ R.T, SmallT R t) :
    ∃ t ∈ R.T, ∃ i < 3, 0 ≤ defect (tlam R t i) (tlam R t (i + 2)) (tlam R t (i + 1)) ∧
      tlam R t i ≤ tlam R t (i + 1) ∧ tlam R t (i + 2) ≤ tlam R t (i + 1) ∧
      13 * tlam R t i * tlam R t (i + 2) ≤ 5 * tlam R t (i + 1) ∧
      (2 ≤ tlam R t i → 2 ≤ tlam R t (i + 2) → 36 * tlam R t (i + 1) < 107 * tlam R t i * tlam R t (i + 2) →
        (min (tlam R t i) (tlam R t (i + 2)) = 2 ∨ min (tlam R t i) (tlam R t (i + 2)) = 3) ∧
          29 * tlam R t i * tlam R t (i + 2) ≤ 10 * tlam R t (i + 1)) := by
  obtain ⟨t, ht, hd, hs⟩ : ∃ t ∈ R.T, 0 ≤ defectT R t ∧ ¬ SmallT R t := by
    rcases exists_nonneg R hN hE with ⟨t, ht, hp⟩ | hall
    · exact ⟨t, ht, hp.le, fun h => by have := h.2.2.2.2; simp only [defectT] at hp; omega⟩
    · push Not at hnot
      obtain ⟨t, ht, hs⟩ := hnot
      exact ⟨t, ht, (hall t ht).ge, hs⟩
  have e3 : tlam R t 3 = tlam R t 0 := tlam_add_three R t 0
  have e4 : tlam R t 4 = tlam R t 1 := tlam_add_three R t 1
  have p0 := tlam_pos R ht 0
  have p1 := tlam_pos R ht 1
  have p2 := tlam_pos R ht 2
  simp only [defectT] at hd
  simp only [SmallT] at hs
  -- the corner opposite the largest lambda, `i`, with `(A, B, C) = (tlam i, tlam (i+2), tlam (i+1))`
  have key : ∀ A B C : ℤ, 0 < A → 0 < B → A ≤ C → B ≤ C → 0 ≤ defect A B C → ¬ Small A B C →
      0 ≤ defect A B C ∧ A ≤ C ∧ B ≤ C ∧ 13 * A * B ≤ 5 * C ∧
        (2 ≤ A → 2 ≤ B → 36 * C < 107 * A * B → (min A B = 2 ∨ min A B = 3) ∧ 29 * A * B ≤ 10 * C) :=
    fun A B C hA hB hAC hBC hd hs =>
      ⟨hd, hAC, hBC, long_corner' hA hB hAC hBC hd hs, fun h1 h2 h3 => nonunit_corner' h1 h2 hAC hBC hd h3⟩
  rcases le_total (tlam R t 0) (tlam R t 1) with h01 | h01 <;>
    rcases le_total (tlam R t 1) (tlam R t 2) with h12 | h12 <;>
    rcases le_total (tlam R t 0) (tlam R t 2) with h02 | h02
  all_goals first
    | (refine ⟨t, ht, 0, by norm_num, key _ _ _ p0 p2 (by omega) (by omega) ?_ ?_⟩
       · rwa [show defect (tlam R t 0) (tlam R t 2) (tlam R t 1) = defect (tlam R t 0) (tlam R t 1) (tlam R t 2) by
           simp only [defect]; ring]
       · rwa [show Small (tlam R t 0) (tlam R t 2) (tlam R t 1) ↔ Small (tlam R t 0) (tlam R t 1) (tlam R t 2) by
           rw [← small_rot, small_swap, small_rot]])
    | (refine ⟨t, ht, 1, by norm_num, ?_⟩
       norm_num only [e3]
       refine key _ _ _ p1 p0 (by omega) (by omega) ?_ ?_
       · rwa [show defect (tlam R t 1) (tlam R t 0) (tlam R t 2) = defect (tlam R t 0) (tlam R t 1) (tlam R t 2) by
           simp only [defect]; ring]
       · rwa [small_swap])
    | (refine ⟨t, ht, 2, by norm_num, ?_⟩
       norm_num only [e3, e4]
       refine key _ _ _ p2 p1 (by omega) (by omega) ?_ ?_
       · rwa [show defect (tlam R t 2) (tlam R t 1) (tlam R t 0) = defect (tlam R t 0) (tlam R t 1) (tlam R t 2) by
           simp only [defect]; ring]
       · rwa [show Small (tlam R t 2) (tlam R t 1) (tlam R t 0) ↔ Small (tlam R t 0) (tlam R t 1) (tlam R t 2) by
           rw [small_swap, small_rot]])

end IdealPrime
