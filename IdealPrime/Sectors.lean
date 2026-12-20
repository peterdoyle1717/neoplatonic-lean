import IdealPrime.Markov

/-!
# Unit sectors

Second proof, package S: the all-Markov unit-sector classification (nw2880 Theorem X). Around a vertex, read the
positions `p i` of its `T`-neighbours on the canonical horocycle, their labels `k i = λ(x, ·)`, and the far labels
`c i` of the faces between them. Then `p i · k i` is an integer, an integer position is a unit neighbour, and the drop
across face `i` is `c i / (k i k (i+1))`. Every face is Markov with a unit edge.

From a unit neighbour the first corner is `≤ 1/2` or in `[5/2, 3)` (`unit_corner`); between two nonunit neighbours the
far side is a unit and no integer mark is crossed (`no_cross`). So the nonunit neighbours of a sector lie in one open
unit interval, and the sector has length `1`, `2`, `3` or `5` (`sector_len`); length five is two faces `(1,2,5)`
through a neighbour of label two (`sector_five`).
-/

namespace IdealPrime

namespace Ladder

/-- The smaller root: a Markov pair `1 + a² + b² = 3ab` with `a < b` has `2a ≤ b`. -/
theorem two_mul_le {a b : ℤ} (ha : 1 ≤ a) (hab : a < b) (h : 1 + a ^ 2 + b ^ 2 = 3 * a * b) : 2 * a ≤ b := by
  by_contra hlt
  push Not at hlt
  nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 hlt)]

/-- **The corner at a unit edge**: for a Markov face `(1, c, k)` with `k ≥ 2`, `c/k ≤ 1/2` or `5/2 ≤ c/k < 3`. -/
theorem unit_corner {c k : ℤ} (hc : 1 ≤ c) (hk : 2 ≤ k) (h : 1 + c ^ 2 + k ^ 2 = 3 * c * k) :
    2 * c ≤ k ∨ (5 * k ≤ 2 * c ∧ c < 3 * k) := by
  rcases lt_trichotomy c k with hlt | heq | hgt
  · exact Or.inl (two_mul_le hc hlt h)
  · subst heq; nlinarith
  · right
    have e : c * (3 * k - c) = k ^ 2 + 1 := by linear_combination (-1 : ℤ) * h
    have hc' : 1 ≤ 3 * k - c := by
      by_contra hn
      push Not at hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ c by linarith) (show 3 * k - c ≤ 0 by linarith)]
    have h' : 1 + (3 * k - c) ^ 2 + k ^ 2 = 3 * (3 * k - c) * k := by linear_combination h
    have hlt' : 3 * k - c < k := by
      by_contra hn
      push Not at hn
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ c - k by linarith) (show (0 : ℤ) ≤ 2 * k - c by linarith)]
    have := two_mul_le hc' hlt' h'
    constructor <;> linarith

/-- A Markov face `(1, c, 1)` has `c = 1` or `c = 2`. -/
theorem unit_unit {c : ℤ} (hc : 1 ≤ c) (h : 1 + c ^ 2 + 1 = 3 * c) : c = 1 ∨ c = 2 := by
  have : (c - 1) * (c - 2) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with e | e
  · left; linarith
  · right; linarith

/-- The corner `5/2` exactly: `(1, c, k)` Markov with `2c = 5k` is `(1, 5, 2)`. -/
theorem five_halves {c k : ℤ} (hk : 1 ≤ k) (h : 1 + c ^ 2 + k ^ 2 = 3 * c * k) (h5 : 2 * c = 5 * k) :
    k = 2 ∧ c = 5 := by
  have hk2 : k ^ 2 = 4 := by nlinarith
  have : k = 2 := by nlinarith
  subst this
  constructor <;> linarith

section Abstract

/-! The hypotheses of the classification at one vertex: labels `k`, far labels `c`, positions `p`. -/

variable {k c : ℕ → ℤ} {p : ℕ → ℝ} (hk : ∀ i, 1 ≤ k i) (hc : ∀ i, 1 ≤ c i)
  (hd : ∀ i, p (i + 1) - p i = c i / ((k i : ℝ) * k (i + 1)))
  (hn : ∀ i, ∃ n : ℤ, p i * k i = n) (hu : ∀ i, ∀ n : ℤ, p i = n → k i = 1)
  (hm : ∀ i, k i ^ 2 + c i ^ 2 + k (i + 1) ^ 2 = 3 * k i * c i * k (i + 1))
  (hone : ∀ i, k i = 1 ∨ c i = 1 ∨ k (i + 1) = 1)

include hk hc hd in
theorem drop_pos (i : ℕ) : 0 < p (i + 1) - p i := by
  rw [hd i]
  have := hk i; have := hk (i + 1); have := hc i
  have : (0 : ℝ) < c i := by exact_mod_cast (show 0 < c i by omega)
  have : (0 : ℝ) < k i := by exact_mod_cast (show 0 < k i by omega)
  have : (0 : ℝ) < k (i + 1) := by exact_mod_cast (show 0 < k (i + 1) by omega)
  positivity

include hk hc hd in
theorem p_strictMono : StrictMono p :=
  strictMono_nat_of_lt_succ fun i => by linarith [drop_pos hk hc hd i]

include hn in
theorem unit_int {i : ℕ} (h : k i = 1) : ∃ n : ℤ, p i = n := by
  obtain ⟨n, hn'⟩ := hn i
  rw [h, Int.cast_one, mul_one] at hn'
  exact ⟨n, hn'⟩

include hu in
theorem not_int {i : ℕ} (h : 2 ≤ k i) (n : ℤ) : p i ≠ n := fun e => by have := hu i n e; omega

include hn in
/-- An integer above `p i` is at least `1 / k i` above it. -/
theorem gap_above {i : ℕ} (hki : 1 ≤ k i) {m : ℤ} (h : p i < m) : 1 ≤ ((m : ℝ) - p i) * k i := by
  obtain ⟨n, hn'⟩ := hn i
  have hK : (0 : ℝ) < k i := by exact_mod_cast (show 0 < k i by omega)
  have h1 : (n : ℝ) < m * k i := by rw [← hn']; exact mul_lt_mul_of_pos_right h hK
  have h2 : n < m * k i := by exact_mod_cast h1
  have h3 : ((n + 1 : ℤ) : ℝ) ≤ ((m * k i : ℤ) : ℝ) := by exact_mod_cast (show n + 1 ≤ m * k i by omega)
  push_cast at h3
  nlinarith

include hn in
/-- An integer below `p i` is at least `1 / k i` below it. -/
theorem gap_below {i : ℕ} (hki : 1 ≤ k i) {m : ℤ} (h : (m : ℝ) < p i) : 1 ≤ (p i - m) * k i := by
  obtain ⟨n, hn'⟩ := hn i
  have hK : (0 : ℝ) < k i := by exact_mod_cast (show 0 < k i by omega)
  have h1 : (m * k i : ℝ) < n := by rw [← hn']; exact mul_lt_mul_of_pos_right h hK
  have h2 : m * k i < n := by exact_mod_cast h1
  have h3 : ((m * k i + 1 : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := by exact_mod_cast (show m * k i + 1 ≤ n by omega)
  push_cast at h3
  nlinarith

include hd hn in
/-- **No mark between two nonunit neighbours** (nw2880, mark crossing): their far side is a unit. -/
theorem no_cross {i : ℕ} (h1 : 2 ≤ k i) (h2 : 2 ≤ k (i + 1)) (hc1 : c i = 1) (m : ℤ) :
    ¬ (p i < m ∧ (m : ℝ) < p (i + 1)) := by
  rintro ⟨ha, hb⟩
  have g1 := gap_above hn (show 1 ≤ k i by omega) ha
  have g2 := gap_below hn (show 1 ≤ k (i + 1) by omega) hb
  have e := hd i
  rw [hc1, Int.cast_one] at e
  have hK : (2 : ℝ) ≤ k i := by exact_mod_cast h1
  have hK' : (2 : ℝ) ≤ k (i + 1) := by exact_mod_cast h2
  have e' : (p (i + 1) - p i) * (k i * k (i + 1)) = 1 := by rw [e]; field_simp
  nlinarith [mul_le_mul_of_nonneg_right g1 (show (0 : ℝ) ≤ k (i + 1) by linarith),
    mul_le_mul_of_nonneg_right g2 (show (0 : ℝ) ≤ k i by linarith)]

include hk hc hd hn hu hone in
/-- Between two nonunit neighbours the integer part of the position does not change. -/
theorem floor_step {i : ℕ} (h1 : 2 ≤ k i) (h2 : 2 ≤ k (i + 1)) : ⌊p (i + 1)⌋ = ⌊p i⌋ := by
  have hc1 : c i = 1 := by rcases hone i with e | e | e <;> omega
  have hlt := drop_pos hk hc hd i
  apply le_antisymm _ (Int.floor_le_floor (by linarith))
  have hf := Int.floor_le (p (i + 1))
  have hne := not_int hu h2 ⌊p (i + 1)⌋
  have hf' : (⌊p (i + 1)⌋ : ℝ) < p (i + 1) := lt_of_le_of_ne hf (Ne.symm hne)
  have : (⌊p (i + 1)⌋ : ℝ) ≤ p i := by
    by_contra hn'
    push Not at hn'
    exact no_cross hd hn h1 h2 hc1 _ ⟨hn', hf'⟩
  exact Int.le_floor.2 this

include hc hd hm in
/-- The corner leaving a unit neighbour for a nonunit one: `≤ 1/2`, or in `[5/2, 3)`. -/
theorem first_corner {i : ℕ} (h1 : k i = 1) (h2 : 2 ≤ k (i + 1)) :
    p (i + 1) - p i ≤ 1 / 2 ∨ (5 / 2 ≤ p (i + 1) - p i ∧ p (i + 1) - p i < 3) := by
  have e := hm i
  rw [h1] at e
  have hK : (0 : ℝ) < k (i + 1) := by exact_mod_cast (show 0 < k (i + 1) by omega)
  rw [hd i, h1, Int.cast_one, one_mul]
  rcases unit_corner (hc i) h2 (by linear_combination e) with h | ⟨h, h'⟩
  · left
    rw [div_le_iff₀ hK]
    have : (2 * c i : ℝ) ≤ k (i + 1) := by exact_mod_cast h
    linarith
  · right
    constructor
    · rw [le_div_iff₀ hK]; have : (5 * k (i + 1) : ℝ) ≤ 2 * c i := by exact_mod_cast h
      linarith
    · rw [div_lt_iff₀ hK]; have : (c i : ℝ) < 3 * k (i + 1) := by exact_mod_cast h'
      linarith

include hc hd hm in
/-- The corner landing at a unit neighbour from a nonunit one: `≤ 1/2`, or in `[5/2, 3)`. -/
theorem last_corner {i : ℕ} (h1 : 2 ≤ k i) (h2 : k (i + 1) = 1) :
    p (i + 1) - p i ≤ 1 / 2 ∨ (5 / 2 ≤ p (i + 1) - p i ∧ p (i + 1) - p i < 3) := by
  have e := hm i
  rw [h2] at e
  have hK : (0 : ℝ) < k i := by exact_mod_cast (show 0 < k i by omega)
  rw [hd i, h2, Int.cast_one, mul_one]
  rcases unit_corner (hc i) h1 (by linear_combination e) with h | ⟨h, h'⟩
  · left
    rw [div_le_iff₀ hK]
    have : (2 * c i : ℝ) ≤ k i := by exact_mod_cast h
    linarith
  · right
    constructor
    · rw [le_div_iff₀ hK]; have : (5 * k i : ℝ) ≤ 2 * c i := by exact_mod_cast h
      linarith
    · rw [div_lt_iff₀ hK]; have : (c i : ℝ) < 3 * k i := by exact_mod_cast h'
      linarith

include hc hd hm in
/-- A face between two unit neighbours: the corner is `1` (a supplied face) or `2` (a face `(1,1,2)`). -/
theorem unit_step {i : ℕ} (h1 : k i = 1) (h2 : k (i + 1) = 1) :
    (c i = 1 ∧ p (i + 1) - p i = 1) ∨ (c i = 2 ∧ p (i + 1) - p i = 2) := by
  have e := hm i
  rw [h1, h2] at e
  rw [hd i, h1, h2, Int.cast_one, mul_one, div_one]
  rcases unit_unit (hc i) (by linear_combination e) with h | h <;> rw [h] <;> simp

include hk hc hd hn hu hone in
/-- The nonunit neighbours of a sector have one integer part. -/
theorem floor_const {a b : ℕ} (hmid : ∀ i, a ≤ i → i ≤ b → 2 ≤ k i) :
    ∀ i, a ≤ i → i ≤ b → ⌊p i⌋ = ⌊p a⌋ := by
  intro i hai hib
  induction i, hai using Nat.le_induction with
  | base => rfl
  | succ n hn' ih =>
    rw [floor_step hk hc hd hn hu hone (hmid n hn' (by omega)) (hmid (n + 1) (by omega) hib), ih (by omega)]

include hk hc hd hn hu hm hone in
/-- **The sector lengths** (nw2880 Theorem X): between consecutive unit neighbours `j < j'`, either one face of
corner `1` or `2`, or nonunit neighbours with the integer part of their positions `n`, and `n − p j ∈ {0, 2}`,
`p j' − n ∈ {1, 3}`. -/
theorem sector_floor {j j' : ℕ} (hjj : j + 2 ≤ j') (h1 : k j = 1) (h2 : k j' = 1)
    (hmid : ∀ i, j < i → i < j' → 2 ≤ k i) :
    ∃ n : ℤ, (∀ i, j < i → i < j' → ⌊p i⌋ = n) ∧
      ((p (j + 1) - p j ≤ 1 / 2 ∧ (n : ℝ) = p j) ∨ (5 / 2 ≤ p (j + 1) - p j ∧ (n : ℝ) = p j + 2)) ∧
      ((p j' - p (j' - 1) ≤ 1 / 2 ∧ (n : ℝ) = p j' - 1) ∨ (5 / 2 ≤ p j' - p (j' - 1) ∧ (n : ℝ) = p j' - 3)) := by
  obtain ⟨m, hm0⟩ := unit_int hn h1
  obtain ⟨m', hm1⟩ := unit_int hn h2
  have hfc := floor_const hk hc hd hn hu hone (a := j + 1) (b := j' - 1)
    (fun i hi1 hi2 => hmid i (by omega) (by omega))
  refine ⟨⌊p (j + 1)⌋, fun i hi1 hi2 => hfc i (by omega) (by omega), ?_, ?_⟩
  · have hf := first_corner hc hd hm h1 (hmid (j + 1) (by omega) (by omega))
    have hpos := drop_pos hk hc hd j
    rcases hf with hf | ⟨hf, hf'⟩
    · left; refine ⟨hf, ?_⟩
      have : ⌊p (j + 1)⌋ = m := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
      rw [this, hm0]
    · right; refine ⟨hf, ?_⟩
      have : ⌊p (j + 1)⌋ = m + 2 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [this, hm0]; push_cast; ring
  · have e : j' - 1 + 1 = j' := by omega
    have hf := last_corner hc hd hm (i := j' - 1) (hmid (j' - 1) (by omega) (by omega)) (by rw [e]; exact h2)
    have hpos := drop_pos hk hc hd (j' - 1)
    rw [e] at hf hpos
    rw [← hfc (j' - 1) (by omega) le_rfl]
    rcases hf with hf | ⟨hf, hf'⟩
    · left; refine ⟨hf, ?_⟩
      have : ⌊p (j' - 1)⌋ = m' - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [this, hm1]; push_cast; ring
    · right; refine ⟨hf, ?_⟩
      have : ⌊p (j' - 1)⌋ = m' - 3 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [this, hm1]; push_cast; ring

include hk hc hd hn hu hm hone in
/-- **A sector has length `1`, `2`, `3` or `5`** (nw2880 Theorem X). -/
theorem sector_len {j j' : ℕ} (hjj : j < j') (h1 : k j = 1) (h2 : k j' = 1)
    (hmid : ∀ i, j < i → i < j' → 2 ≤ k i) :
    p j' - p j = 1 ∨ p j' - p j = 2 ∨ p j' - p j = 3 ∨ p j' - p j = 5 := by
  rcases Nat.lt_or_ge (j + 1) j' with hlt | hge
  · obtain ⟨n, -, ha, hb⟩ := sector_floor hk hc hd hn hu hm hone (show j + 2 ≤ j' by omega) h1 h2 hmid
    rcases ha with ⟨-, ha⟩ | ⟨-, ha⟩ <;> rcases hb with ⟨-, hb⟩ | ⟨-, hb⟩
    · left; linarith
    · right; right; left; linarith
    · right; right; left; linarith
    · right; right; right; linarith
  · obtain rfl : j' = j + 1 := by omega
    rcases unit_step hc hd hm h1 h2 with ⟨-, h⟩ | ⟨-, h⟩
    · left; exact h
    · right; left; exact h

include hk hc hd hn hu hm hone in
/-- **Length two** is a single face `(1,1,2)`. -/
theorem sector_two {j j' : ℕ} (hjj : j < j') (h1 : k j = 1) (h2 : k j' = 1)
    (hmid : ∀ i, j < i → i < j' → 2 ≤ k i) (hL : p j' - p j = 2) : j' = j + 1 ∧ c j = 2 := by
  rcases Nat.lt_or_ge (j + 1) j' with hlt | hge
  · exfalso
    obtain ⟨n, -, ha, hb⟩ := sector_floor hk hc hd hn hu hm hone (show j + 2 ≤ j' by omega) h1 h2 hmid
    rcases ha with ⟨-, ha⟩ | ⟨-, ha⟩ <;> rcases hb with ⟨-, hb⟩ | ⟨-, hb⟩ <;> linarith
  · obtain rfl : j' = j + 1 := by omega
    rcases unit_step hc hd hm h1 h2 with ⟨-, h⟩ | ⟨h, -⟩
    · exfalso; linarith
    · exact ⟨rfl, h⟩

include hk hc hd hn hu hm hone in
/-- **Length five** is two faces `(1,2,5)` through a neighbour of label two. -/
theorem sector_five {j j' : ℕ} (hjj : j < j') (h1 : k j = 1) (h2 : k j' = 1)
    (hmid : ∀ i, j < i → i < j' → 2 ≤ k i) (hL : p j' - p j = 5) :
    j' = j + 2 ∧ k (j + 1) = 2 ∧ c j = 5 ∧ c (j + 1) = 5 := by
  rcases Nat.lt_or_ge (j + 1) j' with hlt | hge
  · obtain ⟨n, -, ha, hb⟩ := sector_floor hk hc hd hn hu hm hone (show j + 2 ≤ j' by omega) h1 h2 hmid
    have hf : 5 / 2 ≤ p (j + 1) - p j ∧ 5 / 2 ≤ p j' - p (j' - 1) := by
      rcases ha with ⟨-, ha⟩ | ⟨ha', ha⟩ <;> rcases hb with ⟨-, hb⟩ | ⟨hb', hb⟩
      all_goals first | exact ⟨ha', hb'⟩ | (exfalso; linarith)
    have hmono := p_strictMono hk hc hd
    have hj : j' - 1 ≤ j + 1 := by
      by_contra hn'
      have := hmono (show j + 1 < j' - 1 by omega)
      linarith [hf.1, hf.2]
    obtain rfl : j' = j + 2 := by omega
    have e : j + 2 - 1 = j + 1 := by omega
    rw [e] at hf
    have hsum : p (j + 2) - p j = (p (j + 2) - p (j + 1)) + (p (j + 1) - p j) := by ring
    have ha : p (j + 1) - p j = 5 / 2 := by linarith [hf.1, hf.2]
    have hb : p (j + 2) - p (j + 1) = 5 / 2 := by linarith [hf.1, hf.2]
    have hk1 : (1 : ℤ) ≤ k (j + 1) := hk (j + 1)
    have hK : (0 : ℝ) < k (j + 1) := by exact_mod_cast (show 0 < k (j + 1) by omega)
    rw [hd j, h1, Int.cast_one, one_mul, div_eq_iff hK.ne'] at ha
    rw [hd (j + 1), h2, Int.cast_one, mul_one, div_eq_iff hK.ne'] at hb
    have ha' : 2 * c j = 5 * k (j + 1) := by
      have : ((2 * c j : ℤ) : ℝ) = ((5 * k (j + 1) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hb' : 2 * c (j + 1) = 5 * k (j + 1) := by
      have : ((2 * c (j + 1) : ℤ) : ℝ) = ((5 * k (j + 1) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have ea := hm j
    rw [h1] at ea
    have eb := hm (j + 1)
    rw [h2] at eb
    obtain ⟨k2, c5⟩ := five_halves hk1 (by linear_combination ea) ha'
    obtain ⟨-, c5'⟩ := five_halves hk1 (by linear_combination eb) hb'
    exact ⟨rfl, k2, c5, c5'⟩
  · exfalso
    obtain rfl : j' = j + 1 := by omega
    rcases unit_step hc hd hm h1 h2 with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith

end Abstract

end Ladder

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset

noncomputable section

section Net

variable {N : Net} {R : RivinWitness N}

/-- `tlam` depends on its index mod 3. -/
theorem tlam_eq_mod (t : Fin N.V × Fin N.V × Fin N.V) {a b : ℕ} (h : a % 3 = b % 3) : tlam R t a = tlam R t b := by
  simp only [tlam]; rw [rot3_iter_mod _ a, rot3_iter_mod _ b, h]

/-- The far side of face `j` of the fan is the near side of face `j + 1`. -/
theorem fan_far_eq (F₀ : TFace R) (j : ℕ) :
    tlam R (fseq F₀ j).t ((fseq F₀ j).i + 2) = tlam R (fseq F₀ (j + 1)).t (fseq F₀ (j + 1)).i := by
  have e1 := neg_mink_tlam R (fseq F₀ j).mem ((fseq F₀ j).i + 2)
  have e2 := neg_mink_tlam R (fseq F₀ (j + 1)).mem (fseq F₀ (j + 1)).i
  have l1 := fseq_labs F₀ j
  have l2 := fseq_labs F₀ (j + 1)
  simp only [TFace.labs] at l1 l2
  rw [show (fseq F₀ j).i + 2 = (fseq F₀ j).i + 1 + 1 from rfl, rot3_iter_succ, rot3_iter_succ, l1] at e1
  rw [l2] at e2
  simp only [rot3] at e1 e2
  rw [mink_comm, e2] at e1
  have p1 := tlam_pos R (fseq F₀ j).mem ((fseq F₀ j).i + 2)
  have p2 := tlam_pos R (fseq F₀ (j + 1)).mem (fseq F₀ (j + 1)).i
  have p1' : (0 : ℝ) < tlam R (fseq F₀ j).t ((fseq F₀ j).i + 2) := by exact_mod_cast p1
  have p2' : (0 : ℝ) < tlam R (fseq F₀ (j + 1)).t (fseq F₀ (j + 1)).i := by exact_mod_cast p2
  have : ((tlam R (fseq F₀ j).t ((fseq F₀ j).i + 2) : ℤ) : ℝ) = tlam R (fseq F₀ (j + 1)).t (fseq F₀ (j + 1)).i := by
    nlinarith
  exact_mod_cast this

/-- Position times label is an integer (Lemma I): `−fanB j · λ(x, ell j) ∈ ℤ`. -/
theorem fan_num (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (i : ℕ) :
    ∃ n : ℤ, -fanB F₀ Y₀ i * tlam R (fseq F₀ i).t (fseq F₀ i).i = n := by
  set G := fseq F₀ i with hG
  have hX : PEq G.pts.1 F₀.pts.1 := fseq_X F₀ i
  have hA := G.det_A
  have hne := (fan_face hXY G hX).1
  simp only [fanB, fanCoord, ← hG]
  rcases hX with e | e <;> rw [e] at hA
  · refine ⟨-det2 Y₀ G.pts.2.1, ?_⟩
    rw [← hA]; have : (det2 F₀.pts.1 G.pts.2.1 : ℝ) ≠ 0 := by exact_mod_cast hne
    push_cast; field_simp
  · refine ⟨det2 Y₀ G.pts.2.1, ?_⟩
    rw [det2_neg_left] at hA
    have hA' : det2 F₀.pts.1 G.pts.2.1 = -tlam R G.t G.i := by linarith
    rw [hA']; have : (tlam R G.t G.i : ℝ) ≠ 0 := by exact_mod_cast (tlam_pos R G.mem G.i).ne'
    push_cast; field_simp

/-- **The fan at a vertex satisfies the hypotheses of the classification**: labels
`k j = λ(x, ell j)`, far labels `c j = λ(ell j, ell (j+1))`, positions `p j = −fanB j`. -/
theorem fan_ladder (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 1 / 2 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) :
    let k := fun j => tlam R (fseq F₀ j).t (fseq F₀ j).i
    let c := fun j => tlam R (fseq F₀ j).t ((fseq F₀ j).i + 1)
    let p := fun j => -fanB F₀ Y₀ j
    (∀ i, 1 ≤ k i) ∧ (∀ i, 1 ≤ c i) ∧ (∀ i, p (i + 1) - p i = c i / ((k i : ℝ) * k (i + 1))) ∧
      (∀ i, ∃ n : ℤ, p i * k i = n) ∧ (∀ i, ∀ n : ℤ, p i = n → k i = 1) ∧
      (∀ i, k i ^ 2 + c i ^ 2 + k (i + 1) ^ 2 = 3 * k i * c i * k (i + 1)) ∧
      (∀ i, k i = 1 ∨ c i = 1 ∨ k (i + 1) = 1) := by
  intro k c p
  have hz := all_markov hN hP hL hM hE hmin hq hq1
  refine ⟨fun i => tlam_pos R (fseq F₀ i).mem _, fun i => tlam_pos R (fseq F₀ i).mem _, fun i => ?_, fun i => ?_,
    fun i n h => ?_, fun i => ?_, fun i => ?_⟩
  · have := fan_drop F₀ hXY i
    simp only [p, k, c]
    rw [← fan_far_eq F₀ i]; linarith
  · exact fan_num F₀ hXY i
  · exact unit_of_int F₀ hXY (m := n) (by simp only [p] at h; linarith)
  · set G := fseq F₀ i
    have hd := defect_at (R := R) (t := G.t) (i := G.i % 3) (Nat.mod_lt _ (by norm_num))
    rw [hz G.t G.mem] at hd
    have e0 : tlam R G.t (G.i % 3) = tlam R G.t G.i := tlam_eq_mod G.t (by omega)
    have e1 : tlam R G.t (G.i % 3 + 1) = tlam R G.t (G.i + 1) := tlam_eq_mod G.t (by omega)
    have e2 : tlam R G.t (G.i % 3 + 2) = tlam R G.t (G.i + 2) := tlam_eq_mod G.t (by omega)
    rw [e0, e1, e2, fan_far_eq F₀ i] at hd
    simp only [defect] at hd
    simp only [k, c]; linarith
  · set G := fseq F₀ i
    obtain ⟨i₀, hi₀, h₀⟩ := unit_edge_low hN hP hL hM hmin hq hq1 G.mem (hz G.t G.mem).ge
    simp only [k, c]
    rw [← fan_far_eq F₀ i]
    have : i₀ % 3 = G.i % 3 ∨ i₀ % 3 = (G.i + 1) % 3 ∨ i₀ % 3 = (G.i + 2) % 3 := by omega
    rcases this with e | e | e
    · left; rw [← tlam_eq_mod G.t e]; exact h₀
    · right; left; rw [← tlam_eq_mod G.t e]; exact h₀
    · right; right; rw [← tlam_eq_mod G.t e]; exact h₀

end Net

end

end IdealPrime
