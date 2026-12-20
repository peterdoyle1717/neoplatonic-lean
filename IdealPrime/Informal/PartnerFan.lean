import IdealPrime.Informal.PartnerWalk

/-!
# §6, paragraph 1: the pieces of `∂Q_x`, as positions and denominators

The fan at `x` read off as numbers: the position `P s` of the `s`-th fan vertex (increasing, period 6 over the `n`
faces at `x`), its Farey denominator `d s` (`λ` from `x`), and the side `s` from vertex `s` to vertex `s + 1`, of
lambda length `l s`, with `(d s, l s, d (s + 1))` small and length `l s / (d s · d (s + 1))` ("corner lengths, with the
Farey denominators of their ends, are `1 (1,1)`, `2 (1,1)`, `½ (1,2)`, `5/2 (1,2)`, `2/5 (1,5)`, `1/10 (2,5)`"). A vertex
of denominator `d` sits at a position in `(1/d)ℤ`, and a vertex at an integer position has denominator 1. From these
alone: the collar, the five kinds of piece as node steps, and where an integer lies strictly inside a side. The walk
interface of `PartnerWalk` is built from them (`FanSeq.walk`).
-/

namespace IdealPrime.Informal

open FixedSep FixedSep.ConvexTurn
open scoped Real

/-- The fan at `x` as positions `P`, denominators `d` and side lambda lengths `l`, with `ρ` samples per unit. -/
structure FanSeq (P : ℕ → ℝ) (d l : ℕ → ℤ) (n ρ : ℕ) : Prop where
  mono : ∀ s, P s < P (s + 1)
  start : P 0 ≤ 0
  npos : 0 < n
  per : ∀ s, P (s + n) = P s + 6
  den : ∀ s, ∃ m : ℤ, (d s : ℝ) * P s = m
  int_den : ∀ s (m : ℤ), P s = m → d s = 1
  small : ∀ s, Small (d s) (l s) (d (s + 1))
  len : ∀ s, P (s + 1) - P s = (l s : ℝ) / ((d s : ℝ) * d (s + 1))
  kint : ∀ s, ∃ k : ℤ, (ρ : ℝ) * P s = k

theorem small_cases {a b c : ℤ} (h : Small a b c) :
    (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 1) ∨
      (a = 1 ∧ b = 2 ∧ c = 5) ∨ (a = 1 ∧ b = 5 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 5) ∨ (a = 2 ∧ b = 5 ∧ c = 1) ∨
      (a = 5 ∧ b = 1 ∧ c = 2) ∨ (a = 5 ∧ b = 2 ∧ c = 1) := by
  have := small_iff.1 h
  simpa only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] using this

/-- No integer strictly between consecutive integers. -/
theorem not_between {m a : ℤ} {r : ℝ} (h : (m : ℝ) = a + r) (h0 : 0 < r) (h1 : r < 1) : False := by
  have e : ((m - a : ℤ) : ℝ) = r := by push_cast; linarith
  have i0 : (0 : ℤ) < m - a := by exact_mod_cast (e ▸ h0 : (0 : ℝ) < ((m - a : ℤ) : ℝ))
  have i1 : m - a < 1 := by exact_mod_cast (e ▸ h1 : ((m - a : ℤ) : ℝ) < 1)
  omega

theorem zlt {a b : ℤ} {r : ℝ} (h : (a : ℝ) < b + r) (k : ℤ) (hr : r ≤ k) : a < b + k := by
  have : (a : ℝ) < ((b + k : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

theorem zgt {a b : ℤ} {r : ℝ} (h : (b : ℝ) + r < a) (k : ℤ) (hr : (k : ℝ) ≤ r) : b + k < a := by
  have : ((b + k : ℤ) : ℝ) < a := by push_cast; linarith
  exact_mod_cast this

/-- A retained mark: a fan vertex at the integer position `j`. -/
def fI (P : ℕ → ℝ) (j : ℕ) : Prop := ∃ s, P s = j

/-- A half-integer vertex (denominator 2) at sample `k`. -/
def fH (P : ℕ → ℝ) (d : ℕ → ℤ) (ρ : ℕ) (k : ℕ) : Prop := ∃ s, (k : ℝ) = ρ * P s ∧ d s = 2

/-- A side of `∂Q_x` from sample `k` to sample `k'`. -/
def fS (P : ℕ → ℝ) (ρ : ℕ) (k k' : ℕ) : Prop := ∃ s, (k : ℝ) = ρ * P s ∧ (k' : ℝ) = ρ * P (s + 1)

namespace FanSeq

variable {P : ℕ → ℝ} {d l : ℕ → ℤ} {n ρ : ℕ} (F : FanSeq P d l n ρ)
include F

theorem strictMono : StrictMono P := strictMono_nat_of_lt_succ F.mono

/-- The next vertex, by the side's type. -/
theorem next (s : ℕ) : P (s + 1) = P s + (l s : ℝ) / ((d s : ℝ) * d (s + 1)) := by linarith [F.len s]

/-- A vertex at a position of the form `a + r`, `0 < r < 1`, `a ∈ ℤ`, does not have denominator 1. -/
theorem den_one_int {s : ℕ} (h : d s = 1) : ∃ m : ℤ, P s = m := by
  obtain ⟨m, hm⟩ := F.den s
  exact ⟨m, by rw [h] at hm; push_cast at hm; linarith⟩

theorem den_two_int {s : ℕ} (h : d s = 2) : ∃ m : ℤ, 2 * P s = m := by
  obtain ⟨m, hm⟩ := F.den s
  exact ⟨m, by rw [h] at hm; push_cast at hm; linarith⟩

/-- **The collar, forward.** After a `2/5`-piece from an integer `j` comes a `1/10`-piece to `j + ½` (the other
reading would put a denominator-1 vertex at `j + 4/5`). -/
theorem collar_fwd {s : ℕ} {j : ℤ} (hs : P s = j) (h1 : d (s + 1) = 5) (hl : P (s + 1) = j + 2 / 5) :
    P (s + 2) = j + 1 / 2 ∧ d (s + 2) = 2 := by
  have e := F.next (s + 1)
  rcases small_cases (F.small (s + 1)) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
    ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [h1] at a <;> norm_num at a
  · rw [b, c, h1, hl] at e; push_cast at e
    exact ⟨by rw [e]; ring, c⟩
  · rw [b, c, h1, hl] at e; push_cast at e
    obtain ⟨m, hm⟩ := F.den_one_int c
    exact (not_between (a := j) (r := 4 / 5) (by rw [← hm, e]; ring) (by norm_num) (by norm_num)).elim

/-- **The collar, from a half-integer vertex.** After a `1/10`-piece from `j + ½` comes a `2/5`-piece to `j + 1`. -/
theorem collar_half {s : ℕ} {j : ℤ} (h1 : d (s + 1) = 5) (hl : P (s + 1) = j + 3 / 5) : P (s + 2) = j + 1 := by
  have e := F.next (s + 1)
  rcases small_cases (F.small (s + 1)) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
    ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [h1] at a <;> norm_num at a
  · rw [b, c, h1, hl] at e; push_cast at e
    obtain ⟨m, hm⟩ := F.den_two_int c
    exact (not_between (a := 2 * j + 1) (r := 2 / 5) (by rw [← hm, e]; push_cast; ring) (by norm_num)
      (by norm_num)).elim
  · rw [b, c, h1, hl] at e; push_cast at e
    rw [e]; ring

/-- **The collar, backward**, to a vertex at the integer `j + 3`. -/
theorem collar_rev {t : ℕ} {j : ℤ} (h1 : d (t + 1) = 5) (hl : P (t + 1) = j + 13 / 5) :
    P t = j + 5 / 2 ∧ d t = 2 := by
  have e := F.next t
  rcases small_cases (F.small t) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
    ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [h1] at c <;> norm_num at c
  · rw [a, b, h1, hl] at e; push_cast at e
    obtain ⟨m, hm⟩ := F.den_one_int a
    exact (not_between (a := j + 2) (r := 1 / 5) (by rw [← hm]; push_cast; linarith) (by norm_num)
      (by norm_num)).elim
  · rw [a, b, h1, hl] at e; push_cast at e
    exact ⟨by linarith, a⟩

/-- **The collar, backward**, to a half-integer vertex at `j + 5/2`. -/
theorem collar_rev_half {t : ℕ} {j : ℤ} (h1 : d (t + 1) = 5) (hl : P (t + 1) = j + 12 / 5) : P t = j + 2 := by
  have e := F.next t
  rcases small_cases (F.small t) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
    ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [h1] at c <;> norm_num at c
  · rw [a, b, h1, hl] at e; push_cast at e
    linarith
  · rw [a, b, h1, hl] at e; push_cast at e
    obtain ⟨m, hm⟩ := F.den_two_int a
    exact (not_between (a := 2 * j + 4) (r := 3 / 5) (by rw [← hm]; push_cast; linarith) (by norm_num)
      (by norm_num)).elim

/-- **From a retained mark**, the next node: a unit side, a 2-side, a half side or a collar (to a half-integer
vertex), or a long side. -/
theorem fwd_int {s : ℕ} {j : ℤ} (hs : P s = j) :
    P (s + 1) = j + 1 ∨ P (s + 1) = j + 2 ∨ (∃ u, P u = j + 1 / 2 ∧ d u = 2) ∨
      (P (s + 1) = j + 5 / 2 ∧ d (s + 1) = 2) := by
  have hd := F.int_den s j hs
  have e := F.next s
  rcases small_cases (F.small s) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
    ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [hd] at a <;> norm_num at a <;>
    rw [hd, b, c, hs] at e <;> push_cast at e
  · exact Or.inl (by rw [e]; ring)
  · exact Or.inr (Or.inr (Or.inl ⟨s + 1, by rw [e]; ring, c⟩))
  · exact Or.inr (Or.inl (by rw [e]; ring))
  · obtain ⟨h2, h2'⟩ := F.collar_fwd hs c (by rw [e]; ring)
    exact Or.inr (Or.inr (Or.inl ⟨s + 2, h2, h2'⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by rw [e]; ring, c⟩))

/-- **From a half-integer vertex**, the next node: a half side or a collar to `j + 1`, or a long side to `j + 3`. -/
theorem fwd_half {s : ℕ} {j : ℤ} (hs : P s = j + 1 / 2) (hd : d s = 2) :
    (∃ u, P u = j + 1) ∨ P (s + 1) = j + 3 := by
  have e := F.next s
  rcases small_cases (F.small s) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
    ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [hd] at a <;> norm_num at a <;>
    rw [hd, b, c, hs] at e <;> push_cast at e
  · exact Or.inl ⟨s + 1, by rw [e]; ring⟩
  · exact Or.inl ⟨s + 2, F.collar_half c (by rw [e]; ring)⟩
  · exact Or.inr (by rw [e]; ring)

/-- **Back from a retained mark** at `j + 3`. -/
theorem rev_int {t : ℕ} {j : ℤ} (hj : 0 ≤ j) (hs : P (t + 1) = j + 3) :
    P t = j + 2 ∨ P t = j + 1 ∨ (∃ u, P u = j + 5 / 2 ∧ d u = 2) ∨ (P t = j + 1 / 2 ∧ d t = 2) := by
  have hd := F.int_den (t + 1) (j + 3) (by rw [hs]; push_cast; ring)
  have e := F.next t
  rcases small_cases (F.small t) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
    ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [hd] at c <;> norm_num at c <;>
    rw [hd, a, b, hs] at e <;> push_cast at e
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl ⟨t, by linarith, a⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by linarith, a⟩))
  · -- a `2/5`-piece last: the collar
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      have : (0 : ℝ) ≤ j := by exact_mod_cast hj
      linarith [F.start]
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      obtain ⟨h1, h2⟩ := F.collar_rev (j := j) a (by linarith)
      exact Or.inr (Or.inr (Or.inl ⟨t', h1, h2⟩))

/-- **Back from a half-integer vertex** at `j + 5/2`. -/
theorem rev_half {t : ℕ} {j : ℤ} (hj : 0 ≤ j) (hs : P (t + 1) = j + 5 / 2) (hd : d (t + 1) = 2) :
    (∃ u, P u = j + 2) ∨ P t = j := by
  have e := F.next t
  rcases small_cases (F.small t) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
    ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [hd] at c <;> norm_num at c <;>
    rw [hd, a, b, hs] at e <;> push_cast at e
  · exact Or.inl ⟨t, by linarith⟩
  · exact Or.inr (by linarith)
  · rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      have : (0 : ℝ) ≤ j := by exact_mod_cast hj
      linarith [F.start]
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      exact Or.inl ⟨t', F.collar_rev_half (j := j) a (by linarith)⟩

/-- Every sixth period further along, the fan has advanced by 6. -/
theorem per_mul (k : ℕ) : P (k * n) = P 0 + 6 * k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, F.per, ih]; push_cast; ring

/-- A position past `P 0` that is no vertex lies strictly inside a side. -/
theorem exists_side {x : ℝ} (hx : P 0 ≤ x) (hv : ∀ s, P s ≠ x) : ∃ s, P s < x ∧ x < P (s + 1) := by
  have ex : ∃ s, x < P s := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((x - P 0) / 6)
    refine ⟨k * n, ?_⟩
    rw [F.per_mul]; linarith [(div_lt_iff₀ (by norm_num : (0:ℝ) < 6)).1 hk]
  classical
  have h0 : Nat.find ex ≠ 0 := fun h => by have := Nat.find_spec ex; rw [h] at this; linarith
  obtain ⟨s, hs⟩ : ∃ s, Nat.find ex = s + 1 := ⟨Nat.find ex - 1, by omega⟩
  have h1 := Nat.find_spec ex
  have h2 := Nat.find_min ex (show s < Nat.find ex by omega)
  rw [hs] at h1
  exact ⟨s, lt_of_le_of_ne (not_lt.1 h2) (hv s), h1⟩

/-- **Where an integer lies inside a side.** An integer `m` strictly inside a side is the midpoint of a 2-side, or lies
1 or 2 from the denominator-1 end of a long side (`5/2 (1,2)`); no other piece has an integer strictly inside it. -/
theorem integer_point {s : ℕ} {m : ℤ} (h1 : P s < m) (h2 : (m : ℝ) < P (s + 1)) :
    (P s = m - 1 ∧ P (s + 1) = m + 1) ∨
      (d (s + 1) = 2 ∧ ((P s = m - 1 ∧ P (s + 1) = m + 3 / 2) ∨ (P s = m - 2 ∧ P (s + 1) = m + 1 / 2))) ∨
      (d s = 2 ∧ ((P s = m - 3 / 2 ∧ P (s + 1) = m + 1) ∨ (P s = m - 1 / 2 ∧ P (s + 1) = m + 2))) := by
  have e := F.next s
  rcases small_cases (F.small s) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ |
    ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c] at e <;> push_cast at e
  · obtain ⟨z, hz⟩ := F.den_one_int a
    rw [hz] at h1 e; have i1 : z < m := by exact_mod_cast h1
    have := zlt (a := m) (b := z) (r := 1) (by linarith) 1 (by norm_num); omega
  · obtain ⟨z, hz⟩ := F.den_one_int a
    rw [hz] at h1 e; have i1 : z < m := by exact_mod_cast h1
    have := zlt (a := m) (b := z) (r := 1 / 2) (by linarith) 1 (by norm_num); omega
  · obtain ⟨z, hz⟩ := F.den_one_int a
    rw [hz] at h1 e; have i1 : z < m := by exact_mod_cast h1
    have := zlt (a := m) (b := z) (r := 2) (by linarith) 2 (by norm_num)
    obtain rfl : z = m - 1 := by omega
    left; push_cast at hz e ⊢; constructor <;> linarith
  · obtain ⟨z, hz⟩ := F.den_one_int c
    rw [hz] at h2 e; have i1 : m < z := by exact_mod_cast h2
    have := zgt (b := z) (a := m) (r := -1 / 2) (by linarith) (-1) (by norm_num); omega
  · obtain ⟨z, hz⟩ := F.den_one_int a
    rw [hz] at h1 e; have i1 : z < m := by exact_mod_cast h1
    have := zlt (a := m) (b := z) (r := 2 / 5) (by linarith) 1 (by norm_num); omega
  · obtain ⟨z, hz⟩ := F.den_one_int a
    rw [hz] at h1 e; have i1 : z < m := by exact_mod_cast h1
    have := zlt (a := m) (b := z) (r := 5 / 2) (by linarith) 3 (by norm_num)
    refine Or.inr (Or.inl ⟨c, ?_⟩)
    rcases (show z = m - 1 ∨ z = m - 2 by omega) with rfl | rfl
    · left; push_cast at hz e ⊢; constructor <;> linarith
    · right; push_cast at hz e ⊢; constructor <;> linarith
  · obtain ⟨z, hz⟩ := F.den_two_int a
    have i1 : z < 2 * m := by have : (z : ℝ) < ((2 * m : ℤ) : ℝ) := by push_cast; linarith
                              exact_mod_cast this
    have i2 : 2 * m < z + 1 := by have : ((2 * m : ℤ) : ℝ) < ((z + 1 : ℤ) : ℝ) := by push_cast; linarith
                                  exact_mod_cast this
    omega
  · obtain ⟨z, hz⟩ := F.den_one_int c
    rw [hz] at h2 e; have i1 : m < z := by exact_mod_cast h2
    have := zgt (b := z) (a := m) (r := -5 / 2) (by linarith) (-3) (by norm_num)
    refine Or.inr (Or.inr ⟨a, ?_⟩)
    rcases (show z = m + 1 ∨ z = m + 2 by omega) with rfl | rfl
    · left; push_cast at hz e ⊢; constructor <;> linarith
    · right; push_cast at hz e ⊢; constructor <;> linarith
  · obtain ⟨z, hz⟩ := F.den_two_int c
    have i1 : 2 * m < z := by have : ((2 * m : ℤ) : ℝ) < (z : ℝ) := by push_cast; linarith
                              exact_mod_cast this
    have i2 : z - 1 < 2 * m := by have : ((z - 1 : ℤ) : ℝ) < ((2 * m : ℤ) : ℝ) := by push_cast; linarith
                                  exact_mod_cast this
    omega
  · obtain ⟨z, hz⟩ := F.den_one_int c
    rw [hz] at h2 e; have i1 : m < z := by exact_mod_cast h2
    have := zgt (b := z) (a := m) (r := -2 / 5) (by linarith) (-1) (by norm_num); omega

/-- A vertex at a nonnegative position is at a sample index. -/
theorem natK (s : ℕ) (h : 0 ≤ P s) : ∃ k : ℕ, (k : ℝ) = ρ * P s := by
  obtain ⟨k, hk⟩ := F.kint s
  have : (0 : ℝ) ≤ k := by rw [← hk]; positivity
  have hk0 : 0 ≤ k := by exact_mod_cast this
  exact ⟨k.toNat, by rw [hk]; exact_mod_cast Int.toNat_of_nonneg hk0⟩

theorem nat_eq {k j : ℕ} {c : ℝ} (h : (k : ℝ) = ρ * (j + c)) (a : ℕ) (hc : 2 * c = a) :
    2 * k = ρ * (2 * j + a) := by
  have : ((2 * k : ℕ) : ℝ) = ((ρ * (2 * j + a) : ℕ) : ℝ) := by push_cast; rw [h, ← hc]; ring
  exact_mod_cast this

theorem pos_of_nat_eq {k j : ℕ} {s : ℕ} (hr : 0 < ρ) (hk : (k : ℝ) = ρ * P s) (a : ℕ)
    (h : 2 * k = ρ * (2 * j + a)) : P s = j + (a : ℝ) / 2 := by
  have h' : ((2 * k : ℕ) : ℝ) = ((ρ * (2 * j + a) : ℕ) : ℝ) := by rw [h]
  push_cast at h'
  have : (0 : ℝ) < ρ := by exact_mod_cast hr
  rw [hk] at h'
  field_simp
  nlinarith

theorem not_zero {t : ℕ} {x : ℝ} (hx : 0 < x) (h : P t = x) : ∃ t', t = t' + 1 := by
  rcases t with _ | t
  · linarith [F.start]
  · exact ⟨t, rfl⟩

/-- **§6, paragraph 1, in walk form.** The fan's node steps give the walk interface; the geometric fields (the polygon,
its samples, the marks away from `z`, the straight sides and the apexes of long sides) are supplied. -/
theorem walk {b : ℕ → ℂ} {q : ℝ} (rpos : 0 < ρ) (conv : ConvexAround b (6 * ρ))
    (step : ∀ k, ‖b (k + 1) - b k‖ = 1 / ρ) (far : ∀ j, j % 6 ≠ 0 → 1 ≤ ‖b (ρ * j)‖) (hq : 5 / 8 < q) (hq1 : q < 1)
    (own : ∀ j, j % 6 = 0 → ¬fI P j) (straight : ∀ k k', fS P ρ k k' → Straight b k k')
    (apexF : ∀ j k, fI P j → fH P d ρ k → 2 * k = ρ * (2 * j + 5) → fS P ρ (ρ * j) k →
      ∃ w s, Apex b (6 * ρ) ρ q (fI P) (j + 2) (ρ * j) k w s)
    (apexR : ∀ j k, fH P d ρ k → fI P (j + 3) → 2 * k = ρ * (2 * j + 1) → fS P ρ k (ρ * (j + 3)) →
      ∃ w s, Apex b (6 * ρ) ρ q (fI P) (j + 1) (ρ * (j + 3)) k w s) :
    Walk b ρ q (fI P) (fH P d ρ) (fS P ρ) where
  conv := conv
  rpos := rpos
  step := step
  far := far
  hq := hq
  hq1 := hq1
  own := own
  Iper j := by
    constructor
    · rintro ⟨s, hs⟩
      have hn : n ≤ s := by
        by_contra h
        have := F.strictMono (show s < n by omega)
        have hn : P n = P 0 + 6 := by simpa using F.per 0
        push_cast at hs; linarith [F.start]
      obtain ⟨u, rfl⟩ : ∃ u, s = u + n := ⟨s - n, by omega⟩
      exact ⟨u, by rw [F.per] at hs; push_cast at hs; linarith⟩
    · rintro ⟨s, hs⟩
      exact ⟨s + n, by rw [F.per, hs]; push_cast; ring⟩
  straight := straight
  noI k k' j := by
    rintro ⟨s, hk, hk'⟩ h1 h2 ⟨u, hu⟩
    have r : (0 : ℝ) < ρ := by exact_mod_cast rpos
    have h1' : P s < P u := by
      have : (k : ℝ) < ((ρ * j : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this; rw [hk, ← hu] at this; exact lt_of_mul_lt_mul_left this r.le
    have h2' : P u < P (s + 1) := by
      have : ((ρ * j : ℕ) : ℝ) < k' := by exact_mod_cast h2
      push_cast at this; rw [hk', ← hu] at this; exact lt_of_mul_lt_mul_left this r.le
    have := F.strictMono.lt_iff_lt.1 h1'
    have := F.strictMono.lt_iff_lt.1 h2'
    omega
  fwdI j := by
    rintro ⟨s, hs⟩
    rcases F.fwd_int (j := j) (by rw [hs]; norm_cast) with h | h | ⟨u, hu, hd⟩ | ⟨h, hd⟩
    · exact Or.inl ⟨s + 1, by rw [h]; push_cast; ring⟩
    · refine Or.inr (Or.inl ⟨⟨s + 1, by rw [h]; push_cast; ring⟩, s, by push_cast; rw [hs], ?_⟩)
      rw [h]; push_cast; ring
    · obtain ⟨k, hk⟩ := F.natK u (by rw [hu]; positivity)
      refine Or.inr (Or.inr (Or.inl ⟨k, ⟨u, hk, hd⟩, F.nat_eq (c := 1 / 2) ?_ 1 (by norm_num)⟩))
      rw [hk, hu]; push_cast; ring
    · obtain ⟨k, hk⟩ := F.natK (s + 1) (by rw [h]; positivity)
      refine Or.inr (Or.inr (Or.inr ⟨k, ⟨s + 1, hk, hd⟩, F.nat_eq (c := 5 / 2) ?_ 5 (by norm_num),
        s, by push_cast; rw [hs], hk⟩))
      rw [hk, h]; push_cast; ring
  fwdH k j := by
    rintro ⟨s, hk, hd⟩ h
    have hs := F.pos_of_nat_eq rpos hk 1 h
    rcases F.fwd_half (j := j) (by rw [hs]; push_cast; ring) hd with ⟨u, hu⟩ | h3
    · exact Or.inl ⟨u, by rw [hu]; push_cast; ring⟩
    · refine Or.inr ⟨⟨s + 1, by rw [h3]; push_cast; ring⟩, s, hk, ?_⟩
      rw [h3]; push_cast; ring
  revI j := by
    rintro ⟨s, hs⟩
    obtain ⟨t, rfl⟩ := F.not_zero (x := (j + 3 : ℕ)) (by positivity) hs
    rcases F.rev_int (j := j) (by positivity) (by rw [hs]; push_cast; ring) with h | h | ⟨u, hu, hd⟩ | ⟨h, hd⟩
    · exact Or.inl ⟨t, by rw [h]; push_cast; ring⟩
    · refine Or.inr (Or.inl ⟨⟨t, by rw [h]; push_cast; ring⟩, t, by push_cast; rw [h]; push_cast; ring, ?_⟩)
      rw [hs]; push_cast; ring
    · obtain ⟨k, hk⟩ := F.natK u (by rw [hu]; positivity)
      refine Or.inr (Or.inr (Or.inl ⟨k, ⟨u, hk, hd⟩, F.nat_eq (c := 5 / 2) ?_ 5 (by norm_num)⟩))
      rw [hk, hu]; push_cast; ring
    · obtain ⟨k, hk⟩ := F.natK t (by rw [h]; positivity)
      refine Or.inr (Or.inr (Or.inr ⟨k, ⟨t, hk, hd⟩, F.nat_eq (c := 1 / 2) ?_ 1 (by norm_num),
        t, hk, by push_cast; rw [hs]; push_cast; ring⟩))
      rw [hk, h]; push_cast; ring
  revH k j := by
    rintro ⟨s, hk, hd⟩ h
    have hs := F.pos_of_nat_eq rpos hk 5 h
    obtain ⟨t, rfl⟩ := F.not_zero (x := j + (5 : ℕ) / 2) (by positivity) hs
    rcases F.rev_half (j := j) (by positivity) (by rw [hs]; push_cast; ring) hd with ⟨u, hu⟩ | h0
    · exact Or.inl ⟨u, by rw [hu]; push_cast; ring⟩
    · exact Or.inr ⟨⟨t, by rw [h0]; push_cast; ring⟩, t, by push_cast; rw [h0]; push_cast; ring, hk⟩
  apexF := apexF
  apexR := apexR

/-- **The side through the own mark** (taken at position 12, two periods along so that every case's indices are
natural): with 12 not retained, it lies inside a 2-side `[11, 13]`, or 1 or 2 from the integer end of a long side. -/
theorem twelve (h12 : ¬fI P 12) :
    (fI P 11 ∧ fI P 13 ∧ fS P ρ (ρ * 11) (ρ * 13)) ∨
      (∃ kh, fH P d ρ kh ∧ 2 * kh = ρ * (2 * 11 + 5) ∧ fI P 11 ∧ fS P ρ (ρ * 11) kh) ∨
      (∃ kh, fH P d ρ kh ∧ 2 * kh = ρ * (2 * 10 + 5) ∧ fI P 10 ∧ fS P ρ (ρ * 10) kh) ∨
      (∃ kh, fH P d ρ kh ∧ 2 * kh = ρ * (2 * 4 + 13) ∧ fI P (4 + 9) ∧ fS P ρ kh (ρ * (4 + 9))) ∨
      (∃ kh, fH P d ρ kh ∧ 2 * kh = ρ * (2 * 9 + 5) ∧ fI P (9 + 5) ∧ fS P ρ kh (ρ * (9 + 5))) := by
  obtain ⟨s, h1, h2⟩ := F.exists_side (x := 12) (by linarith [F.start])
    (fun s hs => h12 ⟨s, by rw [hs]; norm_num⟩)
  rcases F.integer_point (m := 12) (by exact_mod_cast h1) (by exact_mod_cast h2) with
    ⟨a, c⟩ | ⟨hd, ⟨a, c⟩ | ⟨a, c⟩⟩ | ⟨hd, ⟨a, c⟩ | ⟨a, c⟩⟩ <;> push_cast at a c
  · exact Or.inl ⟨⟨s, by rw [a]; norm_num⟩, ⟨s + 1, by rw [c]; norm_num⟩, s, by push_cast; rw [a]; ring,
      by push_cast; rw [c]; ring⟩
  · obtain ⟨k, hk⟩ := F.natK (s + 1) (by rw [c]; norm_num)
    exact Or.inr (Or.inl ⟨k, ⟨s + 1, hk, hd⟩, F.nat_eq (j := 11) (c := 5 / 2) (by rw [hk, c]; ring) 5 (by norm_num),
      ⟨s, by rw [a]; norm_num⟩, s, by push_cast; rw [a]; ring, hk⟩)
  · obtain ⟨k, hk⟩ := F.natK (s + 1) (by rw [c]; norm_num)
    exact Or.inr (Or.inr (Or.inl ⟨k, ⟨s + 1, hk, hd⟩,
      F.nat_eq (j := 10) (c := 5 / 2) (by rw [hk, c]; ring) 5 (by norm_num),
      ⟨s, by rw [a]; norm_num⟩, s, by push_cast; rw [a]; ring, hk⟩))
  · obtain ⟨k, hk⟩ := F.natK s (by rw [a]; norm_num)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, ⟨s, hk, hd⟩,
      F.nat_eq (j := 4) (c := 13 / 2) (by rw [hk, a]; ring) 13 (by norm_num),
      ⟨s + 1, by rw [c]; norm_num⟩, s, hk, by push_cast; rw [c]; ring⟩)))
  · obtain ⟨k, hk⟩ := F.natK s (by rw [a]; norm_num)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, ⟨s, hk, hd⟩,
      F.nat_eq (j := 9) (c := 5 / 2) (by rw [hk, a]; ring) 5 (by norm_num),
      ⟨s + 1, by rw [c]; norm_num⟩, s, hk, by push_cast; rw [c]; ring⟩)))

/-- **The own mark is inside a 2-side** (positions 1 and 2 lost, read at 12): the side through the own mark is the
2-side `[11, 13]`. -/
theorem own_side {b : ℕ → ℂ} {q : ℝ} (W : Walk b ρ q (fI P) (fH P d ρ) (fS P ρ)) :
    fI P 11 ∧ fI P 13 ∧ fS P ρ (ρ * 11) (ρ * 13) := by
  rcases F.twelve (W.own 12 (by norm_num)) with h | ⟨kh, hh, hk, hj, hS⟩ | ⟨kh, hh, hk, hj, hS⟩ |
    ⟨kh, hh, hk, hj, hS⟩ | ⟨kh, hh, hk, hj, hS⟩
  · exact h
  · exact (W.not_pos_one_fwd hj hh hk hS (by norm_num)).elim
  · exact (W.not_pos_two_fwd hj hh hk hS (by norm_num)).elim
  · exact (W.not_pos_one_rev hh hj hk hS (by norm_num)).elim
  · exact (W.not_pos_two_rev hh hj hk hS (by norm_num)).elim

end FanSeq

end IdealPrime.Informal
