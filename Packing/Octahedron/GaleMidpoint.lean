import Packing.Octahedron.GaleOrderWeak
import Mathlib

/-!
# Lemma C3a in real form: rank bridge, midpoint feasibility, tied strata, (3.2f)

The finite Gale-order theorem is proved over enumerated rank patterns
(`strict_cells`, `weak_cells`).  This module applies it to real endpoint
data: `rankOf e` is the order pattern of six reals (the number of distinct
values below each), it lies in the enumeration (`ofFn_rankOf_mem_weakLists`),
and the (3.2d) minor signs in real form are `signReal c` times the rank
terms (`minorSign_eq`).  Hence a common nonzero link orientation forces the
cell's coordinate order of the three real intervals (`gale_order_real`).

With the endpoints `λ_{A_i/B_i} = p_i ± m_i/(4y_i - 1)` of (3.2c), the
coordinate order gives the midpoint order, and the checker's
midpoint-feasibility scenarios follow: after sorting `p 0 < p 1 < p 2` only
the cell `(neg = 1, +1)` survives (`sorted_cell`, paper (3.2e)); the
tied-lower stratum is empty (`tied_lower_empty`); the tied-upper stratum has
exactly the two cells `(1,+1)`, `(2,-1)` (`tied_upper_cells`); all three
midpoints cannot tie (`all_tied_impossible`).  The gap inequalities
`|a_2 - a_1| ≤ g_1` and (3.2f) `a_0 + a_1 < g_0` are the hypotheses of C4's
`fprime_lower_bound`.

Labels are 0-based: paper pairs 1,2,3 are pairs 0,1,2 here.
-/

namespace Packing.Octahedron

open Finset

noncomputable section

/-! ## The rank bridge -/

section rankBridge

/-- The rank of a value among the distinct values of `e`: the number of distinct values below it. -/
def valRank (e : Fin 6 → ℝ) (v : ℝ) : ℕ := ((Finset.univ.image e).filter (fun u => u < v)).card

/-- The order pattern of six reals. -/
def rankOf (e : Fin 6 → ℝ) (k : Fin 6) : ℕ := valRank e (e k)

theorem valRank_le_of_le (e : Fin 6 → ℝ) {v v' : ℝ} (h : v ≤ v') : valRank e v ≤ valRank e v' := by
  unfold valRank
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, lt_of_lt_of_le hu.2 h⟩

theorem valRank_lt_of_lt (e : Fin 6 → ℝ) {v v' : ℝ} (hv : v ∈ Finset.univ.image e) (h : v < v') :
    valRank e v < valRank e v' := by
  unfold valRank
  apply Finset.card_lt_card
  constructor
  · intro u hu
    simp only [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, lt_trans hu.2 h⟩
  · intro hsub
    have hmem : v ∈ (Finset.univ.image e).filter (fun u => u < v') := by
      simp only [Finset.mem_filter]; exact ⟨hv, h⟩
    have := hsub hmem
    simp at this

theorem valRank_le_iff (e : Fin 6 → ℝ) {v v' : ℝ} (hv' : v' ∈ Finset.univ.image e) :
    valRank e v ≤ valRank e v' ↔ v ≤ v' :=
  ⟨fun h => not_lt.mp (fun hlt => absurd h (not_le.mpr (valRank_lt_of_lt e hv' hlt))),
    valRank_le_of_le e⟩

theorem valRank_lt_iff (e : Fin 6 → ℝ) {v v' : ℝ} (hv : v ∈ Finset.univ.image e) :
    valRank e v < valRank e v' ↔ v < v' := by
  rw [lt_iff_not_ge, lt_iff_not_ge, valRank_le_iff e hv]

theorem mem_image_self (e : Fin 6 → ℝ) (k : Fin 6) : e k ∈ Finset.univ.image e :=
  Finset.mem_image_of_mem e (Finset.mem_univ k)

theorem rankOf_lt_iff (e : Fin 6 → ℝ) (k k' : Fin 6) : rankOf e k < rankOf e k' ↔ e k < e k' :=
  valRank_lt_iff e (mem_image_self e k)

theorem rankOf_le_iff (e : Fin 6 → ℝ) (k k' : Fin 6) : rankOf e k ≤ rankOf e k' ↔ e k ≤ e k' :=
  valRank_le_iff e (mem_image_self e k')

theorem rankOf_eq_iff (e : Fin 6 → ℝ) (k k' : Fin 6) : rankOf e k = rankOf e k' ↔ e k = e k' := by
  rw [le_antisymm_iff, le_antisymm_iff, rankOf_le_iff, rankOf_le_iff]

/-- The integer sign of a real number. -/
def signReal (t : ℝ) : ℤ := (SignType.sign t : ℤ)

theorem signReal_eq (t : ℝ) : signReal t = if 0 < t then 1 else if t < 0 then -1 else 0 := by
  unfold signReal
  rw [sign_apply]
  split_ifs <;> simp

theorem signReal_of_pos {t : ℝ} (h : 0 < t) : signReal t = 1 := by
  rw [signReal_eq, if_pos h]

theorem signReal_of_neg {t : ℝ} (h : t < 0) : signReal t = -1 := by
  rw [signReal_eq, if_neg (not_lt.mpr h.le), if_pos h]

theorem signReal_mul (s t : ℝ) : signReal (s * t) = signReal s * signReal t := by
  unfold signReal
  rw [sign_mul, SignType.coe_mul]

theorem signReal_intCast (z : ℤ) : signReal (z : ℝ) = signInt z := by
  rw [signReal_eq]
  unfold signInt
  simp only [Int.cast_pos, Int.cast_lt_zero]

theorem signInt_sub_rankOf (e : Fin 6 → ℝ) (k k' : Fin 6) :
    signInt ((rankOf e k : ℤ) - rankOf e k') = signReal (e k - e k') := by
  rw [signReal_eq]
  unfold signInt
  have h1 : (0 : ℤ) < (rankOf e k : ℤ) - rankOf e k' ↔ 0 < e k - e k' := by
    rw [sub_pos, sub_pos, Nat.cast_lt, rankOf_lt_iff]
  have h2 : (rankOf e k : ℤ) - rankOf e k' < 0 ↔ e k - e k' < 0 := by
    rw [sub_neg, sub_neg, Nat.cast_lt, rankOf_lt_iff]
  by_cases hp : 0 < e k - e k'
  · rw [if_pos (h1.mpr hp), if_pos hp]
  · rw [if_neg (fun h => hp (h1.mp h)), if_neg hp]
    by_cases hn : e k - e k' < 0
    · rw [if_pos (h2.mpr hn), if_pos hn]
    · rw [if_neg (fun h => hn (h2.mp h)), if_neg hn]

theorem rankOf_lt_card (e : Fin 6 → ℝ) (k : Fin 6) : rankOf e k < (Finset.univ.image e).card := by
  unfold rankOf valRank
  calc ((Finset.univ.image e).filter (fun u => u < e k)).card
      < ((Finset.univ.image e).filter (fun u => u < e k) ∪ {e k}).card := by
        apply Finset.card_lt_card
        constructor
        · exact Finset.subset_union_left
        · intro h
          have := h (Finset.mem_union_right _ (Finset.mem_singleton_self (e k)))
          simp at this
    _ ≤ (Finset.univ.image e).card := by
        apply Finset.card_le_card
        intro u hu
        rcases Finset.mem_union.mp hu with hu | hu
        · exact (Finset.mem_filter.mp hu).1
        · rw [Finset.mem_singleton.mp hu]; exact mem_image_self e k

theorem valRank_injOn (e : Fin 6 → ℝ) : Set.InjOn (valRank e) ↑(Finset.univ.image e) := by
  intro v hv v' hv' heq
  rcases lt_trichotomy v v' with h | h | h
  · exact absurd heq (ne_of_lt (valRank_lt_of_lt e hv h))
  · exact h
  · exact absurd heq.symm (ne_of_lt (valRank_lt_of_lt e hv' h))

theorem image_rankOf_eq_range (e : Fin 6 → ℝ) :
    Finset.univ.image (rankOf e) = Finset.range (Finset.univ.image e).card := by
  have himg : Finset.univ.image (rankOf e) = (Finset.univ.image e).image (valRank e) := by
    rw [Finset.image_image]; rfl
  apply Finset.eq_of_subset_of_card_le
  · intro n hn
    rcases Finset.mem_image.mp hn with ⟨k, _, rfl⟩
    exact Finset.mem_range.mpr (rankOf_lt_card e k)
  · rw [Finset.card_range, himg, Finset.card_image_of_injOn (valRank_injOn e)]

/-- Completeness of the word enumeration. -/
theorem mem_wordsBelow (k : ℕ) : ∀ (n : ℕ) (l : List ℕ), l.length = n → (∀ a ∈ l, a < k) →
    l ∈ wordsBelow k n
  | 0, l, hl, _ => by
      cases l with
      | nil => simp [wordsBelow]
      | cons a t => simp at hl
  | n + 1, l, hl, hk => by
      cases l with
      | nil => simp at hl
      | cons a t =>
        have hlen : t.length = n := by simpa using hl
        have ht := mem_wordsBelow k n t hlen (fun b hb => hk b (List.mem_cons_of_mem a hb))
        simp only [wordsBelow, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨t, ht, a, hk a (by simp), rfl⟩

theorem card_image_pos (e : Fin 6 → ℝ) : 1 ≤ (Finset.univ.image e).card :=
  Finset.card_pos.mpr ⟨e 0, mem_image_self e 0⟩

theorem card_image_le_six (e : Fin 6 → ℝ) : (Finset.univ.image e).card ≤ 6 :=
  le_trans Finset.card_image_le (by simp)

theorem mem_ofFn_rankOf (e : Fin 6 → ℝ) (a : ℕ) :
    a ∈ List.ofFn (rankOf e) ↔ a < (Finset.univ.image e).card := by
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨k, rfl⟩; exact rankOf_lt_card e k
  · intro ha
    have : a ∈ Finset.univ.image (rankOf e) := by
      rw [image_rankOf_eq_range]; exact Finset.mem_range.mpr ha
    rcases Finset.mem_image.mp this with ⟨k, _, hk⟩
    exact ⟨k, hk⟩

/-- Every order pattern of six reals is in the weak enumeration. -/
theorem ofFn_rankOf_mem_weakLists (e : Fin 6 → ℝ) : List.ofFn (rankOf e) ∈ weakLists := by
  have hm1 := card_image_pos e
  have hm6 := card_image_le_six e
  simp only [weakLists, List.mem_flatMap, List.mem_range, List.mem_filter]
  refine ⟨(Finset.univ.image e).card - 1, by omega, ?_, ?_⟩
  · have hsub : (Finset.univ.image e).card - 1 + 1 = (Finset.univ.image e).card := by omega
    rw [hsub]
    apply mem_wordsBelow _ 6 _ (by simp)
    intro a ha
    exact (mem_ofFn_rankOf e a).mp ha
  · have hsub : (Finset.univ.image e).card - 1 + 1 = (Finset.univ.image e).card := by omega
    rw [hsub]
    unfold usesAll
    simp only [List.all_eq_true, List.mem_range, List.contains_iff_mem]
    intro a ha
    exact (mem_ofFn_rankOf e a).mpr ha

theorem rankOfList_ofFn (f : Fin 6 → ℕ) : rankOfList (List.ofFn f) = f := by
  funext k
  unfold rankOfList
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- The weak Gale-order theorem for real endpoint data. -/
theorem weak_cells_real (e : Fin 6 → ℝ) (neg : Fin 3) (h : commonSign (rankOf e) neg ≠ 0) :
    let d := cellDir neg (commonSign (rankOf e) neg)
    weakDir (rankOf e) d.1 d.2.1 d.2.2 := by
  have := weak_cells (List.ofFn (rankOf e)) (ofFn_rankOf_mem_weakLists e) neg
  rw [rankOfList_ofFn] at this
  exact this h

end rankBridge

/-! ## The (3.2d) link signs in real form -/

section linkSigns

variable (c : ℝ) (y : Fin 3 → ℝ) (lam : Fin 6 → ℝ)

/-- The (3.2d) sign of the complementary minor of the consecutive triple at link vertex `k`
omitting the corner `octLinkFin k (j + 2)`. -/
def minorSign (k : Fin 6) (j : Fin 4) : ℤ :=
  signReal (c * parityEps k j * y (pairFin k) * y (pairFin (octLinkFin k (j + 2))) *
    (lam (octLinkFin k (j + 2)) - lam (oppFin k)))

/-- The sum of the four minor signs of a link. -/
def realLinkSum (k : Fin 6) : ℤ :=
  minorSign c y lam k 0 + minorSign c y lam k 1 + minorSign c y lam k 2 + minorSign c y lam k 3

/-- Exactly the pair `neg` has negative `y`. -/
def GaleSigns (neg : Fin 3) (y : Fin 3 → ℝ) : Prop := y neg < 0 ∧ ∀ i, i ≠ neg → 0 < y i

/-- All six links have positive sums, or all have negative sums. -/
def CommonOrientation : Prop :=
  (∀ k, 0 < realLinkSum c y lam k) ∨ (∀ k, realLinkSum c y lam k < 0)

theorem signReal_y {neg : Fin 3} {y : Fin 3 → ℝ} (hy : GaleSigns neg y) (i : Fin 3) :
    signReal (y i) = ySign neg i := by
  unfold ySign
  by_cases hi : i = neg
  · rw [if_pos hi, hi]; exact signReal_of_neg hy.1
  · rw [if_neg hi]; exact signReal_of_pos (hy.2 i hi)

theorem signInt_parityEps (k : Fin 6) (j : Fin 4) : signInt (parityEps k j) = parityEps k j := by
  revert k j; decide

theorem minorSign_eq {neg : Fin 3} (hy : GaleSigns neg y) (k : Fin 6) (j : Fin 4) :
    minorSign c y lam k j = signReal c * linkTerm (rankOf lam) neg k j := by
  unfold minorSign linkTerm
  rw [signReal_mul, signReal_mul, signReal_mul, signReal_mul, signReal_intCast, signInt_parityEps,
    signReal_y hy, signReal_y hy, ← signInt_sub_rankOf]
  ring

theorem realLinkSum_eq {neg : Fin 3} (hy : GaleSigns neg y) (k : Fin 6) :
    realLinkSum c y lam k = signReal c * linkSum (rankOf lam) neg k := by
  unfold realLinkSum linkSum
  rw [minorSign_eq c y lam hy, minorSign_eq c y lam hy, minorSign_eq c y lam hy, minorSign_eq c y lam hy]
  ring

theorem commonSign_values (r : Fin 6 → ℕ) (neg : Fin 3) :
    commonSign r neg = 1 ∨ commonSign r neg = -1 ∨ commonSign r neg = 0 := by
  unfold commonSign
  split_ifs <;> simp

theorem signReal_ne_zero {c : ℝ} (hc : c ≠ 0) : signReal c ≠ 0 := by
  rcases lt_or_gt_of_ne hc with h | h
  · rw [signReal_of_neg h]; decide
  · rw [signReal_of_pos h]; decide

theorem commonSign_eq_of_pos {neg : Fin 3} (hc : c ≠ 0) (hy : GaleSigns neg y)
    (hpos : ∀ k, 0 < realLinkSum c y lam k) : commonSign (rankOf lam) neg = signReal c := by
  have hs : ∀ k, realLinkSum c y lam k = signReal c * linkSum (rankOf lam) neg k :=
    realLinkSum_eq c y lam hy
  unfold commonSign
  rcases lt_or_gt_of_ne hc with hneg | hposc
  · have h1 : signReal c = -1 := signReal_of_neg hneg
    have hall : ∀ k, linkSum (rankOf lam) neg k < 0 := fun k => by
      have := hpos k; rw [hs k, h1] at this; linarith
    rw [if_neg, if_pos]
    · exact h1.symm
    · simpa using hall
    · simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies, not_forall]
      exact ⟨0, not_lt.mpr (hall 0).le⟩
  · have h1 : signReal c = 1 := signReal_of_pos hposc
    have hall : ∀ k, 0 < linkSum (rankOf lam) neg k := fun k => by
      have := hpos k; rw [hs k, h1] at this; linarith
    rw [if_pos]
    · exact h1.symm
    · simpa using hall

theorem commonSign_eq_of_neg {neg : Fin 3} (hc : c ≠ 0) (hy : GaleSigns neg y)
    (hneg : ∀ k, realLinkSum c y lam k < 0) : commonSign (rankOf lam) neg = -signReal c := by
  have hs : ∀ k, realLinkSum c y lam k = signReal c * linkSum (rankOf lam) neg k :=
    realLinkSum_eq c y lam hy
  unfold commonSign
  rcases lt_or_gt_of_ne hc with hnegc | hposc
  · have h1 : signReal c = -1 := signReal_of_neg hnegc
    have hall : ∀ k, 0 < linkSum (rankOf lam) neg k := fun k => by
      have := hneg k; rw [hs k, h1] at this; linarith
    rw [if_pos]
    · rw [h1]; decide
    · simpa using hall
  · have h1 : signReal c = 1 := signReal_of_pos hposc
    have hall : ∀ k, linkSum (rankOf lam) neg k < 0 := fun k => by
      have := hneg k; rw [hs k, h1] at this; linarith
    rw [if_neg, if_pos]
    · rw [h1]
    · simpa using hall
    · simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies, not_forall]
      exact ⟨0, not_lt.mpr (hall 0).le⟩

theorem commonSign_ne_zero_of_orientation {neg : Fin 3} (hc : c ≠ 0) (hy : GaleSigns neg y)
    (hor : CommonOrientation c y lam) : commonSign (rankOf lam) neg ≠ 0 := by
  rcases hor with hpos | hneg
  · rw [commonSign_eq_of_pos c y lam hc hy hpos]; exact signReal_ne_zero hc
  · rw [commonSign_eq_of_neg c y lam hc hy hneg]; exact neg_ne_zero.mpr (signReal_ne_zero hc)

end linkSigns

/-! ## The coordinate order in real form -/

section realOrder

variable (lam : Fin 6 → ℝ)

/-- The lower and upper endpoints of the interval of pair `i`. -/
def Lreal (i : Fin 3) : ℝ := min (lam (labelA i)) (lam (labelB i))
def Ureal (i : Fin 3) : ℝ := max (lam (labelA i)) (lam (labelB i))

theorem Lreal_mem_image (i : Fin 3) : Lreal lam i ∈ Finset.univ.image lam := by
  unfold Lreal
  rcases min_choice (lam (labelA i)) (lam (labelB i)) with h | h <;> rw [h] <;> exact mem_image_self lam _

theorem Ureal_mem_image (i : Fin 3) : Ureal lam i ∈ Finset.univ.image lam := by
  unfold Ureal
  rcases max_choice (lam (labelA i)) (lam (labelB i)) with h | h <;> rw [h] <;> exact mem_image_self lam _

theorem valRank_monotone (e : Fin 6 → ℝ) : Monotone (valRank e) := fun _ _ h => valRank_le_of_le e h

theorem lowerKey_rankOf (i : Fin 3) : lowerKey (rankOf lam) i = valRank lam (Lreal lam i) := by
  unfold lowerKey rankOf Lreal
  rw [(valRank_monotone lam).map_min]

theorem upperKey_rankOf (i : Fin 3) : upperKey (rankOf lam) i = valRank lam (Ureal lam i) := by
  unfold upperKey rankOf Ureal
  rw [(valRank_monotone lam).map_max]

theorem lowerKey_rankOf_le_iff (a b : Fin 3) :
    lowerKey (rankOf lam) a ≤ lowerKey (rankOf lam) b ↔ Lreal lam a ≤ Lreal lam b := by
  rw [lowerKey_rankOf, lowerKey_rankOf, valRank_le_iff lam (Lreal_mem_image lam b)]

theorem upperKey_rankOf_le_iff (a b : Fin 3) :
    upperKey (rankOf lam) a ≤ upperKey (rankOf lam) b ↔ Ureal lam a ≤ Ureal lam b := by
  rw [upperKey_rankOf, upperKey_rankOf, valRank_le_iff lam (Ureal_mem_image lam b)]

/-- Weak coordinatewise order `a ⪯ b ⪯ c` of the three real intervals. -/
def RealDir (a b c : Fin 3) : Prop :=
  Lreal lam a ≤ Lreal lam b ∧ Lreal lam b ≤ Lreal lam c ∧ Ureal lam a ≤ Ureal lam b ∧ Ureal lam b ≤ Ureal lam c

theorem weakDir_rankOf_iff (a b c : Fin 3) : weakDir (rankOf lam) a b c ↔ RealDir lam a b c := by
  unfold weakDir RealDir
  rw [lowerKey_rankOf_le_iff, lowerKey_rankOf_le_iff, upperKey_rankOf_le_iff, upperKey_rankOf_le_iff]

/-- Lemma C3a in real form: a common nonzero link orientation forces the cell's coordinate order. -/
theorem gale_order_real (c : ℝ) (y : Fin 3 → ℝ) {neg : Fin 3} (hc : c ≠ 0) (hy : GaleSigns neg y)
    (hor : CommonOrientation c y lam) :
    let d := cellDir neg (commonSign (rankOf lam) neg)
    RealDir lam d.1 d.2.1 d.2.2 := by
  have h := weak_cells_real lam neg (commonSign_ne_zero_of_orientation c y lam hc hy hor)
  exact (weakDir_rankOf_iff lam _ _ _).mp h

end realOrder

/-! ## The endpoints (3.2c), midpoints, and the feasibility scenarios -/

section midpoints

variable (p m y : Fin 3 → ℝ)

/-- The endpoints `λ_{A_i} = p_i + m_i/(4y_i - 1)`, `λ_{B_i} = p_i - m_i/(4y_i - 1)`. -/
def lamOf : Fin 6 → ℝ := fun k =>
  p (pairFin k) + (if (octFinEquiv.symm k).2 then -1 else 1) * (m (pairFin k) / (4 * y (pairFin k) - 1))

theorem lamOf_A (i : Fin 3) : lamOf p m y (labelA i) = p i + m i / (4 * y i - 1) := by
  simp [lamOf, labelA, pairFin, OctVertex.A]

theorem lamOf_B (i : Fin 3) : lamOf p m y (labelB i) = p i - m i / (4 * y i - 1) := by
  simp [lamOf, labelB, pairFin, OctVertex.B, sub_eq_add_neg]

/-- The half-width `a_i = |m_i/(4y_i - 1)|`. -/
def halfWidth (i : Fin 3) : ℝ := |m i / (4 * y i - 1)|

theorem Lreal_lamOf (i : Fin 3) : Lreal (lamOf p m y) i = p i - halfWidth m y i := by
  unfold Lreal halfWidth
  rw [lamOf_A, lamOf_B]
  rcases le_or_gt 0 (m i / (4 * y i - 1)) with h | h
  · rw [min_eq_right (by linarith), abs_of_nonneg h]
  · rw [min_eq_left (by linarith), abs_of_neg h]; ring

theorem Ureal_lamOf (i : Fin 3) : Ureal (lamOf p m y) i = p i + halfWidth m y i := by
  unfold Ureal halfWidth
  rw [lamOf_A, lamOf_B]
  rcases le_or_gt 0 (m i / (4 * y i - 1)) with h | h
  · rw [max_eq_left (by linarith), abs_of_nonneg h]
  · rw [max_eq_right (by linarith), abs_of_neg h]; ring

theorem midpoint_le_of_le (lam : Fin 6 → ℝ) {a b : Fin 3} (hL : Lreal lam a ≤ Lreal lam b)
    (hU : Ureal lam a ≤ Ureal lam b) : Lreal lam a + Ureal lam a ≤ Lreal lam b + Ureal lam b := by
  linarith

theorem p_le_of_realDir {a b c : Fin 3} (h : RealDir (lamOf p m y) a b c) : p a ≤ p b ∧ p b ≤ p c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [Lreal_lamOf, Lreal_lamOf] at h1 h2
  rw [Ureal_lamOf, Ureal_lamOf] at h3 h4
  constructor <;> linarith

/-- The affine equations (3.2a). -/
def Affine : Prop := y 0 + y 1 + y 2 = 1 / 2 ∧ p 0 * y 0 + p 1 * y 1 + p 2 * y 2 = 0

theorem cellDir_val (neg : Fin 3) (s : ℤ) :
    cellDir neg s = if s = 1 then (![(2, 0, 1), (0, 1, 2), (1, 2, 0)] : Fin 3 → Fin 3 × Fin 3 × Fin 3) neg
      else (![(1, 0, 2), (2, 1, 0), (0, 2, 1)] : Fin 3 → Fin 3 × Fin 3 × Fin 3) neg := rfl

/-- After sorting, only the cell `(neg = 1, +1)` survives: paper (3.2e). -/
theorem sorted_cell (c : ℝ) {neg : Fin 3} (hc : c ≠ 0) (hy : GaleSigns neg y)
    (hor : CommonOrientation c y (lamOf p m y)) (h01 : p 0 < p 1) (h12 : p 1 < p 2) :
    neg = 1 ∧ commonSign (rankOf (lamOf p m y)) 1 = 1 ∧ RealDir (lamOf p m y) 0 1 2 := by
  have hne := commonSign_ne_zero_of_orientation c y (lamOf p m y) hc hy hor
  have hdir := gale_order_real (lamOf p m y) c y hc hy hor
  rcases commonSign_values (rankOf (lamOf p m y)) neg with hs | hs | hs
  · rw [hs] at hdir
    fin_cases neg
    · simp [cellDir] at hdir; have := p_le_of_realDir p m y hdir; linarith [this.1, this.2]
    · simp [cellDir] at hdir; exact ⟨rfl, hs, hdir⟩
    · simp [cellDir] at hdir; have := p_le_of_realDir p m y hdir; linarith [this.1, this.2]
  · rw [hs] at hdir
    fin_cases neg
    · simp [cellDir] at hdir; have := p_le_of_realDir p m y hdir; linarith [this.1, this.2]
    · simp [cellDir] at hdir; have := p_le_of_realDir p m y hdir; linarith [this.1, this.2]
    · simp [cellDir] at hdir; have := p_le_of_realDir p m y hdir; linarith [this.1, this.2]
  · exact absurd hs hne

/-- In the sorted cell the link orientation and the global factor have the same sign. -/
theorem sorted_orientation (c : ℝ) {neg : Fin 3} (hc : c ≠ 0) (hy : GaleSigns neg y)
    (hor : CommonOrientation c y (lamOf p m y)) (h01 : p 0 < p 1) (h12 : p 1 < p 2) :
    (∀ k, 0 < realLinkSum c y (lamOf p m y) k) ↔ 0 < c := by
  obtain ⟨hneg, hs, _⟩ := sorted_cell p m y c hc hy hor h01 h12
  subst hneg
  constructor
  · intro hpos
    have := commonSign_eq_of_pos c y (lamOf p m y) hc hy hpos
    rw [hs] at this
    rcases lt_or_gt_of_ne hc with h | h
    · rw [signReal_of_neg h] at this; exact absurd this (by decide)
    · exact h
  · intro hposc
    rcases hor with hpos | hneg'
    · exact hpos
    · have := commonSign_eq_of_neg c y (lamOf p m y) hc hy hneg'
      rw [hs, signReal_of_pos hposc] at this
      exact absurd this (by decide)

theorem tied_lower_y2 (h : p 0 = p 1) (ha : Affine p y) : y 2 * (p 2 - p 0) = -(p 0) / 2 := by
  obtain ⟨h1, h2⟩ := ha
  rw [← h] at h2
  linear_combination h2 - p 0 * h1

theorem tied_lower_neg {neg : Fin 3} (h : p 0 = p 1) (h12 : p 1 < p 2) (hp : 0 < p 0)
    (ha : Affine p y) (hy : GaleSigns neg y) : neg = 2 := by
  have hy2 := tied_lower_y2 p y h ha
  by_contra hne
  have hpos := hy.2 2 (fun h' => hne h'.symm)
  have hg : 0 < p 2 - p 0 := by linarith
  have : 0 < y 2 * (p 2 - p 0) := mul_pos hpos hg
  linarith

/-- The tied-lower stratum is empty. -/
theorem tied_lower_empty (c : ℝ) {neg : Fin 3} (h : p 0 = p 1) (h12 : p 1 < p 2) (hp : 0 < p 0)
    (ha : Affine p y) (hy : GaleSigns neg y) (hc : c ≠ 0) :
    ¬ CommonOrientation c y (lamOf p m y) := by
  intro hor
  have hneg := tied_lower_neg p y h h12 hp ha hy
  subst hneg
  have hne := commonSign_ne_zero_of_orientation c y (lamOf p m y) hc hy hor
  have hdir := gale_order_real (lamOf p m y) c y hc hy hor
  rcases commonSign_values (rankOf (lamOf p m y)) 2 with hs | hs | hs
  · rw [hs] at hdir; simp [cellDir] at hdir; have := p_le_of_realDir p m y hdir; linarith [this.1, this.2]
  · rw [hs] at hdir; simp [cellDir] at hdir; have := p_le_of_realDir p m y hdir; linarith [this.1, this.2]
  · exact hne hs

theorem tied_upper_y0 (h : p 1 = p 2) (ha : Affine p y) : y 0 * (p 2 - p 0) = p 2 / 2 := by
  obtain ⟨h1, h2⟩ := ha
  rw [h] at h2
  linear_combination p 2 * h1 - h2

theorem tied_upper_sum (h : p 1 = p 2) (ha : Affine p y) : (y 1 + y 2) * (p 2 - p 0) = -(p 0) / 2 := by
  obtain ⟨h1, h2⟩ := ha
  rw [h] at h2
  linear_combination h2 - p 0 * h1

/-- The tied-upper stratum has exactly the cells `(1,+1)` and `(2,-1)`. -/
theorem tied_upper_cells (c : ℝ) {neg : Fin 3} (hc : c ≠ 0) (hy : GaleSigns neg y)
    (hor : CommonOrientation c y (lamOf p m y)) (h01 : p 0 < p 1) (h12 : p 1 = p 2) :
    (neg = 1 ∧ commonSign (rankOf (lamOf p m y)) 1 = 1) ∨
      (neg = 2 ∧ commonSign (rankOf (lamOf p m y)) 2 = -1) := by
  have hne := commonSign_ne_zero_of_orientation c y (lamOf p m y) hc hy hor
  have hdir := gale_order_real (lamOf p m y) c y hc hy hor
  rcases commonSign_values (rankOf (lamOf p m y)) neg with hs | hs | hs
  · rw [hs] at hdir
    fin_cases neg
    · simp [cellDir] at hdir; have := p_le_of_realDir p m y hdir; linarith [this.1, this.2]
    · exact Or.inl ⟨rfl, hs⟩
    · simp [cellDir] at hdir; have := p_le_of_realDir p m y hdir; linarith [this.1, this.2]
  · rw [hs] at hdir
    fin_cases neg
    · simp [cellDir] at hdir; have := p_le_of_realDir p m y hdir; linarith [this.1, this.2]
    · simp [cellDir] at hdir; have := p_le_of_realDir p m y hdir; linarith [this.1, this.2]
    · exact Or.inr ⟨rfl, hs⟩
  · exact absurd hs hne

theorem all_tied_impossible (h01 : p 0 = p 1) (h12 : p 1 = p 2) (ha : Affine p y) : p 0 = 0 := by
  obtain ⟨h1, h2⟩ := ha
  rw [← h12, ← h01] at h2
  linear_combination 2 * (h2 - p 0 * h1)

/-- With positive midpoints the all-tied stratum is empty. -/
theorem all_tied_false (h01 : p 0 = p 1) (h12 : p 1 = p 2) (hp : 0 < p 0) : ¬ Affine p y := fun ha => by
  have := all_tied_impossible p y h01 h12 ha
  linarith

end midpoints

/-! ## The gap inequalities for C4 -/

section gaps

variable (p m y : Fin 3 → ℝ)

/-- `|a_2 - a_1| ≤ g_1` from the coordinate order (paper: "which is (3.2e)"). -/
theorem abs_halfWidth_sub_le (h : RealDir (lamOf p m y) 0 1 2) :
    |halfWidth m y 2 - halfWidth m y 1| ≤ p 2 - p 1 := by
  obtain ⟨_, h2, _, h4⟩ := h
  rw [Lreal_lamOf, Lreal_lamOf] at h2
  rw [Ureal_lamOf, Ureal_lamOf] at h4
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem affine_identity (ha : Affine p y) : (p 1 - p 0) * y 0 = (p 2 - p 1) * y 2 + p 1 / 2 := by
  obtain ⟨h1, h2⟩ := ha
  linear_combination p 1 * h1 - h2

/-- `t_0 = 4y_0 - 1 > (p_0 + p_2)/g_0`. -/
theorem affine_t0_bound (ha : Affine p y) (h01 : p 0 < p 1) (h12 : p 1 < p 2) (hy2 : 1 / 4 < y 2) :
    (p 0 + p 2) / (p 1 - p 0) < 4 * y 0 - 1 := by
  have hid := affine_identity p y ha
  have hg : 0 < p 1 - p 0 := by linarith
  rw [div_lt_iff₀ hg]
  nlinarith [mul_lt_mul_of_pos_right hy2 (by linarith : (0 : ℝ) < p 2 - p 1)]

/-- `T_1 = 1 - 4y_1 > (p_1 + p_2)/g_0`. -/
theorem affine_T1_bound (ha : Affine p y) (h01 : p 0 < p 1) (h12 : p 1 < p 2) (hy2 : 1 / 4 < y 2) :
    (p 1 + p 2) / (p 1 - p 0) < 1 - 4 * y 1 := by
  have hid := affine_identity p y ha
  have h1 := ha.1
  have hg : 0 < p 1 - p 0 := by linarith
  rw [div_lt_iff₀ hg]
  have hy1 : y 1 = 1 / 2 - y 0 - y 2 := by linarith
  rw [hy1]
  nlinarith [mul_lt_mul_of_pos_right hy2 (by linarith : (0 : ℝ) < p 2 - p 0)]

/-- The metric inequality `|m_i| < p_i - √2` from `q_A, q_B > 1`. -/
theorem metric_abs_lt (qA qB : ℝ) (hA : 1 < qA) (hB : 1 < qB) :
    |(qA - qB) / Real.sqrt 2| < (qA + qB) / Real.sqrt 2 - Real.sqrt 2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hrhs : (qA + qB) / Real.sqrt 2 - Real.sqrt 2 = (qA + qB - 2) / Real.sqrt 2 := by
    field_simp
    linarith [h2]
  rw [hrhs, abs_div, abs_of_pos hs, div_lt_div_iff_of_pos_right hs, abs_lt]
  constructor <;> linarith

theorem fraction_lt_half (a P : ℝ) (ha : 0 < a) (haP : a ≤ P) : (a - Real.sqrt 2) / (a + P) < 1 / 2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem halfWidth_lt_half_gap (mi pi P t g : ℝ) (hm : |mi| < pi - Real.sqrt 2) (hP : pi ≤ P)
    (hg : 0 < g) (ht : (pi + P) / g < t) : |mi / t| < g / 2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpi : 0 < pi := by linarith [abs_nonneg mi]
  have hpP : 0 < pi + P := by linarith
  have ht0 : 0 < t := lt_trans (div_pos hpP hg) ht
  rw [abs_div, abs_of_pos ht0, div_lt_iff₀ ht0]
  have hfrac := fraction_lt_half pi P hpi hP
  rw [div_lt_iff₀ hpP] at hfrac
  have hgt : (pi + P) < t * g := by rwa [div_lt_iff₀ hg] at ht
  nlinarith [abs_nonneg mi]

/-- Paper (3.2f): `a_0 + a_1 < g_0`. -/
theorem gap_3_2f (ha : Affine p y) (h01 : p 0 < p 1) (h12 : p 1 < p 2) (hy2 : 1 / 4 < y 2)
    (hm0 : |m 0| < p 0 - Real.sqrt 2)
    (hm1 : |m 1| < p 1 - Real.sqrt 2) : halfWidth m y 0 + halfWidth m y 1 < p 1 - p 0 := by
  have hg : 0 < p 1 - p 0 := by linarith
  have ht0 := affine_t0_bound p y ha h01 h12 hy2
  have hT1 := affine_T1_bound p y ha h01 h12 hy2
  have ha0 : halfWidth m y 0 < (p 1 - p 0) / 2 :=
    halfWidth_lt_half_gap (m 0) (p 0) (p 2) (4 * y 0 - 1) (p 1 - p 0) hm0 (by linarith) hg ht0
  have ha1 : halfWidth m y 1 < (p 1 - p 0) / 2 := by
    have hw : halfWidth m y 1 = |m 1 / (1 - 4 * y 1)| := by
      unfold halfWidth
      rw [show (4 * y 1 - 1) = -(1 - 4 * y 1) by ring, div_neg, abs_neg]
    rw [hw]
    exact halfWidth_lt_half_gap (m 1) (p 1) (p 2) (1 - 4 * y 1) (p 1 - p 0) hm1 (by linarith) hg hT1
  linarith

end gaps

end

end Packing.Octahedron
