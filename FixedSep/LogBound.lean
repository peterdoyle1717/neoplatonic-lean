import FixedSep.LatGreen

/-!
# E1b part 2, packet 7b: the logarithmic bound, nw113 (15) and (16)

The second half of step 4 of `notes/e1-trial/PLAN.md` §3 (nw113 §3, the flow under (14), (15) and (16);
`E1B2-PLAN.md` §3 item 7, with the math desk's check (c) of that plan). The Pólya-urn flow to depth `T` sends from
each point `(i, k)`, `i, k ≥ 0`, `i + k < T`, the share `(i + 1)/((i + k + 1)(i + k + 2))` along `ustep 0 = (1, 0)`
and `(k + 1)/((i + k + 1)(i + k + 2))` along `ustep 1 = (0, 1)` (`pshare`, `polyaAt`); its divergence is `δ₀` less
the uniform distribution `1/(T + 1)` on the level `i + k = T` (`latDiv_polyaAt`). For `D = a + b ≥ 1`, `logFlow a b`
is the Pólya flow from `0` to the level `D² + D`, less the Pólya flow from `(a, b)` to the same level, plus a join
along that level line in direction `ustep 5 = (1, −1)`, its current the difference of the two uniform distributions'
masses at or before each point (`joinCur`, `joinFlow`). Its divergence is `δ₀ − δ_{(a, b)}` on all of `ℤ²`
(`latDiv_logFlow`); it vanishes off the box `[0, D² + D]²` (`logBox`); each edge carries it one way only
(`logFlow_hF1`: both Pólya flows on the outward steps, the join along the level); and its energy is at most
`2 H_{D² + D} + 2 H_{D²} + 1 ≤ 10 + 8 log(1 + D)` (`finsum_logFlow_sq_le`): the Pólya flow's energy at a point
of the level `l` is at most `1/(l + 1) − 1/(l + 2)`, which telescopes along each column `i` to at most `1/(i + 1)`,
so to depth `T` the energy is at most `H_T ≤ 1 + log T`; and the join's current is at most `D/(D² + D + 1)` on
`D² + D` edges.

nw113 (15) (`sub_apex_le_log`): for part 1's finite rows at `d = 4, 5` and every label `(k, a, b)` with `1 ≤ a`,
`0 ≤ x(k, a, b) − x(apex) ≤ K_d (10 + 8 log(1 + a + b))`, `K_d = (12π/d − 2π)/sin (gapOf d)`, by packet 7a's
`sub_apex_le_flowEnergy` with this flow. nw113 (16): the same bound for every limit of such rows at a label
(`le_log_of_tendsto`), so for the limit rows of `exists_tendsto_isLimitRow` (`exists_tendsto_isLimitRow_le`)
and for part 1's limit rows (`exists_isLimitRow_le`).

Departures from nw113 §3, all the plan's: a lattice flow supported in the box `[0, D² + D]²` (the desk's check (c)),
not smooth radial fields of radius `C|x|` integrated over Voronoi interfaces, harmless since packet 7a lets the flow
leave the disk; explicit constants, `10 + 8 log(1 + a + b)` for `C log(2 + |x|)`; and, as in packet 7a, no rotation
of flows, and every label, not only those in the disk. In the proof only: the Pólya flow's energy to depth `T`
bounded by `H_T`, not by the check's `(2/3) H_T`, and the join's current by `D/(D² + D + 1)`, not `1/D`.

The math desk's note 1 on E1c's plan (its `e` is E1c's error, not an energy here): E1c's departures from fixed-base §4
make the cones' share of `e` `O(K^{−1/4} log³K)`, not the proof's `K^{−1/2} log³K`, so the Lean proof gives `e → 0`,
not the proof's rate.

* `pshare`, `polyaAt`, `pshare_add_pshare`, `pshare_sub_one`, `latDiv_polyaAt_eq`, `polya_arith`, `polya_arith_top`,
  `latDiv_polyaAt`: the Pólya flow from `0`;
* `latDiv_add`, `latDiv_sub`, `polyaFlow`, `latDiv_polyaFlow`: from any point;
* `clampZ`, `clampZ_succ_sub`, `joinCur`, `joinCur_sub`, `joinFlow`, `latDiv_joinFlow`: the join;
* `logFlow`, `latDiv_logFlow`: the flow from `0` to `(a, b)`;
* `natPt`, `sum_polyaAt_sq`, `pshare_sq_add_le`, `sum_polyaAt_sq_le`, `polyaAt_eq_zero`, `finsum_polyaAt_sq_le`,
  `finsum_polyaFlow_sq`: the Pólya flow's energy;
* `joinCur_eq_zero_of_neg`, `joinCur_eq_zero_of_ge`, `abs_joinCur_le`, `sum_joinFlow_sq`, `linePt`,
  `joinFlow_eq_zero`, `finsum_joinFlow_sq_le`: the join's energy;
* `logFlow_sq_le`, `logBox`, `logFlow_parts_eq_zero`, `finite_support_logFlow`, `logFlow_hF1`,
  `finsum_logFlow_sq_le`: the flow's support, direction and energy;
* `sub_apex_le_log`, `le_log_of_tendsto`, `exists_tendsto_isLimitRow_le`, `exists_isLimitRow_le`: nw113 (15) and
  (16).
-/

set_option autoImplicit false

namespace FixedSep.LogBound

noncomputable section

open FixedSep Seam LatDev CornerRow LatLift AvgOp LatGreen FinLimit Fin.NatCast
open Filter Topology
open scoped Real

/-- The share the point `(i, k)` of the Pólya flow sends along `ustep 0`. -/
def pshare (i k : ℤ) : ℝ := ((i : ℝ) + 1) / (((i : ℝ) + k + 1) * ((i : ℝ) + k + 2))

/-- The Pólya-urn flow from `0` to depth `T`. -/
def polyaAt (T : ℕ) (q : ℤ × ℤ) (j : Fin 6) : ℝ :=
  if 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 < T then
    if j = 0 then pshare q.1 q.2 else if j = 1 then pshare q.2 q.1 else 0
  else 0

theorem pshare_add_pshare {i k : ℤ} (hi : 0 ≤ i) (hk : 0 ≤ k) :
    pshare i k + pshare k i = 1 / ((i : ℝ) + k + 1) := by
  have h1 : (0 : ℝ) < (i : ℝ) + k + 1 := by exact_mod_cast (show (0 : ℤ) < i + k + 1 by omega)
  have h2 : (0 : ℝ) < (i : ℝ) + k + 2 := by linarith
  unfold pshare
  rw [show (k : ℝ) + i = i + k by ring]
  field_simp
  ring

theorem pshare_sub_one (i k : ℤ) :
    pshare (i - 1) k = (i : ℝ) / (((i : ℝ) + k) * ((i : ℝ) + k + 1)) := by
  unfold pshare
  push_cast
  congr 1 <;> ring

theorem latDiv_polyaAt_eq (T : ℕ) (i k : ℤ) :
    latDiv (polyaAt T) (i, k) =
      polyaAt T (i, k) 0 + polyaAt T (i, k) 1 - polyaAt T (i - 1, k) 0 - polyaAt T (i, k - 1) 1 := by
  simp only [latDiv, Fin.sum_univ_six]
  simp [polyaAt, ustep, sub_eq_add_neg]

theorem polya_arith {x y : ℝ} (hxy : 0 < x + y) :
    1 / (x + y + 1) - x / ((x + y) * (x + y + 1)) - y / ((y + x) * (y + x + 1)) = 0 := by
  rw [show y + x = x + y by ring]
  have h1 : x + y + 1 ≠ 0 := by linarith
  have h2 : x + y ≠ 0 := hxy.ne'
  field_simp
  ring

theorem polya_arith_top {x y t : ℝ} (ht : 0 < t) (hxy : x + y = t) :
    x / ((x + y) * (x + y + 1)) + y / ((y + x) * (y + x + 1)) = 1 / (t + 1) := by
  rw [show y + x = x + y by ring, hxy]
  have h1 : t + 1 ≠ 0 := by linarith
  field_simp
  linarith

/-- The Pólya flow's divergence: `1` at `0`, `−1/(T + 1)` at each point of the level `i + k = T`, `i, k ≥ 0`. -/
theorem latDiv_polyaAt {T : ℕ} (hT : 1 ≤ T) (i k : ℤ) :
    latDiv (polyaAt T) (i, k) = (if i = 0 ∧ k = 0 then 1 else 0) -
      if 0 ≤ i ∧ 0 ≤ k ∧ i + k = T then 1 / ((T : ℝ) + 1) else 0 := by
  have h0 : ∀ q : ℤ × ℤ, polyaAt T q 0 =
      if 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 < T then pshare q.1 q.2 else 0 := fun q => by simp [polyaAt]
  have h1 : ∀ q : ℤ × ℤ, polyaAt T q 1 =
      if 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 < T then pshare q.2 q.1 else 0 := fun q => by simp [polyaAt]
  rw [latDiv_polyaAt_eq, h0, h0, h1, h1]
  simp only [pshare_sub_one]
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  by_cases hin : 0 ≤ i ∧ 0 ≤ k ∧ i + k ≤ T
  · obtain ⟨hi, hk, hs⟩ := hin
    have hik : ((i : ℝ) + k) = ((i + k : ℤ) : ℝ) := by push_cast; ring
    rcases hs.lt_or_eq with hs | hs
    · simp only [if_pos (show 0 ≤ i ∧ 0 ≤ k ∧ i + k < (T : ℤ) from ⟨hi, hk, hs⟩),
        if_neg (show ¬(0 ≤ i ∧ 0 ≤ k ∧ i + k = (T : ℤ)) by omega), pshare_add_pshare hi hk]
      by_cases hi1 : 1 ≤ i <;> by_cases hk1 : 1 ≤ k
      · simp only [if_pos (show 0 ≤ i - 1 ∧ 0 ≤ k ∧ i - 1 + k < (T : ℤ) by omega),
          if_pos (show 0 ≤ i ∧ 0 ≤ k - 1 ∧ i + (k - 1) < (T : ℤ) by omega),
          if_neg (show ¬(i = 0 ∧ k = 0) by omega)]
        rw [polya_arith (by rw [hik]; exact_mod_cast (show (0 : ℤ) < i + k by omega))]
        ring
      · have hk0 : (k : ℝ) = 0 := by exact_mod_cast (show k = 0 by omega)
        simp only [if_pos (show 0 ≤ i - 1 ∧ 0 ≤ k ∧ i - 1 + k < (T : ℤ) by omega),
          if_neg (show ¬(0 ≤ i ∧ 0 ≤ k - 1 ∧ i + (k - 1) < (T : ℤ)) by omega),
          if_neg (show ¬(i = 0 ∧ k = 0) by omega)]
        have hi0 : (0 : ℝ) < i := by exact_mod_cast (show (0 : ℤ) < i by omega)
        rw [hk0]
        field_simp
        ring
      · have hi0 : (i : ℝ) = 0 := by exact_mod_cast (show i = 0 by omega)
        simp only [if_neg (show ¬(0 ≤ i - 1 ∧ 0 ≤ k ∧ i - 1 + k < (T : ℤ)) by omega),
          if_pos (show 0 ≤ i ∧ 0 ≤ k - 1 ∧ i + (k - 1) < (T : ℤ) by omega),
          if_neg (show ¬(i = 0 ∧ k = 0) by omega)]
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (show (0 : ℤ) < k by omega)
        rw [hi0]
        field_simp
        ring
      · have hi0 : (i : ℝ) = 0 := by exact_mod_cast (show i = 0 by omega)
        have hk0 : (k : ℝ) = 0 := by exact_mod_cast (show k = 0 by omega)
        simp only [if_neg (show ¬(0 ≤ i - 1 ∧ 0 ≤ k ∧ i - 1 + k < (T : ℤ)) by omega),
          if_neg (show ¬(0 ≤ i ∧ 0 ≤ k - 1 ∧ i + (k - 1) < (T : ℤ)) by omega),
          if_pos (show i = 0 ∧ k = 0 by omega), hi0, hk0]
        norm_num
    · have hsT : (i : ℝ) + k = T := by rw [hik]; exact_mod_cast hs
      simp only [if_neg (show ¬(0 ≤ i ∧ 0 ≤ k ∧ i + k < (T : ℤ)) by omega),
        if_pos (show 0 ≤ i ∧ 0 ≤ k ∧ i + k = (T : ℤ) from ⟨hi, hk, hs⟩),
        if_neg (show ¬(i = 0 ∧ k = 0) by omega)]
      have key := polya_arith_top hT0 hsT
      by_cases hi1 : 1 ≤ i <;> by_cases hk1 : 1 ≤ k
      · simp only [if_pos (show 0 ≤ i - 1 ∧ 0 ≤ k ∧ i - 1 + k < (T : ℤ) by omega),
          if_pos (show 0 ≤ i ∧ 0 ≤ k - 1 ∧ i + (k - 1) < (T : ℤ) by omega)]
        linarith
      · have hk0 : (k : ℝ) = 0 := by exact_mod_cast (show k = 0 by omega)
        simp only [if_pos (show 0 ≤ i - 1 ∧ 0 ≤ k ∧ i - 1 + k < (T : ℤ) by omega),
          if_neg (show ¬(0 ≤ i ∧ 0 ≤ k - 1 ∧ i + (k - 1) < (T : ℤ)) by omega)]
        rw [hk0] at key ⊢
        simp only [zero_div, add_zero] at key ⊢
        linarith
      · have hi0 : (i : ℝ) = 0 := by exact_mod_cast (show i = 0 by omega)
        simp only [if_neg (show ¬(0 ≤ i - 1 ∧ 0 ≤ k ∧ i - 1 + k < (T : ℤ)) by omega),
          if_pos (show 0 ≤ i ∧ 0 ≤ k - 1 ∧ i + (k - 1) < (T : ℤ) by omega)]
        rw [hi0] at key ⊢
        simp only [zero_div, zero_add] at key ⊢
        linarith
      · exfalso
        omega
  · simp only [if_neg (show ¬(0 ≤ i ∧ 0 ≤ k ∧ i + k < (T : ℤ)) by omega),
      if_neg (show ¬(0 ≤ i - 1 ∧ 0 ≤ k ∧ i - 1 + k < (T : ℤ)) by omega),
      if_neg (show ¬(0 ≤ i ∧ 0 ≤ k - 1 ∧ i + (k - 1) < (T : ℤ)) by omega),
      if_neg (show ¬(i = 0 ∧ k = 0) by omega),
      if_neg (show ¬(0 ≤ i ∧ 0 ≤ k ∧ i + k = (T : ℤ)) by omega)]
    ring

theorem latDiv_add (F G : ℤ × ℤ → Fin 6 → ℝ) (y : ℤ × ℤ) :
    latDiv (F + G) y = latDiv F y + latDiv G y := by
  simp only [latDiv, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem latDiv_sub (F G : ℤ × ℤ → Fin 6 → ℝ) (y : ℤ × ℤ) :
    latDiv (F - G) y = latDiv F y - latDiv G y := by
  simp only [latDiv, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The Pólya flow from `p` to depth `T`. -/
def polyaFlow (p : ℤ × ℤ) (T : ℕ) (y : ℤ × ℤ) (j : Fin 6) : ℝ := polyaAt T (y - p) j

theorem latDiv_polyaFlow {T : ℕ} (hT : 1 ≤ T) (p y : ℤ × ℤ) :
    latDiv (polyaFlow p T) y = (if y = p then 1 else 0) -
      if p.1 ≤ y.1 ∧ p.2 ≤ y.2 ∧ y.1 + y.2 = p.1 + p.2 + T then 1 / ((T : ℝ) + 1) else 0 := by
  have e : latDiv (polyaFlow p T) y = latDiv (polyaAt T) (y - p) := by
    simp only [latDiv, polyaFlow]
    exact Finset.sum_congr rfl fun j _ => by rw [show y + ustep j - p = y - p + ustep j by abel]
  obtain ⟨y1, y2⟩ := y
  obtain ⟨p1, p2⟩ := p
  rw [e, Prod.mk_sub_mk, latDiv_polyaAt hT]
  have c1 : (y1 - p1 = 0 ∧ y2 - p2 = 0) ↔ (y1, y2) = (p1, p2) := by rw [Prod.mk.injEq]; omega
  have c2 : (0 ≤ y1 - p1 ∧ 0 ≤ y2 - p2 ∧ y1 - p1 + (y2 - p2) = T) ↔
      (p1 ≤ y1 ∧ p2 ≤ y2 ∧ y1 + y2 = p1 + p2 + T) := by
    omega
  simp only [c1, c2]

/-- `max 0 (min m n)`: `m` clamped to `[0, n]`. -/
def clampZ (n m : ℤ) : ℤ := max 0 (min m n)

theorem clampZ_succ_sub {n : ℤ} (hn : 0 ≤ n) (m : ℤ) :
    clampZ n (m + 1) - clampZ n m = if 0 ≤ m ∧ m < n then 1 else 0 := by
  unfold clampZ
  split_ifs with h <;> omega

/-- The join's current at the point with first coordinate `i` of the level line `i + k = t + D`: the mass of the
uniform distribution on `[0, t + D]` at or before `i`, less that of the uniform distribution on `[a, a + t]`. -/
def joinCur (a t D : ℕ) (i : ℤ) : ℝ :=
  (clampZ (t + D + 1) (i + 1) : ℝ) / ((t : ℝ) + D + 1) - (clampZ (t + 1) (i - a + 1) : ℝ) / ((t : ℝ) + 1)

theorem joinCur_sub (a t D : ℕ) (i : ℤ) :
    joinCur a t D i - joinCur a t D (i - 1) =
      (if 0 ≤ i ∧ i ≤ t + D then 1 / ((t : ℝ) + D + 1) else 0) -
        if a ≤ i ∧ i ≤ a + t then 1 / ((t : ℝ) + 1) else 0 := by
  have h1 := clampZ_succ_sub (n := t + D + 1) (by omega) i
  have h2 := clampZ_succ_sub (n := t + 1) (by omega) (i - a)
  have e : joinCur a t D i - joinCur a t D (i - 1) =
      ((clampZ (t + D + 1) (i + 1) - clampZ (t + D + 1) i : ℤ) : ℝ) / ((t : ℝ) + D + 1) -
        ((clampZ (t + 1) (i - a + 1) - clampZ (t + 1) (i - a) : ℤ) : ℝ) / ((t : ℝ) + 1) := by
    simp only [joinCur, sub_add_cancel, show i - 1 - a + 1 = i - a by ring]
    push_cast
    ring
  rw [e, h1, h2]
  have c1 : (0 ≤ i ∧ i < (t : ℤ) + D + 1) ↔ (0 ≤ i ∧ i ≤ t + D) := by omega
  have c2 : (0 ≤ i - a ∧ i - a < (t : ℤ) + 1) ↔ (a ≤ i ∧ i ≤ a + t) := by omega
  simp only [c1, c2]
  split_ifs <;> simp

/-- The join along the level line `i + k = t + D`, carried by the edges in direction `ustep 5 = (1, −1)`. -/
def joinFlow (a t D : ℕ) (y : ℤ × ℤ) (j : Fin 6) : ℝ :=
  if j = 5 ∧ y.1 + y.2 = t + D then joinCur a t D y.1 else 0

theorem latDiv_joinFlow (a t D : ℕ) (y : ℤ × ℤ) :
    latDiv (joinFlow a t D) y =
      if y.1 + y.2 = t + D then joinCur a t D y.1 - joinCur a t D (y.1 - 1) else 0 := by
  obtain ⟨y1, y2⟩ := y
  have c : y1 + -1 + (y2 + 1) = y1 + y2 := by ring
  simp only [latDiv, Fin.sum_univ_six]
  simp [joinFlow, ustep, c, sub_eq_add_neg]
  split_ifs <;> ring

/-- The flow from `0` to `(a, b)`: the Pólya flow from `0` to the level `D² + D`, less the Pólya flow from `(a, b)`
to that level, plus the join along it, `D = a + b`. -/
def logFlow (a b : ℕ) : ℤ × ℤ → Fin 6 → ℝ :=
  polyaFlow 0 ((a + b) * (a + b) + (a + b)) - polyaFlow ((a : ℤ), (b : ℤ)) ((a + b) * (a + b)) +
    joinFlow a ((a + b) * (a + b)) (a + b)

/-- The flow's divergence is `δ₀ − δ_{(a, b)}` everywhere. -/
theorem latDiv_logFlow {a b : ℕ} (hD : 1 ≤ a + b) (y : ℤ × ℤ) :
    latDiv (logFlow a b) y = (if y = 0 then 1 else 0) - if y = ((a : ℤ), (b : ℤ)) then 1 else 0 := by
  have ht : 1 ≤ (a + b) * (a + b) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  rw [logFlow, latDiv_add, latDiv_sub, latDiv_polyaFlow (by omega), latDiv_polyaFlow ht, latDiv_joinFlow]
  generalize (a + b) * (a + b) = t at *
  obtain ⟨y1, y2⟩ := y
  simp only [Prod.fst_zero, Prod.snd_zero, zero_add, joinCur_sub]
  push_cast
  by_cases hL : y1 + y2 = (t : ℤ) + (a + b)
  · have c1 : (0 ≤ y1 ∧ 0 ≤ y2 ∧ y1 + y2 = (t : ℤ) + (a + b)) ↔ (0 ≤ y1 ∧ y1 ≤ (t : ℤ) + (a + b)) := by
      omega
    have c2 : ((a : ℤ) ≤ y1 ∧ (b : ℤ) ≤ y2 ∧ y1 + y2 = a + b + t) ↔ ((a : ℤ) ≤ y1 ∧ y1 ≤ a + t) := by
      omega
    simp only [c1, c2, if_pos hL]
    ring
  · have c1 : ¬(0 ≤ y1 ∧ 0 ≤ y2 ∧ y1 + y2 = (t : ℤ) + (a + b)) := by omega
    have c2 : ¬((a : ℤ) ≤ y1 ∧ (b : ℤ) ≤ y2 ∧ y1 + y2 = a + b + t) := by omega
    simp only [c1, c2, if_neg hL, if_false]
    ring

/-! ### The energy -/

/-- The embedding `(i, k) ↦ (i, k)` of `ℕ × ℕ` in `ℤ × ℤ`. -/
def natPt : ℕ × ℕ ↪ ℤ × ℤ :=
  ⟨fun p => ((p.1 : ℤ), (p.2 : ℤ)), fun p q h => by
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext h.1 h.2⟩

theorem sum_polyaAt_sq (T : ℕ) (i k : ℤ) :
    ∑ j, polyaAt T (i, k) j ^ 2 =
      if 0 ≤ i ∧ 0 ≤ k ∧ i + k < T then pshare i k ^ 2 + pshare k i ^ 2 else 0 := by
  by_cases h : 0 ≤ i ∧ 0 ≤ k ∧ i + k < T
  · simp [polyaAt, h, Fin.sum_univ_six]
  · simp [polyaAt, h]

theorem pshare_sq_add_le {i k : ℤ} (hi : 0 ≤ i) (hk : 0 ≤ k) :
    pshare i k ^ 2 + pshare k i ^ 2 ≤ 1 / ((i : ℝ) + k + 1) - 1 / ((i : ℝ) + k + 2) := by
  have hi' : (0 : ℝ) ≤ i := by exact_mod_cast hi
  have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (0 : ℝ) < (i : ℝ) + k + 1 := by linarith
  have h2 : (0 : ℝ) < (i : ℝ) + k + 2 := by linarith
  have hD : (0 : ℝ) < ((i : ℝ) + k + 1) * ((i : ℝ) + k + 2) := mul_pos h1 h2
  have e1 : pshare i k ^ 2 + pshare k i ^ 2 =
      (((i : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) ^ 2) / (((i : ℝ) + k + 1) * ((i : ℝ) + k + 2)) ^ 2 := by
    unfold pshare
    rw [show (k : ℝ) + i = i + k by ring, div_pow, div_pow, ← add_div]
  have e2 : 1 / ((i : ℝ) + k + 1) - 1 / ((i : ℝ) + k + 2) = 1 / (((i : ℝ) + k + 1) * ((i : ℝ) + k + 2)) := by
    rw [div_sub_div _ _ h1.ne' h2.ne']
    congr 1
    ring
  have hN : ((i : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) ^ 2 ≤ ((i : ℝ) + k + 1) * ((i : ℝ) + k + 2) := by
    nlinarith [mul_nonneg hi' hk']
  rw [e1, e2, div_le_div_iff₀ (pow_pos hD 2) hD]
  nlinarith [mul_le_mul_of_nonneg_right hN hD.le]

theorem sum_polyaAt_sq_le (T i k : ℕ) :
    ∑ j, polyaAt T (natPt (i, k)) j ^ 2 ≤ 1 / ((i : ℝ) + k + 1) - 1 / ((i : ℝ) + (k + 1 : ℕ) + 1) := by
  have h := pshare_sq_add_le (Int.natCast_nonneg i) (Int.natCast_nonneg k)
  have h1 : (0 : ℝ) < (i : ℝ) + k + 1 := by positivity
  have e : ((i : ℝ) + (k + 1 : ℕ) + 1) = (i : ℝ) + k + 2 := by push_cast; ring
  rw [e]
  push_cast at h
  show ∑ j, polyaAt T ((i : ℤ), (k : ℤ)) j ^ 2 ≤ _
  rw [sum_polyaAt_sq]
  split_ifs
  · exact h
  · rw [sub_nonneg]
    exact one_div_le_one_div_of_le h1 (by linarith)

theorem polyaAt_eq_zero {T : ℕ} {y : ℤ × ℤ} (hy : y ∉ (Finset.range T ×ˢ Finset.range T).map natPt)
    (j : Fin 6) : polyaAt T y j = 0 := by
  obtain ⟨i, k⟩ := y
  unfold polyaAt
  apply if_neg
  rintro ⟨hi, hk, hs⟩
  dsimp only at hi hk hs
  lift i to ℕ using hi
  lift k to ℕ using hk
  exact hy (Finset.mem_map.2 ⟨(i, k), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
    Finset.mem_range.2 (by omega)⟩, rfl⟩)

/-- The Pólya flow's energy to depth `T` is at most the harmonic number `H_T ≤ 1 + log T`. -/
theorem finsum_polyaAt_sq_le (T : ℕ) :
    ∑ᶠ e : (ℤ × ℤ) × Fin 6, polyaAt T e.1 e.2 ^ 2 ≤ 1 + Real.log T := by
  have hsupp : (Function.support fun e : (ℤ × ℤ) × Fin 6 => polyaAt T e.1 e.2 ^ 2).Finite :=
    finite_support_of_fst ((Finset.range T ×ˢ Finset.range T).map natPt) fun e he => by
      rw [polyaAt_eq_zero he, sq, zero_mul]
  rw [finsum_pair hsupp]
  have hsub : (Function.support fun y : ℤ × ℤ => ∑ j, polyaAt T y j ^ 2) ⊆
      ↑((Finset.range T ×ˢ Finset.range T).map natPt) := fun y hy => by
    by_contra h
    exact Function.mem_support.1 hy (Finset.sum_eq_zero fun j _ => by
      rw [polyaAt_eq_zero (fun h' => h (Finset.mem_coe.2 h')), sq, zero_mul])
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_map, Finset.sum_product]
  calc ∑ x ∈ Finset.range T, ∑ y ∈ Finset.range T, ∑ j, polyaAt T (natPt (x, y)) j ^ 2
      ≤ ∑ x ∈ Finset.range T, ∑ y ∈ Finset.range T,
          (1 / ((x : ℝ) + y + 1) - 1 / ((x : ℝ) + (y + 1 : ℕ) + 1)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => sum_polyaAt_sq_le T x y
    _ = ∑ x ∈ Finset.range T, (1 / ((x : ℝ) + (0 : ℕ) + 1) - 1 / ((x : ℝ) + T + 1)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_range_sub' (fun y : ℕ => 1 / ((x : ℝ) + y + 1)) T
    _ ≤ ∑ x ∈ Finset.range T, 1 / ((x : ℝ) + 1) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have : (0 : ℝ) < (x : ℝ) + T + 1 := by positivity
        simp only [Nat.cast_zero, add_zero]
        linarith [one_div_pos.2 this]
    _ = harmonic T := by
        unfold harmonic
        push_cast
        simp only [one_div]
    _ ≤ 1 + Real.log T := harmonic_le_one_add_log T

/-- The Pólya flow from `p` has the energy of the one from `0`. -/
theorem finsum_polyaFlow_sq (p : ℤ × ℤ) (T : ℕ) :
    ∑ᶠ e : (ℤ × ℤ) × Fin 6, polyaFlow p T e.1 e.2 ^ 2 =
      ∑ᶠ e : (ℤ × ℤ) × Fin 6, polyaAt T e.1 e.2 ^ 2 :=
  finsum_comp_equiv ((Equiv.subRight p).prodCongr (Equiv.refl (Fin 6))) (f := fun e => polyaAt T e.1 e.2 ^ 2)

theorem joinCur_eq_zero_of_neg {a t D : ℕ} {i : ℤ} (hi : i < 0) : joinCur a t D i = 0 := by
  have h1 : clampZ (t + D + 1) (i + 1) = 0 := by unfold clampZ; omega
  have h2 : clampZ (t + 1) (i - a + 1) = 0 := by unfold clampZ; omega
  simp [joinCur, h1, h2]

theorem joinCur_eq_zero_of_ge {a t D : ℕ} (haD : a ≤ D) {i : ℤ} (hi : (t : ℤ) + D ≤ i) :
    joinCur a t D i = 0 := by
  have h1 : clampZ (t + D + 1) (i + 1) = t + D + 1 := by unfold clampZ; omega
  have h2 : clampZ (t + 1) (i - a + 1) = t + 1 := by unfold clampZ; omega
  have e1 : ((t : ℝ) + D + 1) ≠ 0 := by positivity
  have e2 : ((t : ℝ) + 1) ≠ 0 := by positivity
  simp only [joinCur, h1, h2]
  push_cast
  rw [div_self e1, div_self e2, sub_self]

/-- The join's current is at most `D/(t + D + 1)` in size, for `a ≤ D`. -/
theorem abs_joinCur_le {a t D : ℕ} (haD : a ≤ D) (i : ℤ) : |joinCur a t D i| ≤ D / ((t : ℝ) + D + 1) := by
  have h1 : 0 ≤ clampZ (t + 1) (i - a + 1) ∧ clampZ (t + 1) (i - a + 1) ≤ t + 1 ∧
      clampZ (t + 1) (i - a + 1) ≤ clampZ (t + D + 1) (i + 1) ∧
      clampZ (t + D + 1) (i + 1) - clampZ (t + 1) (i - a + 1) ≤ D := by
    unfold clampZ
    omega
  unfold joinCur
  generalize clampZ (t + D + 1) (i + 1) = A at *
  generalize clampZ (t + 1) (i - a + 1) = B at *
  obtain ⟨hB0, hB1, hAB0, hAB1⟩ := h1
  have hu : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hv : (0 : ℝ) < (t : ℝ) + D + 1 := by positivity
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hB0' : (0 : ℝ) ≤ B := by exact_mod_cast hB0
  have hB1' : (B : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hB1
  have hAB0' : (B : ℝ) ≤ A := by exact_mod_cast hAB0
  have hAB1' : (A : ℝ) - B ≤ D := by exact_mod_cast hAB1
  rw [abs_le]
  constructor
  · have h5 : (B : ℝ) / ((t : ℝ) + D + 1) ≤ A / ((t : ℝ) + D + 1) := div_le_div_of_nonneg_right hAB0' hv.le
    have h6 : (B : ℝ) / ((t : ℝ) + 1) - B / ((t : ℝ) + D + 1) =
        (B / ((t : ℝ) + 1)) * (D / ((t : ℝ) + D + 1)) := by
      field_simp
      ring
    have h7 : (B : ℝ) / ((t : ℝ) + 1) ≤ 1 := (div_le_one hu).2 hB1'
    have h8 : (0 : ℝ) ≤ D / ((t : ℝ) + D + 1) := div_nonneg hD hv.le
    have h9 := mul_le_mul_of_nonneg_right h7 h8
    linarith
  · have h3 : (B : ℝ) / ((t : ℝ) + D + 1) ≤ B / ((t : ℝ) + 1) :=
      div_le_div_of_nonneg_left hB0' hu (by linarith)
    have h4 : ((A : ℝ) - B) / ((t : ℝ) + D + 1) ≤ D / ((t : ℝ) + D + 1) :=
      div_le_div_of_nonneg_right hAB1' hv.le
    rw [sub_div] at h4
    linarith

theorem sum_joinFlow_sq (a t D : ℕ) (y : ℤ × ℤ) :
    ∑ j, joinFlow a t D y j ^ 2 = if y.1 + y.2 = t + D then joinCur a t D y.1 ^ 2 else 0 := by
  by_cases h : y.1 + y.2 = t + D
  · simp [joinFlow, h]
  · simp [joinFlow, h]

/-- The embedding `i ↦ (i, n − i)` of `ℕ` in `ℤ × ℤ`, onto the level line `y.1 + y.2 = n`. -/
def linePt (n : ℤ) : ℕ ↪ ℤ × ℤ :=
  ⟨fun i => ((i : ℤ), n - i), fun i k h => by
    simp only [Prod.mk.injEq] at h
    exact_mod_cast h.1⟩

theorem joinFlow_eq_zero {a t D : ℕ} (haD : a ≤ D) {y : ℤ × ℤ}
    (hy : y ∉ (Finset.range (t + D)).map (linePt (t + D))) (j : Fin 6) : joinFlow a t D y j = 0 := by
  obtain ⟨y1, y2⟩ := y
  simp only [joinFlow]
  split_ifs with h
  · rcases lt_or_ge y1 0 with h0 | h0
    · exact joinCur_eq_zero_of_neg h0
    rcases le_or_gt ((t : ℤ) + D) y1 with h1 | h1
    · exact joinCur_eq_zero_of_ge haD h1
    exfalso
    lift y1 to ℕ using h0
    apply hy
    refine Finset.mem_map.2 ⟨y1, Finset.mem_range.2 (by omega), ?_⟩
    simp only [linePt, Function.Embedding.coeFn_mk, Prod.mk.injEq, true_and]
    omega
  · rfl

/-- The join's energy is at most `1`, for `a ≤ D` and `D² ≤ t`. -/
theorem finsum_joinFlow_sq_le {a t D : ℕ} (haD : a ≤ D) (hDt : D * D ≤ t) :
    ∑ᶠ e : (ℤ × ℤ) × Fin 6, joinFlow a t D e.1 e.2 ^ 2 ≤ 1 := by
  have hsupp : (Function.support fun e : (ℤ × ℤ) × Fin 6 => joinFlow a t D e.1 e.2 ^ 2).Finite :=
    finite_support_of_fst ((Finset.range (t + D)).map (linePt (t + D))) fun e he => by
      rw [joinFlow_eq_zero haD he, sq, zero_mul]
  rw [finsum_pair hsupp]
  have hsub : (Function.support fun y : ℤ × ℤ => ∑ j, joinFlow a t D y j ^ 2) ⊆
      ↑((Finset.range (t + D)).map (linePt (t + D))) := fun y hy => by
    by_contra h
    exact Function.mem_support.1 hy (Finset.sum_eq_zero fun j _ => by
      rw [joinFlow_eq_zero haD (fun h' => h (Finset.mem_coe.2 h')), sq, zero_mul])
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_map]
  have hv : (0 : ℝ) < (t : ℝ) + D + 1 := by positivity
  calc ∑ i ∈ Finset.range (t + D), ∑ j, joinFlow a t D (linePt (t + D) i) j ^ 2
      ≤ ∑ i ∈ Finset.range (t + D), ((D : ℝ) / ((t : ℝ) + D + 1)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sum_joinFlow_sq]
        split_ifs
        · exact sq_le_sq' (abs_le.1 (abs_joinCur_le haD _)).1 (abs_le.1 (abs_joinCur_le haD _)).2
        · positivity
    _ = ((t : ℝ) + D) * ((D : ℝ) / ((t : ℝ) + D + 1)) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add]
    _ ≤ 1 := by
        rw [div_pow, ← mul_div_assoc, div_le_one (pow_pos hv 2)]
        have h1 : (D : ℝ) * D ≤ t := by exact_mod_cast hDt
        have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
        nlinarith [mul_le_mul_of_nonneg_left h1 (add_nonneg ht hD), mul_nonneg ht hD]

/-- The flow's square on an edge: both Pólya flows lie on directions `0` and `1`, the join on direction `5`, so
`(F₀ − F_x + J)² ≤ 2F₀² + 2F_x² + J²`. -/
theorem logFlow_sq_le (a b : ℕ) (y : ℤ × ℤ) (j : Fin 6) :
    logFlow a b y j ^ 2 ≤ 2 * polyaFlow 0 ((a + b) * (a + b) + (a + b)) y j ^ 2 +
      2 * polyaFlow ((a : ℤ), (b : ℤ)) ((a + b) * (a + b)) y j ^ 2 +
        joinFlow a ((a + b) * (a + b)) (a + b) y j ^ 2 := by
  have h0 : polyaFlow 0 ((a + b) * (a + b) + (a + b)) y j * joinFlow a ((a + b) * (a + b)) (a + b) y j = 0 := by
    fin_cases j <;> simp [polyaFlow, polyaAt, joinFlow]
  have h1 : polyaFlow ((a : ℤ), (b : ℤ)) ((a + b) * (a + b)) y j *
      joinFlow a ((a + b) * (a + b)) (a + b) y j = 0 := by
    fin_cases j <;> simp [polyaFlow, polyaAt, joinFlow]
  simp only [logFlow, Pi.add_apply, Pi.sub_apply]
  generalize polyaFlow 0 ((a + b) * (a + b) + (a + b)) y j = F at *
  generalize polyaFlow ((a : ℤ), (b : ℤ)) ((a + b) * (a + b)) y j = G at *
  generalize joinFlow a ((a + b) * (a + b)) (a + b) y j = J at *
  nlinarith [sq_nonneg (F + G)]

/-- The box `[0, D² + D]²`, `D = a + b`, outside which the flow and its three parts vanish. -/
def logBox (a b : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc 0 (((a + b) * (a + b) + (a + b) : ℕ) : ℤ) ×ˢ Finset.Icc 0 (((a + b) * (a + b) + (a + b) : ℕ) : ℤ)

theorem logFlow_parts_eq_zero {a b : ℕ} {y : ℤ × ℤ} (hy : y ∉ logBox a b) (j : Fin 6) :
    polyaFlow 0 ((a + b) * (a + b) + (a + b)) y j = 0 ∧
      polyaFlow ((a : ℤ), (b : ℤ)) ((a + b) * (a + b)) y j = 0 ∧
      joinFlow a ((a + b) * (a + b)) (a + b) y j = 0 := by
  obtain ⟨y1, y2⟩ := y
  simp only [logBox, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hy
  generalize (a + b) * (a + b) = t at *
  refine ⟨?_, ?_, ?_⟩
  · simp only [polyaFlow, polyaAt, sub_zero]
    split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [polyaFlow, polyaAt, Prod.fst_sub, Prod.snd_sub]
    split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [joinFlow]
    split_ifs with h
    · rcases lt_or_ge y1 0 with h0 | h0
      · exact joinCur_eq_zero_of_neg h0
      · exact joinCur_eq_zero_of_ge (by omega) (by omega)
    · rfl

theorem finite_support_logFlow (a b : ℕ) :
    (Function.support fun e : (ℤ × ℤ) × Fin 6 => logFlow a b e.1 e.2).Finite :=
  finite_support_of_fst (logBox a b) fun e he => by
    obtain ⟨h0, h1, h2⟩ := logFlow_parts_eq_zero he e.2
    simp only [logFlow, Pi.add_apply, Pi.sub_apply, h0, h1, h2, sub_zero, add_zero]

/-- The flow is carried by each edge one way: its parts lie on directions `0`, `1` and `5`. -/
theorem logFlow_hF1 (a b : ℕ) (y : ℤ × ℤ) (j : Fin 6) :
    logFlow a b y j = 0 ∨ logFlow a b (y + ustep j) (j + 3) = 0 := by
  fin_cases j <;> simp [logFlow, polyaFlow, polyaAt, joinFlow]

/-- The flow's energy: `Σ F² ≤ 2 H_{D² + D} + 2 H_{D²} + 1 ≤ 10 + 8 log(1 + D)`, `D = a + b`, the bound of the
math desk's check (c) of the plan. -/
theorem finsum_logFlow_sq_le {a b : ℕ} (hD : 1 ≤ a + b) :
    ∑ᶠ e : (ℤ × ℤ) × Fin 6, logFlow a b e.1 e.2 ^ 2 ≤ 10 + 8 * Real.log (1 + a + b) := by
  have hz : ∀ g : (ℤ × ℤ) × Fin 6 → ℝ, (∀ e, e.1 ∉ logBox a b → g e = 0) →
      (Function.support g).Finite :=
    fun g h => finite_support_of_fst (logBox a b) h
  have hf := hz (fun e => logFlow a b e.1 e.2 ^ 2) fun e he => by
    obtain ⟨h0, h1, h2⟩ := logFlow_parts_eq_zero he e.2
    simp only [logFlow, Pi.add_apply, Pi.sub_apply, h0, h1, h2, sub_zero, add_zero, sq, mul_zero]
  have h2 := hz (fun e => joinFlow a ((a + b) * (a + b)) (a + b) e.1 e.2 ^ 2) fun e he => by
    dsimp only
    rw [(logFlow_parts_eq_zero he e.2).2.2, sq, zero_mul]
  have h0' := hz (fun e => 2 * polyaFlow 0 ((a + b) * (a + b) + (a + b)) e.1 e.2 ^ 2) fun e he => by
    dsimp only
    rw [(logFlow_parts_eq_zero he e.2).1, sq, zero_mul, mul_zero]
  have h1' := hz (fun e => 2 * polyaFlow ((a : ℤ), (b : ℤ)) ((a + b) * (a + b)) e.1 e.2 ^ 2) fun e he => by
    dsimp only
    rw [(logFlow_parts_eq_zero he e.2).2.1, sq, zero_mul, mul_zero]
  have hsum := hz (fun e => 2 * polyaFlow 0 ((a + b) * (a + b) + (a + b)) e.1 e.2 ^ 2 +
      2 * polyaFlow ((a : ℤ), (b : ℤ)) ((a + b) * (a + b)) e.1 e.2 ^ 2) fun e he => by
    dsimp only
    rw [(logFlow_parts_eq_zero he e.2).1, (logFlow_parts_eq_zero he e.2).2.1]
    ring
  have hall := hz (fun e => 2 * polyaFlow 0 ((a + b) * (a + b) + (a + b)) e.1 e.2 ^ 2 +
      2 * polyaFlow ((a : ℤ), (b : ℤ)) ((a + b) * (a + b)) e.1 e.2 ^ 2 +
        joinFlow a ((a + b) * (a + b)) (a + b) e.1 e.2 ^ 2) fun e he => by
    obtain ⟨g0, g1, g2⟩ := logFlow_parts_eq_zero he e.2
    dsimp only
    rw [g0, g1, g2]
    ring
  have hP0 := finsum_polyaAt_sq_le ((a + b) * (a + b) + (a + b))
  have hP1 := finsum_polyaAt_sq_le ((a + b) * (a + b))
  rw [← finsum_polyaFlow_sq 0] at hP0
  rw [← finsum_polyaFlow_sq ((a : ℤ), (b : ℤ))] at hP1
  have hJ := finsum_joinFlow_sq_le (a := a) (le_add_right le_rfl) (le_refl ((a + b) * (a + b)))
  have hL : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ (1 + (a : ℝ) + b) ^ 2 →
      Real.log n ≤ 2 * Real.log (1 + a + b) := by
    intro n hn h
    calc Real.log n ≤ Real.log ((1 + (a : ℝ) + b) ^ 2) := Real.log_le_log (by exact_mod_cast hn) h
      _ = 2 * Real.log (1 + a + b) := by rw [Real.log_pow]; norm_num
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hT1 := hL ((a + b) * (a + b) + (a + b)) (by positivity) (by push_cast; nlinarith)
  have hT2 := hL ((a + b) * (a + b)) (Nat.mul_pos (by omega) (by omega)) (by push_cast; nlinarith)
  calc ∑ᶠ e : (ℤ × ℤ) × Fin 6, logFlow a b e.1 e.2 ^ 2
      ≤ ∑ᶠ e : (ℤ × ℤ) × Fin 6, (2 * polyaFlow 0 ((a + b) * (a + b) + (a + b)) e.1 e.2 ^ 2 +
          2 * polyaFlow ((a : ℤ), (b : ℤ)) ((a + b) * (a + b)) e.1 e.2 ^ 2 +
            joinFlow a ((a + b) * (a + b)) (a + b) e.1 e.2 ^ 2) :=
        finsum_le_finsum_of hf hall fun e => logFlow_sq_le a b e.1 e.2
    _ = 2 * ∑ᶠ e : (ℤ × ℤ) × Fin 6, polyaFlow 0 ((a + b) * (a + b) + (a + b)) e.1 e.2 ^ 2 +
          2 * ∑ᶠ e : (ℤ × ℤ) × Fin 6, polyaFlow ((a : ℤ), (b : ℤ)) ((a + b) * (a + b)) e.1 e.2 ^ 2 +
            ∑ᶠ e : (ℤ × ℤ) × Fin 6, joinFlow a ((a + b) * (a + b)) (a + b) e.1 e.2 ^ 2 := by
        rw [finsum_add_distrib hsum h2, finsum_add_distrib h0' h1', ← mul_finsum, ← mul_finsum]
    _ ≤ 10 + 8 * Real.log (1 + a + b) := by
        linarith

/-! ### nw113 (15) and (16) -/

/-- nw113 (15) for part 1's finite rows at `d = 4, 5`, at every label `(k, a, b)`, `1 ≤ a`:
`0 ≤ x(k, a, b) − x(apex) ≤ K_d (10 + 8 log(1 + a + b))`, `K_d = (12π/d − 2π)/sin (gapOf d)`. -/
theorem sub_apex_le_log {d R : ℕ} (hd : d = 4 ∨ d = 5) {x : ConeLabel → ℝ} (h : FinMargin.IsMarginRow d R x)
    (k : ℕ) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    0 ≤ x (k, a, b) - x coneApex ∧ x (k, a, b) - x coneApex ≤
      (12 * π / d - 2 * π) / Real.sin (FinMargin.gapOf d) * (10 + 8 * Real.log (1 + a + b)) := by
  refine ⟨sub_nonneg.2 (h.apex_le _), ?_⟩
  have hD : 1 ≤ a + b := by omega
  have key := sub_apex_le_flowEnergy hd h k ha b (F := logFlow a b) (finite_support_logFlow a b) (logFlow_hF1 a b)
    fun y _ => by rw [latDiv_logFlow hD, (secPt_vals a b).1]
  refine key.trans (mul_le_mul_of_nonneg_left (finsum_logFlow_sq_le hD) ?_)
  obtain ⟨-, -, hg0, hg2, -⟩ := margin_consts hd
  have hsin : 0 < Real.sin (FinMargin.gapOf d) :=
    Real.sin_pos_of_pos_of_lt_pi hg0 (hg2.trans_lt (by linarith [Real.pi_pos]))
  have hd0 : (0 : ℝ) < d := by rcases hd with rfl | rfl <;> norm_num
  have hd5 : (d : ℝ) ≤ 5 := by rcases hd with rfl | rfl <;> norm_num
  have hc : 0 < 12 * π / d - 2 * π := by
    rw [sub_pos, lt_div_iff₀ hd0]
    nlinarith [Real.pi_pos]
  exact (div_pos hc hsin).le

/-- nw113 (16): a limit of part 1's finite rows, less their apex values, at a label `(k, a, b)`, `1 ≤ a`, is at most
`K_d (10 + 8 log(1 + a + b))`. -/
theorem le_log_of_tendsto {d : ℕ} (hd : d = 4 ∨ d = 5) {R : ℕ → ℕ} {x : ℕ → ConeLabel → ℝ}
    (hx : ∀ n, FinMargin.IsMarginRow d (R n) (x n)) {P : ConeLabel} (hP : 1 ≤ P.2.1) {q : ℝ}
    (hq : Tendsto (fun n => x n P - x n coneApex) atTop (𝓝 q)) :
    q ≤ (12 * π / d - 2 * π) / Real.sin (FinMargin.gapOf d) * (10 + 8 * Real.log (1 + P.2.1 + P.2.2)) := by
  obtain ⟨k, a, b⟩ := P
  exact le_of_tendsto' hq fun n => (sub_apex_le_log hd (hx n) k hP b).2

/-- nw113 (16) for the limit rows of `exists_tendsto_isLimitRow`: `0 ≤ Q(k, a, b) ≤ K_d (10 + 8 log(1 + a + b))`
at every label with `1 ≤ a`. -/
theorem exists_tendsto_isLimitRow_le {d : ℕ} (hd : d = 4 ∨ d = 5) {x : ℕ → ConeLabel → ℝ}
    (hx : ∀ n, FinMargin.IsMarginRow d (n + 1) (x n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Q : ConeLabel → ℝ, IsLimitRow d Q ∧
      (∀ P : ConeLabel, 1 ≤ P.2.1 → Tendsto (fun m => x (φ m) P - x (φ m) coneApex) atTop (𝓝 (Q P))) ∧
      ∀ P : ConeLabel, 1 ≤ P.2.1 → 0 ≤ Q P ∧
        Q P ≤ (12 * π / d - 2 * π) / Real.sin (FinMargin.gapOf d) * (10 + 8 * Real.log (1 + P.2.1 + P.2.2)) := by
  obtain ⟨φ, hφ, Q, hQ, hlim⟩ := exists_tendsto_isLimitRow hd hx
  exact ⟨φ, hφ, Q, hQ, hlim, fun P hP =>
    ⟨hQ.nonneg P, le_log_of_tendsto hd (fun m => hx (φ m)) hP (hlim P hP)⟩⟩

/-- nw113 (16) for part 1's limit rows: rows with the margins, one of radius `n + 1` for every `n`
(`FinMargin.exists_isMarginRow`), and a subsequence along which they converge, less their apex values, to a limit row
`Q` with `0 ≤ Q(k, a, b) ≤ K_d (10 + 8 log(1 + a + b))` at every label with `1 ≤ a`. -/
theorem exists_isLimitRow_le {d : ℕ} (hd : d = 4 ∨ d = 5) :
    ∃ x : ℕ → ConeLabel → ℝ, (∀ n, FinMargin.IsMarginRow d (n + 1) (x n)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Q : ConeLabel → ℝ, IsLimitRow d Q ∧
        (∀ P : ConeLabel, 1 ≤ P.2.1 → Tendsto (fun m => x (φ m) P - x (φ m) coneApex) atTop (𝓝 (Q P))) ∧
        ∀ P : ConeLabel, 1 ≤ P.2.1 → 0 ≤ Q P ∧
          Q P ≤ (12 * π / d - 2 * π) / Real.sin (FinMargin.gapOf d) * (10 + 8 * Real.log (1 + P.2.1 + P.2.2)) := by
  choose x hx using fun n : ℕ => FinMargin.exists_isMarginRow d (n + 1) hd (Nat.le_add_left 1 n)
  exact ⟨x, hx, exists_tendsto_isLimitRow_le hd hx⟩

end

end FixedSep.LogBound
