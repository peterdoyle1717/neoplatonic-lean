import FixedSep.LatGreen

/-!
# E1b part 3, packet 8: discs and rings

The first packet of step 5 of `notes/e1-trial/PLAN.md` §3 (nw113 §4, (17)–(21)), by the two-dimensional substitute
for Delmotte's estimates of `E1B3-PLAN.md`, which the math desk accepted (its check of 10-31 19:14,
`neoconvex-archive/math-desk/audits/e1b3-plan-2026-10-31/CHECK.md`). `N = latNorm` is `max(|m|, |n|, |m + n|)`
(`latNorm_eq_max`), a norm on `ℤ²` (`latNorm_add_le`, `latNorm_neg`) that moves by at most one along an edge
(`latNorm_sub_add_ustep`). `latBall x r` is the closed disc `D(x, r)`, `latOpenBall x s` the open disc `B(x, s)`,
`latLayer x ρ ρ'` the layer `ρ ≤ N(y − x) ≤ ρ'`, and `#D(x, r) ≤ (2r + 1)²` (`card_latBall_le`). For `s ≥ 1` the ring
`N(y − x) = s` is the cycle `x + latRingPt s i`, `i < 6s`, with `latRingPt s i = secPt (i / s) (s − i % s) (i % s)`:
consecutive points differ by `ustep (ringDir s i)`, `ringDir s i = i / s + 2` mod 6 (`latRingPt_succ`), the `6s`-th
point is the first (`latRingPt_six_mul`), and `latRingPt s` maps `[0, 6s)` one to one onto the ring
(`latNorm_latRingPt`, `latRingPt_inj`, `exists_latRingPt`).

For weights `w` and `u` harmonic (`latLap w u = 0`) where stated:
* (M) `le_of_le_ring`, `ge_of_ge_ring`: for `w > 0` on `B(x, s)` and `u` harmonic there, every value of `u` on
  `D(x, s)` lies between its least and largest values on the ring `N(y − x) = s`;
* (R) `sq_sub_le_ringEnergy`: for `s ≥ 1` and `w ≥ λ > 0` on the ring's `6s` steps, `(u y − u y')² ≤ (6s/λ) E_ring`
  for `y`, `y'` on the ring, `E_ring = ringEnergy w u x s` the energy of those steps;
* (C) `discEnergy_le`: for symmetric weights, `w (y + ustep j) (j + 3) = w y j`, with `0 ≤ w ≤ Λ` at the points of
  `B(x, ρ')`, `ρ < ρ'`, `u` harmonic on `B(x, ρ')` and any constant `c`, `E_x(ρ) ≤ 24Λ (ρ' − ρ)^{−2} Σ (u − c)²`,
  the sum over `latLayer x ρ ρ'`, where `E_x(ρ) = discEnergy w u x ρ` is the energy of the directed edges with both
  ends in `D(x, ρ)`.

(C)'s proof: summation by parts (`finsum_mul_latLap`) against `η² (u − c)`, `η = cutoff x ρ ρ'`, which is `1` on
`D(x, ρ)` and `0` off `B(x, ρ')` (`cutoff_eq_one`, `cutoff_eq_zero`) and changes along an edge by at most
`1/(ρ' − ρ)` (`abs_cutoff_sub_le`), and only where both ends lie in the layer (`layer_of_cutoff_ne`); then the
pointwise inequality `cacc_pt`, and twelve directed edges at each point. (M)'s: `le_zero_of_latLap_nonpos` on
`B(x, s)` for `u` less the bound, set to `0` off `D(x, s)`. (R)'s: telescoping along the ring (`abs_sub_le_ring`) and
Cauchy–Schwarz.

Departures from nw113 §4, all the plan's (its §3): Delmotte's estimates replaced by this substitute, in the proofs
((a)); explicit constants ((b)); each lemma takes its hypotheses on the discs it uses, with no equilateral fill ((d)).

The math desk's note 1 on E1c's plan (its `e` is E1c's error, not an energy here): E1c's departures from fixed-base §4
make the cones' share of `e` `O(K^{−1/4} log³K)`, not the proof's `K^{−1/2} log³K`, so the Lean proof gives `e → 0`,
not the proof's rate.

* `latNorm_eq_max`, `latNorm_ge`, `latNorm_cases`, `latNorm_add_le`, `latNorm_neg`, `latNorm_ustep`,
  `latNorm_add_ustep_le`, `latNorm_le_add_ustep`, `latNorm_sub_add_ustep`: the norm;
* `latBall`, `mem_latBall`, `card_latBall_le`: closed discs;
* `ustep_succ`, `secPt_shift`, `secPt_wrap`, `latRingPt`, `latNorm_latRingPt`, `latRingPt_succ`, `latRingPt_six_mul`,
  `secPt_sector_inj`, `latRingPt_inj`, `exists_latRingPt`: rings;
* `latOpenBall`, `mem_latOpenBall`, `le_of_le_ring`, `ge_of_ge_ring`: open discs and (M);
* `ringDir`, `ringEnergy`, `abs_sub_le_ring`, `sq_sub_le_ringEnergy`: (R);
* `abs_clamp_sub_le`, `radii_sub_pos`, `cutoff`, `cutoff_eq_one`, `cutoff_eq_zero`, `abs_cutoff_sub_le`,
  `layer_of_cutoff_ne`: the cutoff;
* `discEnergy`, `latLayer`, `mem_latLayer`, `finsum_eq_sum_of_fst`, `cacc_pt`, `discEnergy_le`: (C).
-/

set_option autoImplicit false

namespace FixedSep.LatDisc

noncomputable section

open FixedSep Seam LatDev CornerRow LatLift AvgOp LatGreen Fin.NatCast

/-! ## The norm -/

/-- `latNorm` is `max(|m|, |n|, |m + n|)`. -/
theorem latNorm_eq_max (z : ℤ × ℤ) : (latNorm z : ℤ) = max |z.1| (max |z.2| |z.1 + z.2|) := by
  obtain ⟨m, n⟩ := z
  simp only [latNorm, latPos, abs_eq_max_neg]
  split_ifs <;> (try dsimp only) <;> omega

theorem latNorm_ge (z : ℤ × ℤ) :
    |z.1| ≤ (latNorm z : ℤ) ∧ |z.2| ≤ (latNorm z : ℤ) ∧ |z.1 + z.2| ≤ (latNorm z : ℤ) := by
  rw [latNorm_eq_max]
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩

theorem latNorm_cases (z : ℤ × ℤ) :
    (latNorm z : ℤ) = |z.1| ∨ (latNorm z : ℤ) = |z.2| ∨ (latNorm z : ℤ) = |z.1 + z.2| := by
  rw [latNorm_eq_max]
  rcases max_choice |z.1| (max |z.2| |z.1 + z.2|) with h | h <;> rw [h]
  · exact Or.inl rfl
  · rcases max_choice |z.2| |z.1 + z.2| with h' | h' <;> rw [h']
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem latNorm_add_le (y z : ℤ × ℤ) : latNorm (y + z) ≤ latNorm y + latNorm z := by
  have hy := latNorm_ge y
  have hz := latNorm_ge z
  have a1 := abs_add_le y.1 z.1
  have a2 := abs_add_le y.2 z.2
  have a3 : |y.1 + z.1 + (y.2 + z.2)| ≤ |y.1 + y.2| + |z.1 + z.2| := by
    rw [show y.1 + z.1 + (y.2 + z.2) = (y.1 + y.2) + (z.1 + z.2) by ring]
    exact abs_add_le _ _
  have h := latNorm_cases (y + z)
  simp only [Prod.fst_add, Prod.snd_add] at h
  zify
  rcases h with h | h | h <;> linarith [hy.1, hy.2.1, hy.2.2, hz.1, hz.2.1, hz.2.2]

theorem latNorm_neg (z : ℤ × ℤ) : latNorm (-z) = latNorm z := by
  have h1 := latNorm_eq_max z
  have h2 := latNorm_eq_max (-z)
  simp only [Prod.fst_neg, Prod.snd_neg, abs_eq_max_neg] at h1 h2
  omega

theorem latNorm_ustep (j : Fin 6) : latNorm (ustep j) = 1 := by
  simp [latNorm, latPos_ustep]

theorem latNorm_add_ustep_le (y : ℤ × ℤ) (j : Fin 6) : latNorm (y + ustep j) ≤ latNorm y + 1 := by
  have h := latNorm_add_le y (ustep j)
  rwa [latNorm_ustep] at h

theorem latNorm_le_add_ustep (y : ℤ × ℤ) (j : Fin 6) : latNorm y ≤ latNorm (y + ustep j) + 1 := by
  have h := latNorm_add_le (y + ustep j) (-(ustep j))
  rwa [add_neg_cancel_right, latNorm_neg, latNorm_ustep] at h

/-- Along an edge the distance to `x` changes by at most one. -/
theorem latNorm_sub_add_ustep (x y : ℤ × ℤ) (j : Fin 6) :
    latNorm (y + ustep j - x) ≤ latNorm (y - x) + 1 ∧ latNorm (y - x) ≤ latNorm (y + ustep j - x) + 1 := by
  rw [show y + ustep j - x = y - x + ustep j by abel]
  exact ⟨latNorm_add_ustep_le _ j, latNorm_le_add_ustep _ j⟩

/-! ## Discs -/

/-- The closed disc `D(x, r)`: the points `y` with `latNorm (y − x) ≤ r`. -/
def latBall (x : ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2 - r) (x.2 + r)).filter fun y => latNorm (y - x) ≤ r

theorem mem_latBall {x y : ℤ × ℤ} {r : ℕ} : y ∈ latBall x r ↔ latNorm (y - x) ≤ r := by
  have hb := latNorm_bounds (y - x)
  simp only [latBall, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst_sub, Prod.snd_sub] at hb ⊢
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, h⟩ <;> omega

/-- The disc lies in a square of side `2r`. -/
theorem card_latBall_le (x : ℤ × ℤ) (r : ℕ) : (latBall x r).card ≤ (2 * r + 1) ^ 2 := by
  refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have h1 : (x.1 + r + 1 - (x.1 - r)).toNat = 2 * r + 1 := by omega
  have h2 : (x.2 + r + 1 - (x.2 - r)).toNat = 2 * r + 1 := by omega
  rw [h1, h2, sq]

/-! ## Rings -/

theorem ustep_succ (k : Fin 6) : ustep (k + 1) = ustep k + ustep (k + 2) := by
  fin_cases k <;> rfl

/-- Along a ring, inside a sector: one step back along `ustep k`, one forward along `ustep (k + 1)`. -/
theorem secPt_shift (k : Fin 6) (a b : ℕ) : secPt k a (b + 1) = secPt k (a + 1) b + ustep (k + 2) := by
  simp only [secPt, Nat.cast_add, Nat.cast_one, add_smul, one_smul, ustep_succ k]
  abel

/-- Along a ring, from the last point of sector `k` to the first of sector `k + 1`. -/
theorem secPt_wrap (k : Fin 6) (b : ℕ) : secPt (k + 1) (b + 1) 0 = secPt k 1 b + ustep (k + 2) := by
  simp only [secPt, Nat.cast_add, Nat.cast_one, add_smul, one_smul, Nat.cast_zero, zero_smul, add_zero,
    ustep_succ k]
  abel

/-- The `i`-th point of the ring `latNorm = s`: `secPt (i / s) (s − i % s) (i % s)`, the sector taken mod 6. -/
def latRingPt (s i : ℕ) : ℤ × ℤ := secPt ((i / s : ℕ) : Fin 6) (s - i % s) (i % s)

theorem latNorm_latRingPt {s : ℕ} (hs : 1 ≤ s) (i : ℕ) : latNorm (latRingPt s i) = s := by
  have h := Nat.mod_lt i (by omega : 0 < s)
  unfold latRingPt
  rw [latNorm_secPt _ (by omega)]
  omega

/-- Consecutive ring points differ by `ustep (k + 2)` in sector `k`. -/
theorem latRingPt_succ {s : ℕ} (hs : 1 ≤ s) (i : ℕ) :
    latRingPt s (i + 1) = latRingPt s i + ustep (((i / s : ℕ) : Fin 6) + 2) := by
  have hr := Nat.mod_lt i (by omega : 0 < s)
  have hi := Nat.mod_add_div i s
  unfold latRingPt
  rcases Nat.lt_or_ge (i % s + 1) s with h | h
  · have hq : (i + 1) / s = i / s ∧ (i + 1) % s = i % s + 1 :=
      (Nat.div_mod_unique (by omega)).2 ⟨by linarith, h⟩
    rw [hq.1, hq.2, show s - i % s = s - (i % s + 1) + 1 by omega]
    exact secPt_shift _ _ _
  · have hq : (i + 1) / s = i / s + 1 ∧ (i + 1) % s = 0 :=
      (Nat.div_mod_unique (by omega)).2 ⟨by rw [mul_add]; omega, by omega⟩
    have hw := secPt_wrap ((i / s : ℕ) : Fin 6) (i % s)
    rw [show i % s + 1 = s by omega] at hw
    rw [hq.1, hq.2, Nat.sub_zero, Nat.cast_add, Nat.cast_one, show s - i % s = 1 by omega]
    exact hw

/-- The ring closes: its `6s`-th point is its first. -/
theorem latRingPt_six_mul {s : ℕ} (hs : 1 ≤ s) : latRingPt s (6 * s) = latRingPt s 0 := by
  have h1 : 6 * s / s = 6 := Nat.mul_div_cancel 6 (by omega)
  have h2 : 6 * s % s = 0 := Nat.mul_mod_left 6 s
  unfold latRingPt
  rw [h1, h2, Nat.zero_div, Nat.zero_mod]
  rfl

theorem secPt_sector_inj {k k' : Fin 6} {a b : ℕ} (ha : 1 ≤ a) (h : secPt k a b = secPt k' a b) : k = k' := by
  fin_cases k <;> fin_cases k' <;> simp [secPt, ustep] at h ⊢ <;> omega

theorem latRingPt_inj {s : ℕ} (hs : 1 ≤ s) {i i' : ℕ} (hi : i < 6 * s) (hi' : i' < 6 * s)
    (h : latRingPt s i = latRingPt s i') : i = i' := by
  have hr := Nat.mod_lt i (by omega : 0 < s)
  have hr' := Nat.mod_lt i' (by omega : 0 < s)
  have hpos := congrArg latPos h
  unfold latRingPt at hpos h
  rw [latPos_secPt _ (by omega), latPos_secPt _ (by omega)] at hpos
  have hb : i % s = i' % s := (Prod.mk.inj hpos).2
  rw [hb, show s - i' % s = s - i' % s from rfl] at h
  have hk := secPt_sector_inj (by omega) h
  have hq : i / s < 6 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)
  have hq' : i' / s < 6 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by linarith)
  have hv := congrArg Fin.val hk
  rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq'] at hv
  rw [← Nat.mod_add_div i s, ← Nat.mod_add_div i' s, hb, hv]

theorem exists_latRingPt {s : ℕ} (hs : 1 ≤ s) {z : ℤ × ℤ} (hz : latNorm z = s) : ∃ i < 6 * s, latRingPt s i = z := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [latNorm_zero] at hz
    omega
  obtain ⟨k, a, b, ha, rfl⟩ := exists_secPt_of_ne_zero hz0
  rw [latNorm_secPt k ha b] at hz
  have hk := k.isLt
  refine ⟨s * k + b, by nlinarith, ?_⟩
  have hq : (s * k + b) / s = k ∧ (s * k + b) % s = b := (Nat.div_mod_unique (by omega)).2 ⟨by ring, by omega⟩
  unfold latRingPt
  rw [hq.1, hq.2, Fin.cast_val_eq_self, show s - b = a by omega]

/-! ## The maximum principle on discs -/

/-- The open disc `B(x, s)`: the points `y` with `latNorm (y − x) < s`. -/
def latOpenBall (x : ℤ × ℤ) (s : ℕ) : Finset (ℤ × ℤ) := (latBall x s).filter fun y => latNorm (y - x) < s

theorem mem_latOpenBall {x y : ℤ × ℤ} {s : ℕ} : y ∈ latOpenBall x s ↔ latNorm (y - x) < s := by
  simp only [latOpenBall, Finset.mem_filter, mem_latBall]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- **The maximum principle on a disc**: for weights positive on `B(x, s)` and `u` harmonic there, a bound for `u`
on the ring `latNorm (y − x) = s` holds on `D(x, s)`. -/
theorem le_of_le_ring {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ} {x : ℤ × ℤ} {s : ℕ} {M : ℝ}
    (hw : ∀ y, latNorm (y - x) < s → ∀ j, 0 < w y j) (hu : ∀ y, latNorm (y - x) < s → latLap w u y = 0)
    (hM : ∀ y, latNorm (y - x) = s → u y ≤ M) {z : ℤ × ℤ} (hz : latNorm (z - x) ≤ s) : u z ≤ M := by
  obtain ⟨v, hv⟩ : ∃ v : ℤ × ℤ → ℝ, ∀ y, v y = if latNorm (y - x) ≤ s then u y - M else 0 := ⟨_, fun _ => rfl⟩
  have hout : ∀ y ∉ latOpenBall x s, v y ≤ 0 := by
    intro y hy
    rw [mem_latOpenBall, not_lt] at hy
    rw [hv]
    split_ifs with h
    · linarith [hM y (le_antisymm h hy)]
    · exact le_rfl
  have hL : ∀ y ∈ latOpenBall x s, latLap w v y ≤ 0 := by
    intro y hy
    have hy' := mem_latOpenBall.1 hy
    have e : latLap w v y = latLap w u y := by
      unfold latLap
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := (latNorm_sub_add_ustep x y j).1
      rw [hv, hv, if_pos hy'.le, if_pos (show latNorm (y + ustep j - x) ≤ s by omega)]
      ring
    rw [e, hu y hy']
  have key := le_zero_of_latLap_nonpos (fun y hy => hw y (mem_latOpenBall.1 hy)) hout hL z
  rw [hv, if_pos hz] at key
  linarith

theorem ge_of_ge_ring {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ} {x : ℤ × ℤ} {s : ℕ} {m : ℝ}
    (hw : ∀ y, latNorm (y - x) < s → ∀ j, 0 < w y j) (hu : ∀ y, latNorm (y - x) < s → latLap w u y = 0)
    (hm : ∀ y, latNorm (y - x) = s → m ≤ u y) {z : ℤ × ℤ} (hz : latNorm (z - x) ≤ s) : m ≤ u z := by
  have hu' : ∀ y, latNorm (y - x) < s → latLap w (fun y => -u y) y = 0 := by
    intro y hy
    have e : latLap w (fun y => -u y) y = -latLap w u y := by
      simp only [latLap, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, hu y hy, neg_zero]
  have h : -u z ≤ -m := le_of_le_ring (u := fun y => -u y) (M := -m) hw hu' (fun y hy => neg_le_neg (hm y hy)) hz
  linarith

/-! ## The oscillation on a ring -/

/-- The direction of the step from the `i`-th point of the ring of radius `s` to the next. -/
def ringDir (s i : ℕ) : Fin 6 := ((i / s : ℕ) : Fin 6) + 2

/-- The energy of `u` along the ring of radius `s` about `x`: its `6s` steps, each counted once. -/
def ringEnergy (w : ℤ × ℤ → Fin 6 → ℝ) (u : ℤ × ℤ → ℝ) (x : ℤ × ℤ) (s : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (6 * s),
    w (x + latRingPt s i) (ringDir s i) * (u (x + latRingPt s i) - u (x + latRingPt s i + ustep (ringDir s i))) ^ 2

theorem abs_sub_le_ring (u : ℤ × ℤ → ℝ) (x : ℤ × ℤ) {s i i' : ℕ} (hii : i ≤ i') (hi' : i' ≤ 6 * s) :
    |u (x + latRingPt s i') - u (x + latRingPt s i)| ≤
      ∑ k ∈ Finset.range (6 * s), |u (x + latRingPt s (k + 1)) - u (x + latRingPt s k)| := by
  have e : ∀ n, i ≤ n → u (x + latRingPt s n) - u (x + latRingPt s i) =
      ∑ k ∈ Finset.Ico i n, (u (x + latRingPt s (k + 1)) - u (x + latRingPt s k)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ← ih]; ring
  rw [e i' hii]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
  intro k hk
  simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
  omega

/-- **The oscillation on a ring**: for weights at least `λ > 0` on its steps, two values of `u` on the ring of radius
`s` differ in square by at most `6s/λ` times the ring's energy. -/
theorem sq_sub_le_ringEnergy {w : ℤ × ℤ → Fin 6 → ℝ} (u : ℤ × ℤ → ℝ) {x : ℤ × ℤ} {s : ℕ} (hs : 1 ≤ s) {lam : ℝ}
    (hlam : 0 < lam) (hw : ∀ i < 6 * s, lam ≤ w (x + latRingPt s i) (ringDir s i)) {y y' : ℤ × ℤ}
    (hy : latNorm (y - x) = s) (hy' : latNorm (y' - x) = s) :
    (u y - u y') ^ 2 ≤ 6 * s / lam * ringEnergy w u x s := by
  obtain ⟨i, hi, hiy⟩ := exists_latRingPt hs hy
  obtain ⟨i', hi', hiy'⟩ := exists_latRingPt hs hy'
  have hy1 : y = x + latRingPt s i := by rw [hiy]; abel
  have hy1' : y' = x + latRingPt s i' := by rw [hiy']; abel
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, ∀ k, d k = u (x + latRingPt s (k + 1)) - u (x + latRingPt s k) := ⟨_, fun _ => rfl⟩
  have habs : |u y - u y'| ≤ ∑ k ∈ Finset.range (6 * s), |d k| := by
    simp only [hd]
    rcases le_total i i' with h | h
    · rw [abs_sub_comm, hy1, hy1']
      exact abs_sub_le_ring u x h hi'.le
    · rw [hy1, hy1']
      exact abs_sub_le_ring u x h hi.le
  have hdk : ∀ k ∈ Finset.range (6 * s), |d k| ^ 2 ≤ 1 / lam * (w (x + latRingPt s k) (ringDir s k) *
      (u (x + latRingPt s k) - u (x + latRingPt s k + ustep (ringDir s k))) ^ 2) := by
    intro k hk
    have hwk := hw k (Finset.mem_range.1 hk)
    have e : x + latRingPt s (k + 1) = x + latRingPt s k + ustep (ringDir s k) := by
      rw [latRingPt_succ hs, add_assoc]
      rfl
    rw [sq_abs, hd, e]
    set a := u (x + latRingPt s k)
    set b := u (x + latRingPt s k + ustep (ringDir s k))
    set W := w (x + latRingPt s k) (ringDir s k)
    have hlam' := hlam.ne'
    have h1 : 1 / lam * (W * (a - b) ^ 2) = (b - a) ^ 2 + (W - lam) / lam * (a - b) ^ 2 := by
      field_simp
      ring
    have h2 : 0 ≤ (W - lam) / lam * (a - b) ^ 2 := mul_nonneg (div_nonneg (by linarith) hlam.le) (sq_nonneg _)
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (6 * s)) (f := fun k => |d k|)
  rw [Finset.card_range] at hcs
  calc (u y - u y') ^ 2 = |u y - u y'| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ k ∈ Finset.range (6 * s), |d k|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ ((6 * s : ℕ) : ℝ) * ∑ k ∈ Finset.range (6 * s), |d k| ^ 2 := hcs
    _ ≤ ((6 * s : ℕ) : ℝ) * ∑ k ∈ Finset.range (6 * s), 1 / lam * (w (x + latRingPt s k) (ringDir s k) *
          (u (x + latRingPt s k) - u (x + latRingPt s k + ustep (ringDir s k))) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hdk) (Nat.cast_nonneg _)
    _ = 6 * s / lam * ringEnergy w u x s := by
        rw [ringEnergy, ← Finset.mul_sum]
        push_cast
        ring

/-! ## The cutoff -/

theorem abs_clamp_sub_le (a b : ℝ) : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  rw [abs_le]
  constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

theorem radii_sub_pos {ρ ρ' : ℕ} (hρ : ρ < ρ') : (0 : ℝ) < (ρ' : ℝ) - ρ := by
  have : (ρ : ℝ) < ρ' := by exact_mod_cast hρ
  linarith

/-- The cutoff `η`: `1` on `D(x, ρ)`, `0` off `B(x, ρ')`, `(ρ' − latNorm (y − x)) / (ρ' − ρ)` between. -/
def cutoff (x : ℤ × ℤ) (ρ ρ' : ℕ) (y : ℤ × ℤ) : ℝ :=
  min 1 (max 0 (((ρ' : ℝ) - latNorm (y - x)) / ((ρ' : ℝ) - ρ)))

theorem cutoff_eq_one {x y : ℤ × ℤ} {ρ ρ' : ℕ} (hρ : ρ < ρ') (hy : latNorm (y - x) ≤ ρ) : cutoff x ρ ρ' y = 1 := by
  have h1 := radii_sub_pos hρ
  have h2 : ((latNorm (y - x) : ℕ) : ℝ) ≤ ρ := by exact_mod_cast hy
  have h3 : 1 ≤ ((ρ' : ℝ) - latNorm (y - x)) / ((ρ' : ℝ) - ρ) := by
    rw [le_div_iff₀ h1]
    linarith
  unfold cutoff
  rw [max_eq_right (le_trans zero_le_one h3), min_eq_left h3]

theorem cutoff_eq_zero {x y : ℤ × ℤ} {ρ ρ' : ℕ} (hρ : ρ < ρ') (hy : ρ' ≤ latNorm (y - x)) : cutoff x ρ ρ' y = 0 := by
  have h1 := radii_sub_pos hρ
  have h2 : (ρ' : ℝ) ≤ ((latNorm (y - x) : ℕ) : ℝ) := by exact_mod_cast hy
  have h3 : ((ρ' : ℝ) - latNorm (y - x)) / ((ρ' : ℝ) - ρ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le
  unfold cutoff
  rw [max_eq_left h3, min_eq_right zero_le_one]

/-- Along an edge the cutoff changes by at most `1 / (ρ' − ρ)`. -/
theorem abs_cutoff_sub_le {x : ℤ × ℤ} {ρ ρ' : ℕ} (hρ : ρ < ρ') (y : ℤ × ℤ) (j : Fin 6) :
    |cutoff x ρ ρ' y - cutoff x ρ ρ' (y + ustep j)| ≤ 1 / ((ρ' : ℝ) - ρ) := by
  have h1 := radii_sub_pos hρ
  obtain ⟨ha, hb⟩ := latNorm_sub_add_ustep x y j
  have ha' : ((latNorm (y + ustep j - x) : ℕ) : ℝ) ≤ latNorm (y - x) + 1 := by exact_mod_cast ha
  have hb' : ((latNorm (y - x) : ℕ) : ℝ) ≤ latNorm (y + ustep j - x) + 1 := by exact_mod_cast hb
  refine (abs_clamp_sub_le _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos h1, div_le_div_iff_of_pos_right h1, abs_le]
  constructor <;> linarith

/-- Where the cutoff changes along an edge, both ends lie in the layer `ρ ≤ latNorm (· − x) ≤ ρ'`, one of them in
`B(x, ρ')`. -/
theorem layer_of_cutoff_ne {x y : ℤ × ℤ} {ρ ρ' : ℕ} (hρ : ρ < ρ') {j : Fin 6}
    (h : cutoff x ρ ρ' y ≠ cutoff x ρ ρ' (y + ustep j)) :
    ρ ≤ latNorm (y - x) ∧ latNorm (y - x) ≤ ρ' ∧ ρ ≤ latNorm (y + ustep j - x) ∧ latNorm (y + ustep j - x) ≤ ρ' ∧
      (latNorm (y - x) < ρ' ∨ latNorm (y + ustep j - x) < ρ') := by
  obtain ⟨ha, hb⟩ := latNorm_sub_add_ustep x y j
  have one : ∀ {a b : ℤ × ℤ}, latNorm (a - x) ≤ ρ → latNorm (b - x) ≤ ρ → cutoff x ρ ρ' a = cutoff x ρ ρ' b :=
    fun ha hb => by rw [cutoff_eq_one hρ ha, cutoff_eq_one hρ hb]
  have zero : ∀ {a b : ℤ × ℤ}, ρ' ≤ latNorm (a - x) → ρ' ≤ latNorm (b - x) → cutoff x ρ ρ' a = cutoff x ρ ρ' b :=
    fun ha hb => by rw [cutoff_eq_zero hρ ha, cutoff_eq_zero hρ hb]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hc
    exact h (one (by omega) (by omega))
  · by_contra hc
    exact h (zero (by omega) (by omega))
  · by_contra hc
    exact h (one (by omega) (by omega))
  · by_contra hc
    exact h (zero (by omega) (by omega))
  · by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    exact h (zero hc.1 hc.2)

/-! ## Caccioppoli's inequality -/

/-- The energy of `u` in `D(x, ρ)`: `Σ w y j (u y − u (y + ustep j))²` over the directed edges with both ends there. -/
def discEnergy (w : ℤ × ℤ → Fin 6 → ℝ) (u : ℤ × ℤ → ℝ) (x : ℤ × ℤ) (ρ : ℕ) : ℝ :=
  ∑ y ∈ latBall x ρ, ∑ j, if latNorm (y + ustep j - x) ≤ ρ then w y j * (u y - u (y + ustep j)) ^ 2 else 0

/-- The layer `ρ ≤ latNorm (y − x) ≤ ρ'`. -/
def latLayer (x : ℤ × ℤ) (ρ ρ' : ℕ) : Finset (ℤ × ℤ) := (latBall x ρ').filter fun y => ρ ≤ latNorm (y - x)

theorem mem_latLayer {x y : ℤ × ℤ} {ρ ρ' : ℕ} :
    y ∈ latLayer x ρ ρ' ↔ ρ ≤ latNorm (y - x) ∧ latNorm (y - x) ≤ ρ' := by
  rw [latLayer, Finset.mem_filter, mem_latBall, and_comm]

/-- A sum over directed edges vanishing on the edges leaving a finite set `S`, as a sum over `S`. -/
theorem finsum_eq_sum_of_fst {g : ℤ × ℤ → Fin 6 → ℝ} (S : Finset (ℤ × ℤ)) (h : ∀ y j, y ∉ S → g y j = 0) :
    ∑ᶠ e : (ℤ × ℤ) × Fin 6, g e.1 e.2 = ∑ y ∈ S, ∑ j, g y j := by
  rw [finsum_pair (finite_support_of_fst (g := fun e : (ℤ × ℤ) × Fin 6 => g e.1 e.2) S fun e he => h e.1 e.2 he)]
  refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
  by_contra hyS
  exact hy (Finset.sum_eq_zero fun j _ => h y j hyS)

/-- The pointwise inequality behind Caccioppoli's: `W ((p² + q²)/2)(a − b)² ≤ W (p − q)²(a + b)² + 2T` for
`T = W (p² a − q² b)(a − b)` and `W ≥ 0`. -/
theorem cacc_pt {W p q a b : ℝ} (hW : 0 ≤ W) : W * ((p ^ 2 + q ^ 2) / 2) * (a - b) ^ 2 ≤
    W * (p - q) ^ 2 * (a + b) ^ 2 + 2 * (W * (p ^ 2 * a - q ^ 2 * b) * (a - b)) := by
  have e : W * (p - q) ^ 2 * (a + b) ^ 2 + 2 * (W * (p ^ 2 * a - q ^ 2 * b) * (a - b)) -
      W * ((p ^ 2 + q ^ 2) / 2) * (a - b) ^ 2 =
      W * (((p + q) * (a - b) + 2 * (p - q) * (a + b)) ^ 2 / 4 + ((p - q) * (a - b)) ^ 2 / 4) := by
    ring
  have : 0 ≤ W * (((p + q) * (a - b) + 2 * (p - q) * (a + b)) ^ 2 / 4 + ((p - q) * (a - b)) ^ 2 / 4) :=
    mul_nonneg hW (by positivity)
  linarith

/-- **Caccioppoli's inequality**: for symmetric weights in `[0, Λ]` on the edges at `B(x, ρ')` and `u` harmonic on
`B(x, ρ')`, the energy in `D(x, ρ)` is at most `24 Λ (ρ' − ρ)⁻²` times the sum of `(u − c)²` over the layer
`ρ ≤ latNorm (y − x) ≤ ρ'`, for every `c`. -/
theorem discEnergy_le {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ} {x : ℤ × ℤ} {ρ ρ' : ℕ} (hρ : ρ < ρ') {Λ : ℝ}
    (hsymm : ∀ y j, w (y + ustep j) (j + 3) = w y j) (hw : ∀ y, latNorm (y - x) < ρ' → ∀ j, 0 ≤ w y j ∧ w y j ≤ Λ)
    (hu : ∀ y, latNorm (y - x) < ρ' → latLap w u y = 0) (c : ℝ) :
    discEnergy w u x ρ ≤ 24 * Λ / ((ρ' : ℝ) - ρ) ^ 2 * ∑ y ∈ latLayer x ρ ρ', (u y - c) ^ 2 := by
  classical
  have hd := radii_sub_pos hρ
  obtain ⟨v, hv⟩ : ∃ v : ℤ × ℤ → ℝ, ∀ y, v y = u y - c := ⟨_, fun _ => rfl⟩
  obtain ⟨η, hη1, hη0, hηl, hηne⟩ : ∃ η : ℤ × ℤ → ℝ, (∀ y, latNorm (y - x) ≤ ρ → η y = 1) ∧
      (∀ y, ρ' ≤ latNorm (y - x) → η y = 0) ∧ (∀ y j, |η y - η (y + ustep j)| ≤ 1 / ((ρ' : ℝ) - ρ)) ∧
      (∀ y j, η y ≠ η (y + ustep j) → ρ ≤ latNorm (y - x) ∧ latNorm (y - x) ≤ ρ' ∧
        ρ ≤ latNorm (y + ustep j - x) ∧ latNorm (y + ustep j - x) ≤ ρ' ∧
        (latNorm (y - x) < ρ' ∨ latNorm (y + ustep j - x) < ρ')) :=
    ⟨cutoff x ρ ρ', fun y h => cutoff_eq_one hρ h, fun y h => cutoff_eq_zero hρ h, abs_cutoff_sub_le hρ,
      fun y j h => layer_of_cutoff_ne hρ h⟩
  have hwe : ∀ y j, (latNorm (y - x) < ρ' ∨ latNorm (y + ustep j - x) < ρ') → 0 ≤ w y j ∧ w y j ≤ Λ := by
    rintro y j (h | h)
    · exact hw y h j
    · rw [← hsymm y j]
      exact hw _ h _
  have hΛ : 0 ≤ Λ := by
    have h := hw x (by rw [sub_self, latNorm_zero]; omega) 0
    linarith [h.1, h.2]
  have hfar : ∀ y j, ¬(latNorm (y - x) < ρ' ∨ latNorm (y + ustep j - x) < ρ') →
      η y = 0 ∧ η (y + ustep j) = 0 := by
    intro y j h
    rw [not_or, not_lt, not_lt] at h
    exact ⟨hη0 y h.1, hη0 _ h.2⟩
  have hout : ∀ y j, y ∉ latBall x ρ' → η y = 0 ∧ η (y + ustep j) = 0 := by
    intro y j hy
    rw [mem_latBall, not_le] at hy
    have := (latNorm_sub_add_ustep x y j).2
    exact ⟨hη0 y hy.le, hη0 _ (by omega)⟩
  -- the test function `η² v` and Green's identity
  obtain ⟨φ, hφ⟩ : ∃ φ : ℤ × ℤ → ℝ, ∀ y, φ y = η y ^ 2 * v y := ⟨_, fun _ => rfl⟩
  have hφ0 : ∀ y ∉ latOpenBall x ρ', φ y = 0 := by
    intro y hy
    rw [mem_latOpenBall, not_lt] at hy
    rw [hφ, hη0 y hy]
    ring
  have hgreen := finsum_mul_latLap hsymm hφ0 v
  have hlap : ∀ y, φ y * latLap w v y = 0 := by
    intro y
    by_cases hy : y ∈ latOpenBall x ρ'
    · have e : latLap w v y = latLap w u y := by
        unfold latLap
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hv, hv]
        ring
      rw [e, hu y (mem_latOpenBall.1 hy), mul_zero]
    · rw [hφ0 y hy, zero_mul]
  rw [finsum_congr hlap, finsum_zero] at hgreen
  obtain ⟨T, hT⟩ : ∃ T : ℤ × ℤ → Fin 6 → ℝ, ∀ y j,
      T y j = w y j * (φ y - φ (y + ustep j)) * (v y - v (y + ustep j)) := ⟨_, fun _ _ => rfl⟩
  have hTsum : ∑ y ∈ latBall x ρ', ∑ j, T y j = 0 := by
    have hTfar : ∀ y j, y ∉ latBall x ρ' → T y j = 0 := by
      intro y j hy
      obtain ⟨h1, h2⟩ := hout y j hy
      rw [hT, hφ, hφ, h1, h2]
      ring
    rw [← finsum_eq_sum_of_fst _ hTfar]
    have e : ∑ᶠ e : (ℤ × ℤ) × Fin 6, T e.1 e.2 = ∑ᶠ e : (ℤ × ℤ) × Fin 6,
        w e.1 e.2 * (φ e.1 - φ (e.1 + ustep e.2)) * (v e.1 - v (e.1 + ustep e.2)) :=
      finsum_congr fun e => hT e.1 e.2
    linarith
  -- the two sides of the pointwise inequality
  obtain ⟨A, hA⟩ : ∃ A : ℤ × ℤ → Fin 6 → ℝ, ∀ y j,
      A y j = w y j * ((η y ^ 2 + η (y + ustep j) ^ 2) / 2) * (v y - v (y + ustep j)) ^ 2 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ × ℤ → Fin 6 → ℝ, ∀ y j,
      B y j = w y j * (η y - η (y + ustep j)) ^ 2 * (v y + v (y + ustep j)) ^ 2 := ⟨_, fun _ _ => rfl⟩
  have hpt : ∀ y j, A y j ≤ B y j + 2 * T y j := by
    intro y j
    rw [hA, hB, hT, hφ, hφ]
    by_cases hn : latNorm (y - x) < ρ' ∨ latNorm (y + ustep j - x) < ρ'
    · exact cacc_pt (hwe y j hn).1
    · obtain ⟨h1, h2⟩ := hfar y j hn
      rw [h1, h2]
      simp
  have hAB : ∑ y ∈ latBall x ρ', ∑ j, A y j ≤ ∑ y ∈ latBall x ρ', ∑ j, B y j := by
    have h := Finset.sum_le_sum fun y (_ : y ∈ latBall x ρ') =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt y j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    linarith
  -- the energy in `D(x, ρ)` is at most `Σ A`
  have hA0 : ∀ y j, 0 ≤ A y j := by
    intro y j
    rw [hA]
    by_cases hn : latNorm (y - x) < ρ' ∨ latNorm (y + ustep j - x) < ρ'
    · exact mul_nonneg (mul_nonneg (hwe y j hn).1 (by positivity)) (sq_nonneg _)
    · obtain ⟨h1, h2⟩ := hfar y j hn
      rw [h1, h2]
      simp
  have hE : discEnergy w u x ρ ≤ ∑ y ∈ latBall x ρ', ∑ j, A y j := by
    have hsub : latBall x ρ ⊆ latBall x ρ' := fun y hy => mem_latBall.2 ((mem_latBall.1 hy).trans hρ.le)
    unfold discEnergy
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ =>
      Finset.sum_nonneg fun j _ => hA0 y j)
    refine Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun j _ => ?_
    have hy' := mem_latBall.1 hy
    split_ifs with h
    · rw [hA, hη1 y hy', hη1 _ h, hv, hv]
      exact le_of_eq (by ring)
    · exact hA0 y j
  -- `Σ B` is at most `24 Λ (ρ' − ρ)⁻²` times the sum over the layer
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 * Λ / ((ρ' : ℝ) - ρ) ^ 2 := ⟨_, rfl⟩
  have hK : 0 ≤ K := by
    rw [hKdef]
    exact div_nonneg (by linarith) (sq_nonneg _)
  obtain ⟨P, hP⟩ : ∃ P : ℤ × ℤ → ℝ, ∀ y, P y = if y ∈ latLayer x ρ ρ' then v y ^ 2 else 0 := ⟨_, fun _ => rfl⟩
  have hBP : ∀ y j, B y j ≤ K * P y + K * P (y + ustep j) := by
    intro y j
    rw [hB]
    by_cases he : η y = η (y + ustep j)
    · have h0 : w y j * (η y - η (y + ustep j)) ^ 2 * (v y + v (y + ustep j)) ^ 2 = 0 := by
        rw [he]
        ring
      rw [h0, ← mul_add]
      refine mul_nonneg hK ?_
      rw [hP, hP]
      split_ifs <;> positivity
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hηne y j he
      have hwy := hwe y j h5
      rw [hP, hP, if_pos (mem_latLayer.2 ⟨h1, h2⟩), if_pos (mem_latLayer.2 ⟨h3, h4⟩)]
      have hsq : (η y - η (y + ustep j)) ^ 2 ≤ (1 / ((ρ' : ℝ) - ρ)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hηl y j) 2
      have hv2 : (v y + v (y + ustep j)) ^ 2 ≤ 2 * (v y ^ 2 + v (y + ustep j) ^ 2) := by
        nlinarith [sq_nonneg (v y - v (y + ustep j))]
      calc w y j * (η y - η (y + ustep j)) ^ 2 * (v y + v (y + ustep j)) ^ 2
          ≤ Λ * (1 / ((ρ' : ℝ) - ρ)) ^ 2 * (2 * (v y ^ 2 + v (y + ustep j) ^ 2)) :=
            mul_le_mul (mul_le_mul hwy.2 hsq (sq_nonneg _) hΛ) hv2 (sq_nonneg _) (mul_nonneg hΛ (sq_nonneg _))
        _ = K * v y ^ 2 + K * v (y + ustep j) ^ 2 := by
            rw [hKdef, div_pow, one_pow]
            ring
  have hPT : ∀ T' : Finset (ℤ × ℤ), ∑ z ∈ T', P z ≤ ∑ z ∈ latLayer x ρ ρ', v z ^ 2 := by
    intro T'
    calc ∑ z ∈ T', P z = ∑ z ∈ T' ∩ latLayer x ρ ρ', v z ^ 2 := by
          rw [← Finset.sum_ite_mem]
          exact Finset.sum_congr rfl fun z _ => hP z
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => sq_nonneg _
  have htrans : ∀ j : Fin 6, ∑ y ∈ latBall x ρ', P (y + ustep j) ≤ ∑ y ∈ latLayer x ρ ρ', v y ^ 2 := by
    intro j
    rw [← Finset.sum_image (f := P) (g := fun y => y + ustep j) (add_left_injective (ustep j)).injOn]
    exact hPT _
  have hs1 : ∑ y ∈ latBall x ρ', ∑ _j : Fin 6, P y ≤ 6 * ∑ y ∈ latLayer x ρ ρ', v y ^ 2 := by
    have e : ∑ y ∈ latBall x ρ', ∑ _j : Fin 6, P y = 6 * ∑ y ∈ latBall x ρ', P y := by
      simp [Finset.mul_sum]
    rw [e]
    linarith [hPT (latBall x ρ')]
  have hs2 : ∑ y ∈ latBall x ρ', ∑ j : Fin 6, P (y + ustep j) ≤ 6 * ∑ y ∈ latLayer x ρ ρ', v y ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin 6, ∑ y ∈ latBall x ρ', P (y + ustep j) ≤ ∑ _j : Fin 6, ∑ y ∈ latLayer x ρ ρ', v y ^ 2 :=
          Finset.sum_le_sum fun j _ => htrans j
      _ = 6 * ∑ y ∈ latLayer x ρ ρ', v y ^ 2 := by simp
  have hs3 : ∑ y ∈ latBall x ρ', ∑ j, (K * P y + K * P (y + ustep j)) =
      K * ∑ y ∈ latBall x ρ', ∑ _j : Fin 6, P y + K * ∑ y ∈ latBall x ρ', ∑ j : Fin 6, P (y + ustep j) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hBsum : ∑ y ∈ latBall x ρ', ∑ j, B y j ≤ 12 * K * ∑ y ∈ latLayer x ρ ρ', v y ^ 2 := by
    have h := Finset.sum_le_sum fun y (_ : y ∈ latBall x ρ') =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hBP y j
    rw [hs3] at h
    linarith [mul_le_mul_of_nonneg_left hs1 hK, mul_le_mul_of_nonneg_left hs2 hK]
  have hvL : ∑ y ∈ latLayer x ρ ρ', v y ^ 2 = ∑ y ∈ latLayer x ρ ρ', (u y - c) ^ 2 :=
    Finset.sum_congr rfl fun y _ => by rw [hv]
  have hKe : 12 * K = 24 * Λ / ((ρ' : ℝ) - ρ) ^ 2 := by
    rw [hKdef]
    ring
  rw [← hKe, ← hvL]
  linarith

end

end FixedSep.LatDisc
