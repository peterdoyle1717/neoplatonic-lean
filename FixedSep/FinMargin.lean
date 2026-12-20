import FixedSep.FinRow

/-!
# E1b, packet 3: the margins

For `d = 4` or `5` and `R ≥ 1`, the lattice cone `C_d` has a finite row of radius `R` with the margins
(`exists_isMarginRow`): a finite row of packet 2 (`FinRow.IsFiniteRow`), least at the apex, so `h = e^{−q}` is
largest there; at every label off the apex each angle in `[2π/3 − 2π/d, 2π/d]` (`[π/6, π/2]` for `d = 4`,
`[4π/15, 2π/5]` for `d = 5`, inside `(0, π)`); and the two angles opposite an edge from such a label summing to at
most `π − gapOf d` (`11π/12` for `d = 4`, `4π/5` for `d = 5`) (`IsMarginRow`). The row is packet 2's,
`q (k, a, b) = u (a, b)` for a flat minimizer `u`, which is at most `0`.

The excess of a face on a set `T` of values is the sum of `α_i − π/3` over its corners `i` with values in `T`
(`exc`); it is at least `0` when `T` is closed downward (`exc_nonneg`). **The superlevel identity** in one sector
(`sum_exc`): for a flat row and a set `T` without `0`, the excesses of the energy's faces sum to `2π/d − π/3` if the
apex's value is in `T` and to `0` if not. It is packet 2's derivative along the indicator of `{u ∈ T}` at the zero
row, whose angles are all `π/3`, minus the same at `u`, along a sum of positions' directions and so `0` by flatness.
Face `j` at a position off the apex is an energy face with its corners rotated, or has no free corner (`faceIdx`,
`faceRot`, `corner_secFace`, `faceIdx_mem_or`); the faces on the two sides of an edge have distinct indices but at
the apex's spoke (`faceIdx_ne`). **The angle bounds** (`potAngle_bounds`, `1 ≤ d ≤ 6`): the thresholds `{u ≤ u_i}` and
`{u < u_i}` at a corner's own value bound its angle above by `2π/d` and below by `2π/3 − 2π/d`. **The gap** (`gap`):
for `d = 5`, twice `2π/5`; for `d = 4`, if both opposite angles exceed `5π/12`, the opposite corners' values lie
below both ends of the edge, and the threshold at the larger of the two gives the two faces together an excess at
most `π/6` (`edge_gap`, `gap_four`); at the spoke the two angles are base angles of the apex face, together `π/2`.
**`h` largest at the apex** (`apex_le`): were the apex's value above the least free value `m`, the free position
farthest from the apex with value `m` would have an outward face (`secFace Q 1`) with a positive excess on the
values at most `m` (`exc_pos_of_min`), against the identity's `0`.

The accepted case analyses (nw113 §1, fixed-base §1) use the identity over the whole ball for `{h ≥ t}`, `t > 1`,
spend rotation orbits of faces, split cases by unique and tied values, and get `h` largest at the apex from the
identity on each component of a superlevel set. Here: one sector, from packet 2's derivative, for every `T` without
`0`; thresholds at each corner's own value, the same for every `d ≤ 6`; and the farthest minimizer.

The math desk's note 1 on E1c's plan (its `e` is E1c's error, not an excess here): E1c's departures from fixed-base §4
make the cones' share of `e` `O(K^{−1/4} log³K)`, not the proof's `K^{−1/2} log³K`, so the Lean proof gives `e → 0`,
not the proof's rate.

* `indVal`, `exc`, `exc_one`, `exc_two`, `exc_nonneg`, `exc_comp_perm`: the excess;
* `energyIdx`, `sum_energyIdx`, `secDeriv_sum`, `sum_exc`, `exc_le_sum`, `exc_add_le_sum`: the superlevel identity;
* `faceIdx`, `faceRot`, `corner_secFace`, `faceIdx_mem_or`, `faceIdx_ne`: the face table;
* `potAngle_le_of_exc`, `le_potAngle_of_exc`, `potAngle_bounds`: the angle bounds;
* `edge_gap`, `gap_four`, `gapOf`, `gap`: the gap;
* `exc_pos_of_min`, `apex_le`: `h` largest at the apex;
* `IsMarginRow`, `exists_isMarginRow`: the finite rows with their margins.
-/

set_option autoImplicit false

namespace FixedSep.FinMargin

noncomputable section

open FixedSep ConeLab CornerRow
open scoped Real

/-! ## The excess of an angle triple -/

open Classical in
/-- `1` on `T`, `0` off it. -/
def indVal (T : Set ℝ) (t : ℝ) : ℝ := if t ∈ T then 1 else 0

theorem indVal_of_mem {T : Set ℝ} {t : ℝ} (h : t ∈ T) : indVal T t = 1 := by simp [indVal, h]

theorem indVal_of_notMem {T : Set ℝ} {t : ℝ} (h : t ∉ T) : indVal T t = 0 := by simp [indVal, h]

theorem indVal_mul_le (T : Set ℝ) (t : ℝ) {c : ℝ} (hc : 0 ≤ c) : indVal T t * c ≤ c := by
  unfold indVal
  split_ifs <;> linarith

/-- The excess over `π/3` of the angles of `x` at its corners with values in `T`. -/
def exc (x : Fin 3 → ℝ) (T : Set ℝ) : ℝ := ∑ i, (TriPot.potAngle x i - π / 3) * indVal T (x i)

theorem forall_rot {p : Fin 3 → Prop} (i : Fin 3) (h0 : p i) (h1 : p (i + 1)) (h2 : p (i + 2)) : ∀ k, p k := by
  intro k
  rcases TriPot.fin3_cases i k with rfl | rfl | rfl <;> assumption

theorem exc_rot (x : Fin 3 → ℝ) (T : Set ℝ) (i : Fin 3) :
    exc x T = (TriPot.potAngle x i - π / 3) * indVal T (x i) +
      (TriPot.potAngle x (i + 1) - π / 3) * indVal T (x (i + 1)) +
        (TriPot.potAngle x (i + 2) - π / 3) * indVal T (x (i + 2)) :=
  sum_fin3_rot _ i

theorem sum_potAngle_rot (x : Fin 3 → ℝ) (i : Fin 3) :
    TriPot.potAngle x i + TriPot.potAngle x (i + 1) + TriPot.potAngle x (i + 2) = π := by
  rw [← sum_fin3_rot (TriPot.potAngle x) i]
  exact TriPot.sum_potAngle x

/-- With one corner in `T`, the excess is that corner's angle less `π/3`. -/
theorem exc_one (x : Fin 3 → ℝ) {T : Set ℝ} {i : Fin 3} (h0 : x i ∈ T) (h1 : x (i + 1) ∉ T)
    (h2 : x (i + 2) ∉ T) : exc x T = TriPot.potAngle x i - π / 3 := by
  rw [exc_rot x T i, indVal_of_mem h0, indVal_of_notMem h1, indVal_of_notMem h2]
  ring

/-- With two corners in `T`, the excess is `π/3` less the third corner's angle. -/
theorem exc_two (x : Fin 3 → ℝ) {T : Set ℝ} {i : Fin 3} (h0 : x i ∉ T) (h1 : x (i + 1) ∈ T)
    (h2 : x (i + 2) ∈ T) : exc x T = π / 3 - TriPot.potAngle x i := by
  have hs := sum_potAngle_rot x i
  rw [exc_rot x T i, indVal_of_notMem h0, indVal_of_mem h1, indVal_of_mem h2]
  linarith

/-- **Positive straddling terms**: on a set of values closed downward, the excess is at least `0`. -/
theorem exc_nonneg (x : Fin 3 → ℝ) {T : Set ℝ} (hT : IsLowerSet T) : 0 ≤ exc x T := by
  have hlt : ∀ i j, x i ∈ T → x j ∉ T → x i < x j := fun i j hi hj => lt_of_not_ge fun h => hj (hT h hi)
  have hs := sum_potAngle_rot x 0
  have hmax : ∀ i, x (i + 1) ∈ T → x (i + 2) ∈ T → x i ∉ T → TriPot.potAngle x i ≤ π / 3 := fun i h1 h2 h0 =>
    TriPot.potAngle_le_pi_div_three (forall_rot i le_rfl (hlt _ _ h1 h0).le (hlt _ _ h2 h0).le)
  have hmin : ∀ i, x i ∈ T → x (i + 1) ∉ T → x (i + 2) ∉ T → π / 3 ≤ TriPot.potAngle x i := fun i h0 h1 h2 =>
    TriPot.pi_div_three_le_potAngle (forall_rot i le_rfl (hlt _ _ h0 h1).le (hlt _ _ h0 h2).le)
  by_cases h0 : x 0 ∈ T <;> by_cases h1 : x (0 + 1) ∈ T <;> by_cases h2 : x (0 + 2) ∈ T
  · rw [exc_rot x T 0, indVal_of_mem h0, indVal_of_mem h1, indVal_of_mem h2]
    linarith
  · have h := hmax 2 (by simpa using h0) (by simpa using h1) (by simpa using h2)
    rw [exc_rot x T 0, indVal_of_mem h0, indVal_of_mem h1, indVal_of_notMem h2]
    simp only [zero_add] at hs h ⊢
    linarith
  · have h := hmax 1 (by simpa using h2) (by simpa using h0) (by simpa using h1)
    rw [exc_rot x T 0, indVal_of_mem h0, indVal_of_notMem h1, indVal_of_mem h2]
    simp only [zero_add] at hs h ⊢
    linarith
  · rw [exc_one x h0 h1 h2]
    linarith [hmin 0 h0 h1 h2]
  · rw [exc_two x h0 h1 h2]
    linarith [hmax 0 h1 h2 h0]
  · have h := hmin 1 (by simpa using h1) (by simpa using h2) (by simpa using h0)
    rw [exc_rot x T 0, indVal_of_notMem h0, indVal_of_mem h1, indVal_of_notMem h2]
    simp only [zero_add] at h ⊢
    linarith
  · have h := hmin 2 (by simpa using h2) (by simpa using h0) (by simpa using h1)
    rw [exc_rot x T 0, indVal_of_notMem h0, indVal_of_notMem h1, indVal_of_mem h2]
    simp only [zero_add] at h ⊢
    linarith
  · rw [exc_rot x T 0, indVal_of_notMem h0, indVal_of_notMem h1, indVal_of_notMem h2]
    simp

theorem exc_comp_perm (x : Fin 3 → ℝ) (T : Set ℝ) (σ : Equiv.Perm (Fin 3)) : exc (x ∘ σ) T = exc x T := by
  simp only [exc, TriPot.potAngle_comp_perm, Function.comp]
  exact Equiv.sum_comp σ fun i => (TriPot.potAngle x i - π / 3) * indVal T (x i)

theorem potAngle_eq_of_const {x : Fin 3 → ℝ} (h : ∀ k l, x k = x l) (i : Fin 3) : TriPot.potAngle x i = π / 3 :=
  le_antisymm (TriPot.potAngle_le_pi_div_three fun k => (h k i).le)
    (TriPot.pi_div_three_le_potAngle fun k => (h i k).le)

/-! ## The superlevel identity, one sector -/

/-- The indices of the sector energy's faces: `((a, 0), 0)` for the ray faces, `a < R`, and `(P, 1)`, `(P, 2)` for
`P` off the apex; the face of `(P, j)` is `secFace P j`. -/
def energyIdx (R : ℕ) : Finset ((ℕ × ℕ) × Fin 6) :=
  (Finset.range R).image (fun a => ((a, 0), 0)) ∪ FinRow.offApex R ×ˢ {1, 2}

theorem mem_energyIdx {R : ℕ} {e : (ℕ × ℕ) × Fin 6} :
    e ∈ energyIdx R ↔ (e.2 = 0 ∧ e.1.2 = 0 ∧ e.1.1 < R) ∨ ((e.2 = 1 ∨ e.2 = 2) ∧ e.1 ∈ FinRow.offApex R) := by
  obtain ⟨⟨x, y⟩, j⟩ := e
  simp only [energyIdx, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_product,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨a, ha, ⟨rfl, rfl⟩, rfl⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨rfl, rfl, ha⟩
    · exact Or.inr ⟨h2, h1⟩
  · rintro (⟨rfl, rfl, h⟩ | ⟨h2, h1⟩)
    · exact Or.inl ⟨x, h, ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨h1, h2⟩

theorem sum_energyIdx (R : ℕ) (g : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) → ℝ) :
    ∑ e ∈ energyIdx R, g (FinRow.secFace e.1 e.2) = ∑ a ∈ Finset.range R, g (FinRow.secFace (a, 0) 0) +
      ∑ P ∈ FinRow.offApex R, (g (FinRow.secFace P 1) + g (FinRow.secFace P 2)) := by
  rw [energyIdx, Finset.sum_union, Finset.sum_image, Finset.sum_product]
  · simp [Finset.sum_pair (show (1 : Fin 6) ≠ 2 by decide)]
  · intro a _ b _ h
    simpa using h
  · rw [Finset.disjoint_left]
    rintro ⟨P, j⟩ h1 h2
    simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h1
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at h2
    obtain ⟨a, _, _, rfl⟩ := h1
    obtain ⟨_, h | h⟩ := h2 <;> exact absurd h (by decide)

theorem secDeriv_zero_right (d R : ℕ) (u : ℕ × ℕ → ℝ) : FinRow.secDeriv d R u 0 = 0 := by
  simp [FinRow.secDeriv, FinRow.faceDeriv, FinRow.faceVal]

theorem secDeriv_sum (d R : ℕ) (u : ℕ × ℕ → ℝ) (S : Finset (ℕ × ℕ)) :
    FinRow.secDeriv d R u (∑ Q ∈ S, FinRow.dirAt Q) = ∑ Q ∈ S, FinRow.secDeriv d R u (FinRow.dirAt Q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using secDeriv_zero_right d R u
  | insert Q S hQ ih => rw [Finset.sum_insert hQ, Finset.sum_insert hQ, FinRow.secDeriv_add, ih]

theorem potAngle_zero_row (F : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) (i : Fin 3) :
    TriPot.potAngle (FinRow.faceVal 0 F) i = π / 3 :=
  potAngle_eq_of_const (fun _ _ => rfl) i

theorem secDefect_zero_row (Q : ℕ × ℕ) : FinRow.secDefect 0 Q = 0 := by
  simp only [FinRow.secDefect, potAngle_zero_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem apexDefect_zero_row (d : ℕ) : FinRow.apexDefect d 0 = 2 * π / d - π / 3 := by
  simp only [FinRow.apexDefect, potAngle_zero_row]

theorem faceDeriv_sub (u : ℕ × ℕ → ℝ) (T : Set ℝ) (F : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :
    FinRow.faceDeriv u (fun X => indVal T (u X)) F - FinRow.faceDeriv 0 (fun X => indVal T (u X)) F =
      exc (FinRow.faceVal u F) T := by
  simp only [FinRow.faceDeriv, exc, potAngle_zero_row, ← Finset.sum_sub_distrib, ← sub_mul]
  rfl

/-- **The superlevel identity**, one sector: for a flat row and a set `T` of values without `0`, the excesses of the
faces at their corners with values in `T` sum to `2π/d − π/3` if the apex's value is in `T`, and to `0` if not. -/
theorem sum_exc {d R : ℕ} (hR : 0 < R) {u : ℕ × ℕ → ℝ} (hu : FinRow.IsSupp R u)
    (hapex : FinRow.apexDefect d u = 0) (hflat : ∀ Q ∈ FinRow.offApex R, FinRow.secDefect u Q = 0)
    {T : Set ℝ} (hT0 : (0 : ℝ) ∉ T) :
    ∑ e ∈ energyIdx R, exc (FinRow.faceVal u (FinRow.secFace e.1 e.2)) T =
      indVal T (u (0, 0)) * (2 * π / d - π / 3) := by
  classical
  set S := (FinRow.freePos R).filter (fun X => u X ∈ T) with hS
  have hv : (fun X => indVal T (u X)) = ∑ Q ∈ S, FinRow.dirAt Q := by
    funext X
    rw [Finset.sum_apply]
    simp only [FinRow.dirAt]
    rw [Finset.sum_ite_eq]
    by_cases hX : X ∈ FinRow.freePos R
    · by_cases hT : u X ∈ T
      · simp [hS, hX, hT, indVal_of_mem]
      · simp [hS, hX, hT, indVal_of_notMem]
    · have h0 := hu X hX
      simp [hS, hX, h0, hT0, indVal_of_notMem]
  have h1 : FinRow.secDeriv d R u (fun X => indVal T (u X)) = 0 := by
    rw [hv, secDeriv_sum]
    refine Finset.sum_eq_zero fun Q hQ => ?_
    rcases Finset.mem_insert.1 (Finset.mem_filter.1 hQ).1 with rfl | hQo
    · rw [FinRow.secDeriv_dirAt_apex d R u hR, hapex]
    · rw [FinRow.secDeriv_dirAt d R u hQo, hflat Q hQo]
  have h2 : FinRow.secDeriv d R 0 (fun X => indVal T (u X)) = indVal T (u (0, 0)) * (2 * π / d - π / 3) := by
    rw [hv, secDeriv_sum]
    have e : ∀ Q ∈ S, FinRow.secDeriv d R 0 (FinRow.dirAt Q) = if Q = (0, 0) then 2 * π / d - π / 3 else 0 := by
      intro Q hQ
      rcases Finset.mem_insert.1 (Finset.mem_filter.1 hQ).1 with rfl | hQo
      · rw [FinRow.secDeriv_dirAt_apex d R 0 hR, if_pos rfl, apexDefect_zero_row]
      · have hne : Q ≠ (0, 0) := by
          rintro rfl
          simp [FinRow.mem_offApex] at hQo
        rw [FinRow.secDeriv_dirAt d R 0 hQo, if_neg hne, secDefect_zero_row]
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
    by_cases h : u (0, 0) ∈ T
    · have : (0, 0) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, h⟩
      simp [this, indVal_of_mem h]
    · have : (0, 0) ∉ S := fun h' => h (Finset.mem_filter.1 h').2
      simp [this, indVal_of_notMem h]
  have h3 : FinRow.secDeriv d R 0 (fun X => indVal T (u X)) - FinRow.secDeriv d R u (fun X => indVal T (u X)) =
      ∑ e ∈ energyIdx R, exc (FinRow.faceVal u (FinRow.secFace e.1 e.2)) T := by
    have e := sum_energyIdx R fun F => exc (FinRow.faceVal u F) T
    simp only at e
    rw [e]
    simp only [← faceDeriv_sub, FinRow.secDeriv, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  linarith

/-- One face's excess is at most the sum's. -/
theorem exc_le_sum {d R : ℕ} (hR : 0 < R) {u : ℕ × ℕ → ℝ} (hu : FinRow.IsSupp R u)
    (hapex : FinRow.apexDefect d u = 0) (hflat : ∀ Q ∈ FinRow.offApex R, FinRow.secDefect u Q = 0)
    {T : Set ℝ} (hT : IsLowerSet T) (hT0 : (0 : ℝ) ∉ T) {e : (ℕ × ℕ) × Fin 6} (he : e ∈ energyIdx R) :
    exc (FinRow.faceVal u (FinRow.secFace e.1 e.2)) T ≤ indVal T (u (0, 0)) * (2 * π / d - π / 3) := by
  calc _ ≤ ∑ x ∈ energyIdx R, exc (FinRow.faceVal u (FinRow.secFace x.1 x.2)) T :=
        Finset.single_le_sum (f := fun x : (ℕ × ℕ) × Fin 6 => exc (FinRow.faceVal u (FinRow.secFace x.1 x.2)) T)
          (fun x _ => exc_nonneg _ hT) he
    _ = _ := sum_exc hR hu hapex hflat hT0

/-- Two faces' excesses, at distinct indices, are at most the sum's. -/
theorem exc_add_le_sum {d R : ℕ} (hR : 0 < R) {u : ℕ × ℕ → ℝ} (hu : FinRow.IsSupp R u)
    (hapex : FinRow.apexDefect d u = 0) (hflat : ∀ Q ∈ FinRow.offApex R, FinRow.secDefect u Q = 0)
    {T : Set ℝ} (hT : IsLowerSet T) (hT0 : (0 : ℝ) ∉ T) {e e' : (ℕ × ℕ) × Fin 6} (he : e ∈ energyIdx R)
    (he' : e' ∈ energyIdx R) (hne : e ≠ e') :
    exc (FinRow.faceVal u (FinRow.secFace e.1 e.2)) T + exc (FinRow.faceVal u (FinRow.secFace e'.1 e'.2)) T ≤
      indVal T (u (0, 0)) * (2 * π / d - π / 3) := by
  classical
  calc _ = ∑ x ∈ {e, e'}, exc (FinRow.faceVal u (FinRow.secFace x.1 x.2)) T := (Finset.sum_pair hne).symm
    _ ≤ ∑ x ∈ energyIdx R, exc (FinRow.faceVal u (FinRow.secFace x.1 x.2)) T :=
        Finset.sum_le_sum_of_subset_of_nonneg (by simp [Finset.insert_subset_iff, he, he'])
          fun x _ _ => exc_nonneg _ hT
    _ = _ := sum_exc hR hu hapex hflat hT0

/-! ## The face table -/

/-- The index in `energyIdx` of face `j` at `P`: its base corner, and `0` (a ray face), `1` or `2`. -/
def faceIdx (P : ℕ × ℕ) (j : Fin 6) : (ℕ × ℕ) × Fin 6 :=
  match (j : ℕ) with
  | 0 => if 1 ≤ P.2 then ((P.1 + 1, P.2 - 1), 2) else ((P.1, 0), 0)
  | 1 => (P, 1)
  | 2 => (P, 2)
  | 3 => if 2 ≤ P.1 then ((P.1 - 1, P.2), 1) else ((P.2, 0), 0)
  | 4 => if 1 ≤ P.2 then ((P.1, P.2 - 1), 2) else ((P.1 - 1, 0), 0)
  | _ => if 1 ≤ P.2 then ((P.1, P.2 - 1), 1) else ((1, P.1 - 1), 2)

/-- The rotation of corners from the face of `faceIdx P j` to face `j` at `P`. -/
def faceRot (P : ℕ × ℕ) (j : Fin 6) : Fin 3 :=
  match (j : ℕ) with
  | 0 => if 1 ≤ P.2 then 2 else 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => if 1 ≤ P.2 then 1 else 2
  | _ => 2

theorem corner_secFace {P : ℕ × ℕ} (hP : 1 ≤ P.1) (j : Fin 6) (i : Fin 3) :
    corner (FinRow.secFace P j) i =
      corner (FinRow.secFace (faceIdx P j).1 (faceIdx P j).2) (i + faceRot P j) := by
  obtain ⟨a, b⟩ := P
  dsimp only at hP
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rcases a with _ | a <;> rcases b with _ | b <;> fin_cases j <;> fin_cases i <;>
    simp [faceIdx, faceRot, FinRow.secFace, FinRow.secNbr]

theorem faceVal_secFace (u : ℕ × ℕ → ℝ) {P : ℕ × ℕ} (hP : 1 ≤ P.1) (j : Fin 6) :
    FinRow.faceVal u (FinRow.secFace P j) =
      FinRow.faceVal u (FinRow.secFace (faceIdx P j).1 (faceIdx P j).2) ∘ Equiv.addRight (faceRot P j) := by
  funext i
  simp only [Function.comp, Equiv.coe_addRight, FinRow.faceVal]
  rw [corner_secFace hP j i]

theorem potAngle_secFace (u : ℕ × ℕ → ℝ) {P : ℕ × ℕ} (hP : 1 ≤ P.1) (j : Fin 6) (i : Fin 3) :
    TriPot.potAngle (FinRow.faceVal u (FinRow.secFace P j)) i =
      TriPot.potAngle (FinRow.faceVal u (FinRow.secFace (faceIdx P j).1 (faceIdx P j).2)) (i + faceRot P j) := by
  rw [faceVal_secFace u hP j, TriPot.potAngle_comp_perm]
  rfl

theorem exc_secFace (u : ℕ × ℕ → ℝ) (T : Set ℝ) {P : ℕ × ℕ} (hP : 1 ≤ P.1) (j : Fin 6) :
    exc (FinRow.faceVal u (FinRow.secFace P j)) T =
      exc (FinRow.faceVal u (FinRow.secFace (faceIdx P j).1 (faceIdx P j).2)) T := by
  rw [faceVal_secFace u hP j, exc_comp_perm]

/-- Face `j` at `P` is an energy face, or none of its corners is free. -/
theorem faceIdx_mem_or {R : ℕ} (hR : 0 < R) {P : ℕ × ℕ} (hP : 1 ≤ P.1) (j : Fin 6) :
    faceIdx P j ∈ energyIdx R ∨ ∀ i, corner (FinRow.secFace P j) i ∉ FinRow.freePos R := by
  obtain ⟨a, b⟩ := P
  dsimp only at hP
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  by_cases h : faceIdx (a + 1, b) j ∈ energyIdx R
  · exact Or.inl h
  refine Or.inr fun i => ?_
  rw [mem_energyIdx] at h
  rw [FinRow.mem_freePos]
  rcases a with _ | a <;> rcases b with _ | b <;> fin_cases j <;> fin_cases i <;>
    simp [faceIdx, FinRow.secFace, FinRow.secNbr, FinRow.mem_offApex] at h ⊢ <;> omega

/-- The faces on the two sides of the edge from `P` to `secNbr j P` have distinct indices, but at the apex's spoke. -/
theorem faceIdx_ne {P : ℕ × ℕ} (hP : 1 ≤ P.1) (j : Fin 6) (h : ¬(P = (1, 0) ∧ j = 4)) :
    faceIdx P j ≠ faceIdx P (j + 5) := by
  obtain ⟨a, b⟩ := P
  dsimp only at hP
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rcases a with _ | a <;> rcases b with _ | b <;> fin_cases j <;> simp [faceIdx] at h ⊢

theorem fin6_add_five_add_one (j : Fin 6) : j + 5 + 1 = j := by revert j; decide

/-! ## The angle bounds -/

theorem pi_div_six_le {d : ℕ} (hd1 : 1 ≤ d) (hd6 : d ≤ 6) : π / 6 ≤ π / d := by
  have hd : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd' : (d : ℝ) ≤ 6 := by exact_mod_cast hd6
  exact div_le_div_of_nonneg_left Real.pi_pos.le hd hd'

/-- A triple at most `0` whose excess on every set of values closed downward and without `0` is at most
`2π/d − π/3` has its angles at most `2π/d`. -/
theorem potAngle_le_of_exc {d : ℕ} (hd1 : 1 ≤ d) (hd6 : d ≤ 6) {x : Fin 3 → ℝ} (hneg : ∀ k, x k ≤ 0)
    (key : ∀ T : Set ℝ, IsLowerSet T → (0 : ℝ) ∉ T → exc x T ≤ 2 * π / d - π / 3) (i : Fin 3) :
    TriPot.potAngle x i ≤ 2 * π / d := by
  have h6 := pi_div_six_le hd1 hd6
  have h2 : 2 * π / d = 2 * (π / d) := by ring
  have hT0 : ∀ c : ℝ, c < 0 → (0 : ℝ) ∉ Set.Iic c := fun c hc h => by linarith [Set.mem_Iic.1 h]
  by_cases h1 : x (i + 1) ≤ x i <;> by_cases h2' : x (i + 2) ≤ x i
  · linarith [TriPot.potAngle_le_pi_div_three (forall_rot i le_rfl h1 h2')]
  · have hlt := lt_of_not_ge h2'
    have h := key _ (isLowerSet_Iic _) (hT0 (x i) (hlt.trans_le (hneg _)))
    rw [exc_rot x _ i, indVal_of_mem (Set.mem_Iic.2 le_rfl), indVal_of_mem (Set.mem_Iic.2 h1),
      indVal_of_notMem fun h => not_le.2 hlt (Set.mem_Iic.1 h)] at h
    linarith [TriPot.potAngle_le_potAngle x h1]
  · have hlt := lt_of_not_ge h1
    have h := key _ (isLowerSet_Iic _) (hT0 (x i) (hlt.trans_le (hneg _)))
    rw [exc_rot x _ i, indVal_of_mem (Set.mem_Iic.2 le_rfl), indVal_of_notMem fun h => not_le.2 hlt (Set.mem_Iic.1 h),
      indVal_of_mem (Set.mem_Iic.2 h2')] at h
    linarith [TriPot.potAngle_le_potAngle x h2']
  · have hlt := lt_of_not_ge h1
    have hlt' := lt_of_not_ge h2'
    have h := key _ (isLowerSet_Iic _) (hT0 (x i) (hlt.trans_le (hneg _)))
    rw [exc_one x (Set.mem_Iic.2 le_rfl) (fun h => not_le.2 hlt (Set.mem_Iic.1 h))
      (fun h => not_le.2 hlt' (Set.mem_Iic.1 h))] at h
    linarith

/-- A triple at most `0` whose excess on every set of values closed downward and without `0` is at most
`2π/d − π/3` has its angles at least `2π/3 − 2π/d`. -/
theorem le_potAngle_of_exc {d : ℕ} (hd1 : 1 ≤ d) (hd6 : d ≤ 6) {x : Fin 3 → ℝ} (hneg : ∀ k, x k ≤ 0)
    (key : ∀ T : Set ℝ, IsLowerSet T → (0 : ℝ) ∉ T → exc x T ≤ 2 * π / d - π / 3) (i : Fin 3) :
    2 * π / 3 - 2 * π / d ≤ TriPot.potAngle x i := by
  have h6 := pi_div_six_le hd1 hd6
  have h2 : 2 * π / d = 2 * (π / d) := by ring
  have hs := sum_potAngle_rot x i
  have h := key (Set.Iio (x i)) (isLowerSet_Iio _) fun h => by linarith [Set.mem_Iio.1 h, hneg i]
  by_cases h1 : x i ≤ x (i + 1) <;> by_cases h2' : x i ≤ x (i + 2)
  · linarith [TriPot.pi_div_three_le_potAngle (forall_rot i le_rfl h1 h2')]
  · have hlt := lt_of_not_ge h2'
    rw [exc_rot x _ i, indVal_of_notMem fun h => lt_irrefl _ (Set.mem_Iio.1 h),
      indVal_of_notMem fun h => not_lt.2 h1 (Set.mem_Iio.1 h), indVal_of_mem (Set.mem_Iio.2 hlt)] at h
    linarith [TriPot.potAngle_le_potAngle x h1]
  · have hlt := lt_of_not_ge h1
    rw [exc_rot x _ i, indVal_of_notMem fun h => lt_irrefl _ (Set.mem_Iio.1 h), indVal_of_mem (Set.mem_Iio.2 hlt),
      indVal_of_notMem fun h => not_lt.2 h2' (Set.mem_Iio.1 h)] at h
    linarith [TriPot.potAngle_le_potAngle x h2']
  · rw [exc_two x (fun h => lt_irrefl _ (Set.mem_Iio.1 h)) (Set.mem_Iio.2 (lt_of_not_ge h1))
      (Set.mem_Iio.2 (lt_of_not_ge h2'))] at h
    linarith

/-- An energy face's excess on a set of values closed downward and without `0` is at most `2π/d − π/3`. -/
theorem exc_le_of_mem {d R : ℕ} (hd1 : 1 ≤ d) (hd6 : d ≤ 6) (hR : 0 < R) {u : ℕ × ℕ → ℝ}
    (hu : FinRow.IsSupp R u) (hapex : FinRow.apexDefect d u = 0)
    (hflat : ∀ Q ∈ FinRow.offApex R, FinRow.secDefect u Q = 0) {e : (ℕ × ℕ) × Fin 6} (he : e ∈ energyIdx R)
    (T : Set ℝ) (hT : IsLowerSet T) (hT0 : (0 : ℝ) ∉ T) :
    exc (FinRow.faceVal u (FinRow.secFace e.1 e.2)) T ≤ 2 * π / d - π / 3 := by
  have h6 := pi_div_six_le hd1 hd6
  have h2 : 2 * π / d = 2 * (π / d) := by ring
  exact (exc_le_sum hR hu hapex hflat hT hT0 he).trans (indVal_mul_le _ _ (by linarith))

/-- **The angle bounds**: at a position off the apex, every angle of a flat row at most `0` lies in
`[2π/3 − 2π/d, 2π/d]`. -/
theorem potAngle_bounds {d R : ℕ} (hd1 : 1 ≤ d) (hd6 : d ≤ 6) (hR : 0 < R) {u : ℕ × ℕ → ℝ}
    (hu : FinRow.IsSupp R u) (hapex : FinRow.apexDefect d u = 0)
    (hflat : ∀ Q ∈ FinRow.offApex R, FinRow.secDefect u Q = 0) (hneg : ∀ X, u X ≤ 0) {P : ℕ × ℕ}
    (hP : 1 ≤ P.1) (j : Fin 6) (i : Fin 3) :
    2 * π / 3 - 2 * π / d ≤ TriPot.potAngle (FinRow.faceVal u (FinRow.secFace P j)) i ∧
      TriPot.potAngle (FinRow.faceVal u (FinRow.secFace P j)) i ≤ 2 * π / d := by
  rcases faceIdx_mem_or hR hP j with he | hpin
  · rw [potAngle_secFace u hP j i]
    have key := exc_le_of_mem hd1 hd6 hR hu hapex hflat he
    exact ⟨le_potAngle_of_exc hd1 hd6 (fun k => hneg _) key _, potAngle_le_of_exc hd1 hd6 (fun k => hneg _) key _⟩
  · have h0 : ∀ k, FinRow.faceVal u (FinRow.secFace P j) k = 0 := fun k => hu _ (hpin k)
    rw [potAngle_eq_of_const (fun k l => by rw [h0 k, h0 l]) i]
    have h6 := pi_div_six_le hd1 hd6
    have h2 : 2 * π / d = 2 * (π / d) := by ring
    constructor <;> linarith

/-! ## The gap -/

/-- The edge argument on two triples sharing the corners `0` and `1 ↔ 2`: if both angles opposite the shared edge
exceed `5π/12` only when every threshold below the edge gives the pair an excess at most `π/6`, then the two angles
sum to at most `11π/12`. -/
theorem edge_gap (x x' : Fin 3 → ℝ) (e0 : x' 0 = x 0) (e2 : x' 2 = x 1) (hx0 : x 0 ≤ 0)
    (l0 : π / 6 ≤ TriPot.potAngle x 0) (l1 : π / 6 ≤ TriPot.potAngle x 1) (l0' : π / 6 ≤ TriPot.potAngle x' 0)
    (l2' : π / 6 ≤ TriPot.potAngle x' 2) (hβ : TriPot.potAngle x 2 ≤ π / 2) (hβ' : TriPot.potAngle x' 1 ≤ π / 2)
    (key : 5 * π / 12 < TriPot.potAngle x 2 → 5 * π / 12 < TriPot.potAngle x' 1 → ∀ c : ℝ, c < 0 →
      exc x (Set.Iic c) + exc x' (Set.Iic c) ≤ π / 6) :
    TriPot.potAngle x 2 + TriPot.potAngle x' 1 ≤ 11 * π / 12 := by
  by_cases hsmall : TriPot.potAngle x 2 ≤ 5 * π / 12 ∨ TriPot.potAngle x' 1 ≤ 5 * π / 12
  · rcases hsmall with h | h <;> linarith
  push Not at hsmall
  obtain ⟨hbig, hbig'⟩ := hsmall
  have hs := sum_potAngle_rot x 0
  have hs' := sum_potAngle_rot x' 0
  simp only [zero_add] at hs hs'
  have o20 : x 2 < x 0 := lt_of_not_ge fun h => by linarith [TriPot.potAngle_le_potAngle x h]
  have o21 : x 2 < x 1 := lt_of_not_ge fun h => by linarith [TriPot.potAngle_le_potAngle x h]
  have o10 : x' 1 < x' 0 := lt_of_not_ge fun h => by linarith [TriPot.potAngle_le_potAngle x' h]
  have o12 : x' 1 < x' 2 := lt_of_not_ge fun h => by linarith [TriPot.potAngle_le_potAngle x' h]
  have hc0 : max (x 2) (x' 1) < x 0 := max_lt o20 (o10.trans_eq e0)
  have hc1 : max (x 2) (x' 1) < x 1 := max_lt o21 (o12.trans_eq e2)
  have hex : exc x (Set.Iic (max (x 2) (x' 1))) = TriPot.potAngle x 2 - π / 3 :=
    exc_one x (i := 2) (Set.mem_Iic.2 (le_max_left _ _)) (fun h => not_le.2 hc0 (Set.mem_Iic.1 h))
      (fun h => not_le.2 hc1 (Set.mem_Iic.1 h))
  have hex' : exc x' (Set.Iic (max (x 2) (x' 1))) = TriPot.potAngle x' 1 - π / 3 :=
    exc_one x' (i := 1) (Set.mem_Iic.2 (le_max_right _ _))
      (fun h => not_le.2 (hc1.trans_eq e2.symm) (Set.mem_Iic.1 h))
      (fun h => not_le.2 (hc0.trans_eq e0.symm) (Set.mem_Iic.1 h))
  have h := key hbig hbig' _ (hc0.trans_le hx0)
  rw [hex, hex'] at h
  linarith

/-- **The gap**, `d = 4`: the two angles opposite an edge from a position off the apex sum to at most `11π/12`. -/
theorem gap_four {R : ℕ} (hR : 0 < R) {u : ℕ × ℕ → ℝ} (hu : FinRow.IsSupp R u)
    (hapex : FinRow.apexDefect 4 u = 0) (hflat : ∀ Q ∈ FinRow.offApex R, FinRow.secDefect u Q = 0)
    (hneg : ∀ X, u X ≤ 0) {P : ℕ × ℕ} (hP : 1 ≤ P.1) (j : Fin 6) :
    TriPot.potAngle (FinRow.faceVal u (FinRow.secFace P j)) 2 +
      TriPot.potAngle (FinRow.faceVal u (FinRow.secFace P (j + 5))) 1 ≤ 11 * π / 12 := by
  have h4 : (2 : ℝ) * π / ((4 : ℕ) : ℝ) = π / 2 := by push_cast; ring
  have hb : ∀ (k : Fin 6) (i : Fin 3), π / 6 ≤ TriPot.potAngle (FinRow.faceVal u (FinRow.secFace P k)) i ∧
      TriPot.potAngle (FinRow.faceVal u (FinRow.secFace P k)) i ≤ π / 2 := fun k i => by
    have h := potAngle_bounds (d := 4) (by norm_num) (by norm_num) hR hu hapex hflat hneg hP k i
    rw [h4] at h
    constructor <;> linarith [h.1, h.2]
  by_cases hsp : P = (1, 0) ∧ j = 4
  · obtain ⟨rfl, rfl⟩ := hsp
    have e1 : faceIdx (1, 0) 4 = ((0, 0), 0) := rfl
    have e2 : faceIdx (1, 0) (4 + 5) = ((0, 0), 0) := rfl
    have r1 : (2 : Fin 3) + faceRot (1, 0) 4 = 1 := rfl
    have r2 : (1 : Fin 3) + faceRot (1, 0) (4 + 5) = 2 := rfl
    rw [potAngle_secFace u hP 4 2, potAngle_secFace u hP (4 + 5) 1, e1, e2, r1, r2]
    dsimp only
    have hs := sum_potAngle_rot (FinRow.faceVal u (FinRow.secFace (0, 0) 0)) 0
    simp only [zero_add] at hs
    unfold FinRow.apexDefect at hapex
    rw [h4] at hapex
    linarith [Real.pi_pos]
  have hmem : ∀ (k : Fin 6) (l : Fin 3), 5 * π / 12 < TriPot.potAngle (FinRow.faceVal u (FinRow.secFace P k)) l →
      faceIdx P k ∈ energyIdx R := by
    intro k l hl
    rcases faceIdx_mem_or hR hP k with he | hpin
    · exact he
    · have h0 : ∀ m, FinRow.faceVal u (FinRow.secFace P k) m = 0 := fun m => hu _ (hpin m)
      rw [potAngle_eq_of_const (fun m n => by rw [h0 m, h0 n]) l] at hl
      linarith [Real.pi_pos]
  refine edge_gap _ _ rfl ?_ (hneg P) (hb j 0).1 (hb j 1).1 (hb (j + 5) 0).1 (hb (j + 5) 2).1 (hb j 2).2
    (hb (j + 5) 1).2 fun hbig hbig' c hc => ?_
  · simp only [FinRow.faceVal, FinRow.secFace, corner_one, corner_two, fin6_add_five_add_one]
  · have hT0 : (0 : ℝ) ∉ Set.Iic c := fun h => by linarith [Set.mem_Iic.1 h]
    have h := exc_add_le_sum hR hu hapex hflat (isLowerSet_Iic _) hT0 (hmem j 2 hbig) (hmem (j + 5) 1 hbig')
      (faceIdx_ne hP j hsp)
    rw [← exc_secFace u _ hP j, ← exc_secFace u _ hP (j + 5)] at h
    have hind := indVal_mul_le (Set.Iic c) (u (0, 0)) (c := 2 * π / ((4 : ℕ) : ℝ) - π / 3)
      (by rw [h4]; linarith [Real.pi_pos])
    rw [h4] at h hind
    linarith

/-- The opposite-angle margin: `π/12` for `d = 4` (nw113 (1)), `π/5` for `d = 5` (fixed-base (2)). -/
def gapOf (d : ℕ) : ℝ := if d = 4 then π / 12 else π / 5

/-- **The gap**: for `d = 4` or `5`, the two angles opposite an edge from a position off the apex sum to at most
`π − gapOf d`. -/
theorem gap {d R : ℕ} (hd : d = 4 ∨ d = 5) (hR : 0 < R) {u : ℕ × ℕ → ℝ} (hu : FinRow.IsSupp R u)
    (hapex : FinRow.apexDefect d u = 0) (hflat : ∀ Q ∈ FinRow.offApex R, FinRow.secDefect u Q = 0)
    (hneg : ∀ X, u X ≤ 0) {P : ℕ × ℕ} (hP : 1 ≤ P.1) (j : Fin 6) :
    TriPot.potAngle (FinRow.faceVal u (FinRow.secFace P j)) 2 +
      TriPot.potAngle (FinRow.faceVal u (FinRow.secFace P (j + 5))) 1 ≤ π - gapOf d := by
  rcases hd with rfl | rfl
  · have := gap_four hR hu hapex hflat hneg hP j
    rw [gapOf, if_pos rfl]
    linarith
  · have h1 := (potAngle_bounds (d := 5) (by norm_num) (by norm_num) hR hu hapex hflat hneg hP j 2).2
    have h2 := (potAngle_bounds (d := 5) (by norm_num) (by norm_num) hR hu hapex hflat hneg hP (j + 5) 1).2
    have h5 : (2 : ℝ) * π / ((5 : ℕ) : ℝ) = 2 * π / 5 := by push_cast; ring
    rw [h5] at h1 h2
    rw [gapOf, if_neg (by decide : (5 : ℕ) ≠ 4)]
    linarith

/-! ## `h` largest at the apex -/

/-- A triple whose corner `0` alone is at most `m` has a positive excess on the values at most `m`. -/
theorem exc_pos_of_min (x : Fin 3 → ℝ) {m : ℝ} (h0 : x 0 ≤ m) (h1 : m < x 1) (h2 : m < x 2) :
    0 < exc x (Set.Iic m) := by
  rw [exc_one x (i := 0) (Set.mem_Iic.2 h0) (fun h => not_le.2 h1 (Set.mem_Iic.1 h))
    (fun h => not_le.2 h2 (Set.mem_Iic.1 h))]
  have := TriPot.pi_div_three_lt_potAngle (x := x) (i := 0) (forall_rot 0 le_rfl (h0.trans h1.le) (h0.trans h2.le))
    ⟨1, h0.trans_lt h1⟩
  linarith

/-- **`h` is largest at the apex**: a flat row at most `0` is least at the apex. -/
theorem apex_le {d R : ℕ} (hR : 0 < R) {u : ℕ × ℕ → ℝ} (hu : FinRow.IsSupp R u)
    (hapex : FinRow.apexDefect d u = 0) (hflat : ∀ Q ∈ FinRow.offApex R, FinRow.secDefect u Q = 0)
    (hneg : ∀ X, u X ≤ 0) (X : ℕ × ℕ) : u (0, 0) ≤ u X := by
  classical
  obtain ⟨M, hMmem, hMmin⟩ := (FinRow.freePos R).exists_min_image u ⟨(0, 0), Finset.mem_insert_self _ _⟩
  suffices h : u (0, 0) ≤ u M by
    by_cases hX : X ∈ FinRow.freePos R
    · exact h.trans (hMmin X hX)
    · rw [hu X hX]
      exact hneg _
  by_contra hcon
  push Not at hcon
  have hm : u M < 0 := hcon.trans_le (hneg _)
  obtain ⟨Q, hQS, hQmax⟩ := ((FinRow.freePos R).filter fun X => u X ≤ u M).exists_max_image
    (fun X => X.1 + X.2) ⟨M, Finset.mem_filter.2 ⟨hMmem, le_rfl⟩⟩
  obtain ⟨hQfree, hQm⟩ := Finset.mem_filter.1 hQS
  have hQoff : Q ∈ FinRow.offApex R := by
    rcases Finset.mem_insert.1 hQfree with rfl | h
    · exact absurd hQm (not_le.2 hcon)
    · exact h
  have hout : ∀ Y : ℕ × ℕ, Q.1 + Q.2 < Y.1 + Y.2 → u M < u Y := by
    intro Y hY
    by_cases hYf : Y ∈ FinRow.freePos R
    · by_contra hle
      push Not at hle
      have := hQmax Y (Finset.mem_filter.2 ⟨hYf, hle⟩)
      omega
    · rw [hu Y hYf]
      exact hm
  have hpos := exc_pos_of_min (FinRow.faceVal u (FinRow.secFace Q 1)) (m := u M) hQm
    (hout (Q.1 + 1, Q.2) (by dsimp only; omega)) (hout (Q.1, Q.2 + 1) (by dsimp only; omega))
  have he : (Q, (1 : Fin 6)) ∈ energyIdx R := mem_energyIdx.2 (Or.inr ⟨Or.inl rfl, hQoff⟩)
  have hle := exc_le_sum (T := Set.Iic (u M)) hR hu hapex hflat (isLowerSet_Iic _)
    (fun h => by linarith [Set.mem_Iic.1 h]) he
  rw [indVal_of_notMem fun h => not_le.2 hcon (Set.mem_Iic.1 h), zero_mul] at hle
  exact (not_le.2 hpos) hle

/-! ## The finite rows with their margins -/

/-- A finite row with the margins, defined for every `d` and used here for `d = 4` or `5`: `h = e^{−q}` largest at
the apex; at every label off the apex each angle in `[2π/3 − 2π/d, 2π/d]`, so in `(0, π)` when `d = 4` or `5`; the
two angles opposite an edge from such a label summing to at most `π − gapOf d`. -/
structure IsMarginRow (d R : ℕ) (q : ConeLabel → ℝ) : Prop extends FinRow.IsFiniteRow d R q where
  apex_le : ∀ P, q coneApex ≤ q P
  angle_ge : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, 2 * π / 3 - 2 * π / d ≤ labAngle q (coneFace d P j) i
  angle_le : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, labAngle q (coneFace d P j) i ≤ 2 * π / d
  gap : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j : Fin 6,
    labAngle q (coneFace d P j) 2 + labAngle q (coneFace d P (j + 5)) 1 ≤ π - gapOf d

theorem exists_isMarginRow (d R : ℕ) (hd : d = 4 ∨ d = 5) (hR : 1 ≤ R) : ∃ q, IsMarginRow d R q := by
  have hd3 : 3 ≤ d := by omega
  have hd5 : d ≤ 5 := by omega
  obtain ⟨u, hu, hmin⟩ := FinRow.exists_isMin d R hd3 hd5 hR
  obtain ⟨hapex, hflat⟩ := FinRow.flat_of_isMin hR hu hmin
  have hneg := FinRow.nonpos_of_flat (by omega) hd5 hu.1 hapex hflat
  refine ⟨fun P => u P.2, ⟨fun k a b => rfl, fun k a b ha hb => hu.2 a b ha hb, fun k a b h => hu.1.eq_zero hR h,
    fun P h1 h2 => ?_, ?_, fun P => hneg P.2⟩, fun P => apex_le hR hu.1 hapex hflat hneg P.2,
    fun P hP j i => ?_, fun P hP j i => ?_, fun P hP j => ?_⟩
  · simp only [FinRow.labAngle_coneFace]
    have := hflat P.2 (FinRow.mem_offApex.2 ⟨h1, h2⟩)
    unfold FinRow.secDefect at this
    linarith
  · simp only [FinRow.labAngle_coneApexFace, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold FinRow.apexDefect at hapex
    have hα : TriPot.potAngle (FinRow.faceVal u (FinRow.secFace (0, 0) 0)) 0 = 2 * π / d := by linarith
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    rw [hα]
    field_simp
  · rw [FinRow.labAngle_coneFace]
    exact (potAngle_bounds (by omega) (by omega) hR hu.1 hapex hflat hneg hP j i).1
  · rw [FinRow.labAngle_coneFace]
    exact (potAngle_bounds (by omega) (by omega) hR hu.1 hapex hflat hneg hP j i).2
  · rw [FinRow.labAngle_coneFace, FinRow.labAngle_coneFace]
    exact gap hd hR hu.1 hapex hflat hneg hP j

end

end FixedSep.FinMargin
