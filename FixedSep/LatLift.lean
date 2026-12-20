import FixedSep.FinLimit
import FixedSep.Deck

/-!
# E1b part 2, packet 5: the lift to the lattice

The first half of step 3 of `notes/e1-trial/PLAN.md` §3 (nw113 (8); `E1B2-PLAN.md` §1, §2 (a) and §3 item 5). A point
`z ≠ 0` of the lattice `L = ℤ²` is `secPt s a b = a e_s + b e_{s+1}` for a sheet `s : Fin 6` and a position `(a, b)`
with `a ≥ 1` (`exists_secPt_of_ne_zero`); `latPos z` is that position, `(0, 0)` at `0`, by `devLabel`'s if-chain
(`LatDev.lean`), whose sectors are half-open (`latPos_secPt`, `one_le_latPos_fst`). The lift of a function `u` of
positions takes at `z` the value at `z`'s position (`latLift`). Neighbour `j` of a position, `secNbr j`, sits at
`z + e_{s+j−1}` from every `z = secPt s a b` (`latPos_secPt_add`, from sheet `0` by the rotation `Deck.rotZ 1`, which
keeps `latPos`), so face `k` of `L` at `z` carries the values of the sector face `k + 1 − s` at `(a, b)`
(`rowAngle_latLift_sector`), and each of the six faces at `0` those of the apex face (`rowAngle_latLift_zero`). Hence
the lift's excess `latExcess` (the angle sum less `2π`) is minus the sector defect at `z`'s position
(`latExcess_latLift_secPt`) and six apex angles less `2π` at `0` (`latExcess_latLift_zero`); and the margins and the
gap at every position off the apex give them on every face and every edge of `L` (`IsLatMargin`,
`isLatMargin_latLift`).

A row on the cone `C_d` the same on every sheet (`rot`) is a function of positions (`rowPos`, `eq_rowPos`), its angles
those of the sector faces (`labAngle_coneFace_rowPos`, `labAngle_coneApexFace_rowPos`). Its lift has packet 3's
margins on every face of `L` and its gap on every edge when the row has them at every label off the apex
(`isLatMargin_lift`); excess `0` at `z ≠ 0` when the row is flat at the label `(0, latPos z)`
(`latExcess_lift_eq_zero`); and excess `12π/d − 2π` at `0` when the row is flat at the apex, its `d` apex angles being
equal, so each `2π/d` (`latExcess_lift_zero`). Part 1's finite rows (`FinMargin.IsMarginRow d R`, flat at the labels
with `a + b < R`) and limit rows (`FinLimit.IsLimitRow d`, flat everywhere) are such rows: the lift of a limit row has
excess `(12π/d − 2π) δ₀`, nw113 (8) at `d = 4` (`π δ₀`).

Departure (a) of `E1B2-PLAN.md` §2, accepted by the math desk (its check of the plan, 10-31 12:27, decision 1): the
lift uses the rotation `rot` only, each point of `L` having one label; nw113 copies a closed sector by the reflection
`q(a, b) = q(b, a)` (its lines 130–136), and `refl` is not used. Not here: the averaged operator (packet 6) and the
logarithmic bound (packet 7).

The math desk's note 1 on E1c's plan (its `e` is E1c's error, not an energy here): E1c's departures from fixed-base §4
make the cones' share of `e` `O(K^{−1/4} log³K)`, not the proof's `K^{−1/2} log³K`, so the Lean proof gives `e → 0`,
not the proof's rate.

* `latPos`, `latLift`, `latPos_zero`, `latPos_ustep`, `latPos_secPt`, `exists_secPt_of_ne_zero`, `one_le_latPos_fst`,
  `latPos_rotZ_one`, `latPos_secPt_zero_add`, `latPos_secPt_add`: the position of a lattice point;
* `rowAngle_add_corner`, `potAngle_comp_add`, `potAngle_apexFace`, `rowAngle_latLift_sector`, `rowAngle_latLift_zero`,
  `latExcess_latLift_secPt`, `latExcess_latLift_zero`: the lift's faces and excess;
* `IsLatMargin`, `exists_rowAngle_latLift`, `exists_gap_latLift`, `isLatMargin_latLift`: the margins on `L`;
* `rowPos`, `eq_rowPos`, `labAngle_coneFace_rowPos`, `labAngle_coneApexFace_rowPos`, `isLatMargin_lift`,
  `latExcess_lift_eq_zero`, `latExcess_lift_zero`: rows the same on every sheet;
* `isLatMargin_of_isMarginRow`, `latExcess_eq_zero_of_isMarginRow`, `latExcess_zero_of_isMarginRow`,
  `isLatMargin_of_isLimitRow`, `latExcess_eq_zero_of_isLimitRow`, `latExcess_zero_of_isLimitRow`: part 1's rows.
-/

set_option autoImplicit false

namespace FixedSep.LatLift

noncomputable section

open FixedSep Seam LatDev ConeLab CornerRow FinRow Fin.NatCast
open scoped Real

/-! ## The position of a lattice point -/

/-- The position `(a, b)` of a lattice point `z = secPt s a b`, `a ≥ 1`, and `(0, 0)` at `0`: `devLabel`'s if-chain
(`LatDev.lean`) without the sheet, the sectors half-open. -/
def latPos (z : ℤ × ℤ) : ℕ × ℕ :=
  if 1 ≤ z.1 ∧ 0 ≤ z.2 then (z.1.toNat, z.2.toNat)
  else if z.1 ≤ 0 ∧ 1 ≤ z.1 + z.2 then ((z.1 + z.2).toNat, (-z.1).toNat)
  else if 1 ≤ z.2 ∧ z.1 + z.2 ≤ 0 then (z.2.toNat, (-z.1 - z.2).toNat)
  else if z.1 ≤ -1 ∧ z.2 ≤ 0 then ((-z.1).toNat, (-z.2).toNat)
  else if 0 ≤ z.1 ∧ z.1 + z.2 ≤ -1 then ((-z.1 - z.2).toNat, z.1.toNat)
  else if z.2 ≤ -1 ∧ 0 ≤ z.1 + z.2 then ((-z.2).toNat, (z.1 + z.2).toNat)
  else (0, 0)

/-- The lift of a function of positions to the lattice: its value at the point's position. -/
def latLift (u : ℕ × ℕ → ℝ) (z : ℤ × ℤ) : ℝ := u (latPos z)

theorem latPos_zero : latPos 0 = (0, 0) := by
  simp [latPos]

theorem latPos_ustep (k : Fin 6) : latPos (ustep k) = (1, 0) := by
  fin_cases k <;> simp [ustep, latPos]

theorem latPos_secPt (s : Fin 6) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) : latPos (secPt s a b) = (a, b) := by
  fin_cases s <;> simp [secPt, ustep, latPos] <;> split_ifs <;> simp only [Prod.mk.injEq] <;> omega

/-- Every point other than `0` is `secPt s a b` with `a ≥ 1`. -/
theorem exists_secPt_of_ne_zero {z : ℤ × ℤ} (hz : z ≠ 0) : ∃ (s : Fin 6) (a b : ℕ), 1 ≤ a ∧ z = secPt s a b := by
  obtain ⟨m, n⟩ := z
  have h0 : ¬(m = 0 ∧ n = 0) := fun h => hz (by simp [h.1, h.2])
  rcases (by omega : (1 ≤ m ∧ 0 ≤ n) ∨ (m ≤ 0 ∧ 1 ≤ m + n) ∨ (1 ≤ n ∧ m + n ≤ 0) ∨ (m ≤ -1 ∧ n ≤ 0) ∨
      (0 ≤ m ∧ m + n ≤ -1) ∨ (n ≤ -1 ∧ 0 ≤ m + n)) with h | h | h | h | h | h
  · exact ⟨0, m.toNat, n.toNat, by omega, by rw [(secPt_vals _ _).1]; ext <;> simp <;> omega⟩
  · exact ⟨1, (m + n).toNat, (-m).toNat, by omega, by rw [(secPt_vals _ _).2.1]; ext <;> simp <;> omega⟩
  · exact ⟨2, n.toNat, (-m - n).toNat, by omega, by rw [(secPt_vals _ _).2.2.1]; ext <;> simp <;> omega⟩
  · exact ⟨3, (-m).toNat, (-n).toNat, by omega, by rw [(secPt_vals _ _).2.2.2.1]; ext <;> simp <;> omega⟩
  · exact ⟨4, (-m - n).toNat, m.toNat, by omega, by rw [(secPt_vals _ _).2.2.2.2.1]; ext <;> simp <;> omega⟩
  · exact ⟨5, (-n).toNat, (m + n).toNat, by omega, by rw [(secPt_vals _ _).2.2.2.2.2]; ext <;> simp <;> omega⟩

theorem one_le_latPos_fst {z : ℤ × ℤ} (hz : z ≠ 0) : 1 ≤ (latPos z).1 := by
  obtain ⟨s, a, b, ha, rfl⟩ := exists_secPt_of_ne_zero hz
  rw [latPos_secPt s ha b]
  exact ha

/-- The rotation by a sixth of a turn, `ustep k ↦ ustep (k + 1)`, keeps the position. -/
theorem latPos_rotZ_one (z : ℤ × ℤ) : latPos (Deck.rotZ 1 z) = latPos z := by
  obtain ⟨m, n⟩ := z
  have e : Deck.rotZ 1 (m, n) = (-n, m + n) := by
    ext <;> simp [Deck.rotZ, ustep]
  rw [e]
  simp only [latPos]
  split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega

/-- Neighbour `k + 1` of a position in sheet `0`. -/
theorem latPos_secPt_zero_add (k : Fin 6) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    latPos (secPt 0 a b + ustep k) = secNbr (k + 1) (a, b) := by
  rw [(secPt_vals a b).1]
  fin_cases k <;> simp [ustep, latPos, secNbr] <;> split_ifs <;>
    simp only [Prod.mk.injEq, true_and, and_true] <;> omega

/-- **The neighbours** (departure (a)): from `z = secPt s a b`, the step `ustep k` leads to the position's neighbour
`k + 1 − s`; so neighbour `j` sits at `z + ustep (s + j − 1)` whatever the sheet. -/
theorem latPos_secPt_add (s k : Fin 6) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    latPos (secPt s a b + ustep k) = secNbr (k + 1 - s) (a, b) := by
  have shift : ∀ s' k' : Fin 6,
      latPos (secPt (s' + 1) a b + ustep k') = latPos (secPt s' a b + ustep (k' - 1)) := by
    intro s' k'
    conv_lhs => rw [← sub_add_cancel k' 1, ← Deck.rotZ_secPt, ← Deck.rotZ_ustep, ← Deck.rotZ_add, latPos_rotZ_one]
  have key : ∀ (n : ℕ) (k' : Fin 6),
      latPos (secPt (n : Fin 6) a b + ustep k') = secNbr (k' + 1 - (n : Fin 6)) (a, b) := by
    intro n
    induction n with
    | zero => intro k'; simpa using latPos_secPt_zero_add k' ha b
    | succ n ih =>
      intro k'
      rw [Nat.cast_succ, shift, ih]
      congr 1
      abel
  simpa using key s.val k

/-! ## The lift's faces and excess -/

theorem rowAngle_add_corner {ι : Type*} (q : ι → ℝ) (F : ι × ι × ι) (c i : Fin 3) :
    rowAngle q F (c + i) = TriPot.potAngle (fun l => q (corner F (c + l))) i := by
  simp only [rowAngle, TriPot.potAngle, add_assoc]

theorem potAngle_comp_add (y : Fin 3 → ℝ) (c i : Fin 3) :
    TriPot.potAngle (fun l => y (c + l)) i = TriPot.potAngle y (c + i) := by
  simp only [TriPot.potAngle, add_assoc]

/-- The apex face `((0, 0), (1, 0), (1, 0))` is the sector face `3` at `(1, 0)`, its corners turned. -/
theorem potAngle_apexFace (u : ℕ × ℕ → ℝ) (i : Fin 3) :
    TriPot.potAngle (faceVal u (secFace (0, 0) 0)) i = TriPot.potAngle (faceVal u (secFace (1, 0) 3)) (2 + i) := by
  rw [← potAngle_comp_add]
  congr 1
  funext l
  fin_cases l <;> rfl

/-- Face `k` of the lattice at `z = secPt s a b` carries the values of the sector face `k + 1 − s` at `(a, b)`. -/
theorem rowAngle_latLift_sector (u : ℕ × ℕ → ℝ) (s : Fin 6) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) (k : Fin 6) (i : Fin 3) :
    rowAngle (latLift u) (sector (secPt s a b) k).1 ((sector (secPt s a b) k).2 + i) =
      TriPot.potAngle (faceVal u (secFace (a, b) (k + 1 - s))) i := by
  rw [rowAngle_add_corner]
  congr 1
  funext l
  obtain ⟨h0, h1, h2⟩ := corner_sector (secPt s a b) k
  have e : k + 1 + 1 - s = k + 1 - s + 1 := by abel
  fin_cases l
  · simp [h0, latLift, faceVal, secFace, latPos_secPt s ha b]
  · simp [h1, latLift, faceVal, secFace, latPos_secPt_add s k ha b]
  · simp [h2, latLift, faceVal, secFace, latPos_secPt_add s (k + 1) ha b, e]

/-- Each face of the lattice at `0` carries the values of the apex face. -/
theorem rowAngle_latLift_zero (u : ℕ × ℕ → ℝ) (k : Fin 6) (i : Fin 3) :
    rowAngle (latLift u) (sector 0 k).1 ((sector 0 k).2 + i) = TriPot.potAngle (faceVal u (secFace (0, 0) 0)) i := by
  rw [rowAngle_add_corner]
  congr 1
  funext l
  obtain ⟨h0, h1, h2⟩ := corner_sector (0 : ℤ × ℤ) k
  fin_cases l
  · simp [h0, latLift, faceVal, secFace, latPos_zero]
  · simp [h1, latLift, faceVal, secFace, secNbr, latPos_ustep]
  · simp [h2, latLift, faceVal, secFace, secNbr, latPos_ustep]

/-- At `z = secPt s a b` the lift's excess is minus the sector defect at `(a, b)`. -/
theorem latExcess_latLift_secPt (u : ℕ × ℕ → ℝ) (s : Fin 6) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    latExcess (latLift u) (secPt s a b) = -secDefect u (a, b) := by
  have h : ∀ k : Fin 6, rowAngle (latLift u) (sector (secPt s a b) k).1 (sector (secPt s a b) k).2 =
      TriPot.potAngle (faceVal u (secFace (a, b) (k + (1 - s)))) 0 := by
    intro k
    have := rowAngle_latLift_sector u s ha b k 0
    rw [add_zero] at this
    rw [this, add_sub_assoc]
  unfold latExcess secDefect
  rw [starSum_eq_sum_sector, Finset.sum_congr rfl fun k _ => h k,
    Fintype.sum_equiv (Equiv.addRight (1 - s))
      (fun k => TriPot.potAngle (faceVal u (secFace (a, b) (k + (1 - s)))) 0)
      (fun j => TriPot.potAngle (faceVal u (secFace (a, b) j)) 0) fun k => rfl]
  ring

/-- At `0` the lift's excess is six apex angles less `2π`. -/
theorem latExcess_latLift_zero (u : ℕ × ℕ → ℝ) :
    latExcess (latLift u) 0 = 6 * TriPot.potAngle (faceVal u (secFace (0, 0) 0)) 0 - 2 * π := by
  have h : ∀ k : Fin 6, rowAngle (latLift u) (sector 0 k).1 (sector 0 k).2 =
      TriPot.potAngle (faceVal u (secFace (0, 0) 0)) 0 := by
    intro k
    have := rowAngle_latLift_zero u k 0
    rwa [add_zero] at this
  unfold latExcess
  rw [starSum_eq_sum_sector, Finset.sum_congr rfl fun k _ => h k]
  simp

/-! ## The margins on every face and edge of the lattice -/

/-- A function on the lattice with packet 3's margins (`FinMargin.IsMarginRow`) on every face and its gap on every
edge: each angle of face `k` at `z` (at the corner `i` places past `z`) in `[2π/3 − 2π/d, 2π/d]`, and the two angles
opposite the edge from `z` to `z + ustep j`, at the third corners of the faces `j` and `j + 5` at `z`, summing to at
most `π − gapOf d`. -/
structure IsLatMargin (d : ℕ) (v : ℤ × ℤ → ℝ) : Prop where
  angle_ge : ∀ (z : ℤ × ℤ) (k : Fin 6) (i : Fin 3),
    2 * π / 3 - 2 * π / d ≤ rowAngle v (sector z k).1 ((sector z k).2 + i)
  angle_le : ∀ (z : ℤ × ℤ) (k : Fin 6) (i : Fin 3), rowAngle v (sector z k).1 ((sector z k).2 + i) ≤ 2 * π / d
  gap : ∀ (z : ℤ × ℤ) (j : Fin 6),
    rowAngle v (sector z j).1 ((sector z j).2 + 2) + rowAngle v (sector z (j + 5)).1 ((sector z (j + 5)).2 + 1) ≤
      π - FinMargin.gapOf d

/-- Every angle of the lift is an angle of a sector face at a position off the apex; at `0`, of face `3` at
`(1, 0)`. -/
theorem exists_rowAngle_latLift (u : ℕ × ℕ → ℝ) (z : ℤ × ℤ) (k : Fin 6) (i : Fin 3) :
    ∃ (P : ℕ × ℕ) (j : Fin 6) (i' : Fin 3), 1 ≤ P.1 ∧
      rowAngle (latLift u) (sector z k).1 ((sector z k).2 + i) = TriPot.potAngle (faceVal u (secFace P j)) i' := by
  by_cases hz : z = 0
  · subst hz
    exact ⟨(1, 0), 3, 2 + i, le_rfl, by rw [rowAngle_latLift_zero, potAngle_apexFace]⟩
  · obtain ⟨s, a, b, ha, rfl⟩ := exists_secPt_of_ne_zero hz
    exact ⟨(a, b), k + 1 - s, i, ha, rowAngle_latLift_sector u s ha b k i⟩

/-- The two angles of the lift opposite an edge are those opposite an edge from a position off the apex; at `0`, the
edge to `(0, 0)` from `(1, 0)`. -/
theorem exists_gap_latLift (u : ℕ × ℕ → ℝ) (z : ℤ × ℤ) (j : Fin 6) :
    ∃ (P : ℕ × ℕ) (j' : Fin 6), 1 ≤ P.1 ∧
      rowAngle (latLift u) (sector z j).1 ((sector z j).2 + 2) +
          rowAngle (latLift u) (sector z (j + 5)).1 ((sector z (j + 5)).2 + 1) =
        TriPot.potAngle (faceVal u (secFace P j')) 2 + TriPot.potAngle (faceVal u (secFace P (j' + 5))) 1 := by
  by_cases hz : z = 0
  · subst hz
    refine ⟨(1, 0), 4, le_rfl, ?_⟩
    have e4 : TriPot.potAngle (faceVal u (secFace (1, 0) 4)) 2 = TriPot.potAngle (faceVal u (secFace (0, 0) 0)) 1 := by
      simp only [TriPot.potAngle, faceVal, secFace, secNbr]
      rfl
    have e3 : TriPot.potAngle (faceVal u (secFace (1, 0) (4 + 5))) 1 =
        TriPot.potAngle (faceVal u (secFace (0, 0) 0)) 2 := by
      simp only [TriPot.potAngle, faceVal, secFace, secNbr]
      rfl
    rw [rowAngle_latLift_zero, rowAngle_latLift_zero, e4, e3, add_comm]
  · obtain ⟨s, a, b, ha, rfl⟩ := exists_secPt_of_ne_zero hz
    refine ⟨(a, b), j + 1 - s, ha, ?_⟩
    rw [rowAngle_latLift_sector u s ha b j 2, rowAngle_latLift_sector u s ha b (j + 5) 1]
    have e : j + 5 + 1 - s = j + 1 - s + 5 := by abel
    rw [e]

/-- **The margins on the lattice**: the margins and the gap at every position off the apex give them on every face
and every edge of the lattice. -/
theorem isLatMargin_latLift {d : ℕ} (u : ℕ × ℕ → ℝ)
    (hge : ∀ P : ℕ × ℕ, 1 ≤ P.1 → ∀ (j : Fin 6) (i : Fin 3),
      2 * π / 3 - 2 * π / d ≤ TriPot.potAngle (faceVal u (secFace P j)) i)
    (hle : ∀ P : ℕ × ℕ, 1 ≤ P.1 → ∀ (j : Fin 6) (i : Fin 3), TriPot.potAngle (faceVal u (secFace P j)) i ≤ 2 * π / d)
    (hgap : ∀ P : ℕ × ℕ, 1 ≤ P.1 → ∀ j : Fin 6,
      TriPot.potAngle (faceVal u (secFace P j)) 2 + TriPot.potAngle (faceVal u (secFace P (j + 5))) 1 ≤
        π - FinMargin.gapOf d) :
    IsLatMargin d (latLift u) where
  angle_ge z k i := by
    obtain ⟨P, j, i', hP, e⟩ := exists_rowAngle_latLift u z k i
    rw [e]
    exact hge P hP j i'
  angle_le z k i := by
    obtain ⟨P, j, i', hP, e⟩ := exists_rowAngle_latLift u z k i
    rw [e]
    exact hle P hP j i'
  gap z j := by
    obtain ⟨P, j', hP, e⟩ := exists_gap_latLift u z j
    rw [e]
    exact hgap P hP j'

/-! ## Rows the same on every sheet -/

/-- A row's values on sheet `0`, as a function of positions. -/
def rowPos (q : ConeLabel → ℝ) (P : ℕ × ℕ) : ℝ := q (0, P.1, P.2)

theorem eq_rowPos {q : ConeLabel → ℝ} (hrot : ∀ k a b, q (k, a, b) = q (0, a, b)) :
    q = fun P => rowPos q P.2 := by
  funext P
  obtain ⟨k, a, b⟩ := P
  exact hrot k a b

theorem labAngle_coneFace_rowPos {q : ConeLabel → ℝ} (hrot : ∀ k a b, q (k, a, b) = q (0, a, b)) (d : ℕ)
    (P : ConeLabel) (j : Fin 6) (i : Fin 3) :
    labAngle q (coneFace d P j) i = TriPot.potAngle (faceVal (rowPos q) (secFace P.2 j)) i := by
  rw [← labAngle_coneFace d (rowPos q) P j i, ← eq_rowPos hrot]

theorem labAngle_coneApexFace_rowPos {q : ConeLabel → ℝ} (hrot : ∀ k a b, q (k, a, b) = q (0, a, b)) (k : ℕ) :
    labAngle q (coneApexFace k) 0 = TriPot.potAngle (faceVal (rowPos q) (secFace (0, 0) 0)) 0 := by
  rw [← labAngle_coneApexFace (rowPos q) k, ← eq_rowPos hrot]

/-- A row the same on every sheet, with packet 3's margins and gap at every label off the apex, lifts to a function
with them on every face and edge of the lattice. -/
theorem isLatMargin_lift {d : ℕ} {q : ConeLabel → ℝ} (hrot : ∀ k a b, q (k, a, b) = q (0, a, b))
    (hge : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, 2 * π / 3 - 2 * π / d ≤ labAngle q (coneFace d P j) i)
    (hle : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, labAngle q (coneFace d P j) i ≤ 2 * π / d)
    (hgap : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j : Fin 6,
      labAngle q (coneFace d P j) 2 + labAngle q (coneFace d P (j + 5)) 1 ≤ π - FinMargin.gapOf d) :
    IsLatMargin d (latLift (rowPos q)) := by
  refine isLatMargin_latLift _ (fun P hP j i => ?_) (fun P hP j i => ?_) (fun P hP j => ?_)
  · have h := hge (0, P) hP j i
    rwa [labAngle_coneFace_rowPos hrot] at h
  · have h := hle (0, P) hP j i
    rwa [labAngle_coneFace_rowPos hrot] at h
  · have h := hgap (0, P) hP j
    rwa [labAngle_coneFace_rowPos hrot, labAngle_coneFace_rowPos hrot] at h

/-- The lift's excess is `0` at a point `z ≠ 0` whose label `(0, latPos z)` is flat. -/
theorem latExcess_lift_eq_zero {d : ℕ} {q : ConeLabel → ℝ} (hrot : ∀ k a b, q (k, a, b) = q (0, a, b))
    {z : ℤ × ℤ} (hz : z ≠ 0) (hflat : ∑ j : Fin 6, labAngle q (coneFace d (0, latPos z) j) 0 = 2 * π) :
    latExcess (latLift (rowPos q)) z = 0 := by
  obtain ⟨s, a, b, ha, rfl⟩ := exists_secPt_of_ne_zero hz
  rw [latPos_secPt s ha b] at hflat
  simp only [labAngle_coneFace_rowPos hrot] at hflat
  rw [latExcess_latLift_secPt _ s ha b]
  unfold secDefect
  rw [hflat]
  ring

/-- **The excess at `0`**: `12π/d − 2π` when the row is flat at the apex, its `d` apex angles being equal. -/
theorem latExcess_lift_zero {d : ℕ} {q : ConeLabel → ℝ} (hrot : ∀ k a b, q (k, a, b) = q (0, a, b))
    (hflat : ∑ k ∈ Finset.range d, labAngle q (coneApexFace k) 0 = 2 * π) :
    latExcess (latLift (rowPos q)) 0 = 12 * π / d - 2 * π := by
  rw [latExcess_latLift_zero]
  simp only [labAngle_coneApexFace_rowPos hrot, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hflat
  have hd : (d : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hflat
    linarith [Real.pi_pos]
  field_simp
  linarith

/-! ## Part 1's rows -/

theorem isLatMargin_of_isMarginRow {d R : ℕ} {x : ConeLabel → ℝ} (h : FinMargin.IsMarginRow d R x) :
    IsLatMargin d (latLift (rowPos x)) :=
  isLatMargin_lift h.rot h.angle_ge h.angle_le h.gap

/-- A finite row's lift has excess `0` at every point `z ≠ 0` of the disk `a + b < R`. -/
theorem latExcess_eq_zero_of_isMarginRow {d R : ℕ} {x : ConeLabel → ℝ} (h : FinMargin.IsMarginRow d R x)
    {z : ℤ × ℤ} (hz : z ≠ 0) (hR : (latPos z).1 + (latPos z).2 < R) : latExcess (latLift (rowPos x)) z = 0 :=
  latExcess_lift_eq_zero h.rot hz (h.flat (0, latPos z) (one_le_latPos_fst hz) hR)

theorem latExcess_zero_of_isMarginRow {d R : ℕ} {x : ConeLabel → ℝ} (h : FinMargin.IsMarginRow d R x) :
    latExcess (latLift (rowPos x)) 0 = 12 * π / d - 2 * π :=
  latExcess_lift_zero h.rot h.flat_apex

theorem isLatMargin_of_isLimitRow {d : ℕ} {Q : ConeLabel → ℝ} (h : FinLimit.IsLimitRow d Q) :
    IsLatMargin d (latLift (rowPos Q)) :=
  isLatMargin_lift h.rot h.angle_ge h.angle_le h.gap

/-- A limit row's lift has excess `0` at every point other than `0`. -/
theorem latExcess_eq_zero_of_isLimitRow {d : ℕ} {Q : ConeLabel → ℝ} (h : FinLimit.IsLimitRow d Q) {z : ℤ × ℤ}
    (hz : z ≠ 0) : latExcess (latLift (rowPos Q)) z = 0 :=
  latExcess_lift_eq_zero h.rot hz (h.flat (0, latPos z) (one_le_latPos_fst hz))

theorem latExcess_zero_of_isLimitRow {d : ℕ} {Q : ConeLabel → ℝ} (h : FinLimit.IsLimitRow d Q) :
    latExcess (latLift (rowPos Q)) 0 = 12 * π / d - 2 * π :=
  latExcess_lift_zero h.rot h.flat_apex

end

end FixedSep.LatLift
