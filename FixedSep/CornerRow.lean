import FixedSep.ConeLab

/-!
# E1c, packet 1: the corner rows

The lattice cone `C_d` has `d` sectors of angle `π/3`. Its labels are the triples `(k, a, b)`, `a ≥ 1`: `a` steps
along ray `k` and `b` along ray `k + 1`, the sheet `k` taken modulo `d`; every `(k, 0, 0)` is the apex (`ConeLab`).
Face `j` at a label `P` off the apex is `P, n_j P, n_{j+1} P`, `n_j = coneNbr d j`, counterclockwise in the picture
of `coneNbr_plane`. Face `k` at the apex is `apex, (k, 1, 0), (k + 1, 1, 0)`, which is face `3` at `(k, 1, 0)`
(`coneFace_three_one_zero`, `IsCornerRow.apexFace_angle`). A row `q` gives each face the product lengths
`exp (q x + q y)`, as `Discrete.angle` does.

A corner row (`IsCornerRow d q`) is flat at every label, the apex included, has a sine margin and an opposite-angle
gap, and its first differences approach those of `((p − 1)/2) log r`, `p = 6/d`, `r` the flat distance to the apex,
at the rate `log³ r / r²` of the accepted corner theorems (nw113 (4), fixed-base (6)). `CornerRowExists d` is E1b's
target, a named `Prop`. Checks: the zero row is a corner row of the flat lattice `C_6` (`isCornerRow_six_zero`) and
of neither `C_4` nor `C_5` (`not_isCornerRow_zero`); adding a constant keeps a corner row (`IsCornerRow.add_const`).
-/

set_option autoImplicit false

namespace FixedSep.CornerRow

noncomputable section

open FixedSep ConeLab
open scoped Real

/-- A label of the lattice cone: `(k, a, b)`. -/
abbrev ConeLabel := ℕ × ℕ × ℕ

/-- The apex. -/
def coneApex : ConeLabel := (0, 0, 0)

/-- The flat distance from the apex to `(k, a, b)`: `‖a + b ω‖`. -/
def coneR (P : ConeLabel) : ℝ := ‖latPt P.2.1 P.2.2‖

/-- The angle at corner `i` of `f` for the product lengths `exp (q x + q y)`: opposite the edge from corner `i + 1`
to corner `i + 2`, as `Discrete.angle`. -/
def labAngle (q : ConeLabel → ℝ) (f : ConeLabel × ConeLabel × ConeLabel) (i : Fin 3) : ℝ :=
  triAngle (Real.exp (q (corner f (i + 1)) + q (corner f (i + 2))))
    (Real.exp (q (corner f (i + 2)) + q (corner f i)))
    (Real.exp (q (corner f i) + q (corner f (i + 1))))

/-- Face `j` at a label `P` off the apex: `P, n_j P, n_{j+1} P`. -/
def coneFace (d : ℕ) (P : ConeLabel) (j : Fin 6) : ConeLabel × ConeLabel × ConeLabel :=
  (P, coneNbr d j P, coneNbr d (j + 1) P)

/-- Face `k` at the apex: `apex, (k, 1, 0), (k + 1, 1, 0)`. -/
def coneApexFace (k : ℕ) : ConeLabel × ConeLabel × ConeLabel := (coneApex, (k, 1, 0), (k + 1, 1, 0))

/-- The row minus `((p − 1)/2) log r`, `p = 6/d`. -/
def cornerDev (d : ℕ) (q : ConeLabel → ℝ) (P : ConeLabel) : ℝ :=
  q P - ((6 / (d : ℝ) - 1) / 2) * Real.log (coneR P)

/-- A corner row of the lattice cone with `d` sectors. -/
structure IsCornerRow (d : ℕ) (q : ConeLabel → ℝ) : Prop where
  /-- The sheet is taken modulo `d`. -/
  periodic : ∀ k a b, q (k + d, a, b) = q (k, a, b)
  /-- Every `(k, 0, 0)` is the apex. -/
  apex_eq : ∀ k, q (k, 0, 0) = q coneApex
  /-- Flat at every label off the apex: the angles of its six faces sum to `2π`. -/
  flat : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∑ j : Fin 6, labAngle q (coneFace d P j) 0 = 2 * π
  /-- Flat at the apex: the angles of its `d` faces sum to `2π`. -/
  flat_apex : ∑ k ∈ Finset.range d, labAngle q (coneApexFace k) 0 = 2 * π
  /-- Every angle has sine at least some `τ > 0`. -/
  sine : ∃ τ > 0, ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, τ ≤ Real.sin (labAngle q (coneFace d P j) i)
  /-- The two angles opposite each edge `P, n_j P` sum to at most `π − g`, some `g > 0`. -/
  gap : ∃ g > 0, ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j : Fin 6,
    labAngle q (coneFace d P j) 2 + labAngle q (coneFace d P (j + 5)) 1 ≤ π - g
  /-- The first differences of `q − ((p − 1)/2) log r` are at most `C log³ r / r²` from flat distance `r₁` on. -/
  tail : ∃ C r₁ : ℝ, 2 ≤ r₁ ∧ ∀ P : ConeLabel, 1 ≤ P.2.1 → r₁ ≤ coneR P → ∀ j : Fin 6,
    |cornerDev d q (coneNbr d j P) - cornerDev d q P| ≤ C * Real.log (coneR P) ^ 3 / coneR P ^ 2

/-- E1b's target: the lattice cone with `d` sectors has a corner row. -/
def CornerRowExists (d : ℕ) : Prop := ∃ q : ConeLabel → ℝ, IsCornerRow d q

/-! ## The apex's faces are faces at its neighbours -/

theorem coneFace_three_one_zero (d k : ℕ) :
    coneFace d (k, 1, 0) 3 = ((k, 1, 0), (k + 1, 1, 0), (k + 1, 0, 0)) := by
  simp [coneFace, coneNbr]

/-- The angle of apex face `k` at the apex is the angle of face `3` at `(k, 1, 0)` at its third corner. -/
theorem IsCornerRow.apexFace_angle {d : ℕ} {q : ConeLabel → ℝ} (h : IsCornerRow d q) (k : ℕ) :
    labAngle q (coneApexFace k) 0 = labAngle q (coneFace d (k, 1, 0) 3) 2 := by
  rw [coneFace_three_one_zero]
  have h1 : (2 : Fin 3) + 1 = 0 := rfl
  have h2 : (2 : Fin 3) + 2 = 1 := rfl
  have h3 : (0 : Fin 3) + 1 = 1 := rfl
  have h4 : (0 : Fin 3) + 2 = 2 := rfl
  simp only [labAngle, h1, h2, h3, h4, corner_zero, corner_one, corner_two, coneApexFace]
  rw [h.apex_eq (k + 1)]

/-! ## Adding a constant -/

theorem labAngle_add_const (q : ConeLabel → ℝ) (c : ℝ) (f : ConeLabel × ConeLabel × ConeLabel) (i : Fin 3) :
    labAngle (fun x => q x + c) f i = labAngle q f i := by
  have e : ∀ x y : ConeLabel,
      Real.exp (q x + c + (q y + c)) = Real.exp (2 * c) * Real.exp (q x + q y) := by
    intro x y
    rw [← Real.exp_add]
    ring_nf
  simp only [labAngle, e]
  exact triAngle_smul (Real.exp_pos _) _ _ _

theorem IsCornerRow.add_const {d : ℕ} {q : ConeLabel → ℝ} (h : IsCornerRow d q) (c : ℝ) :
    IsCornerRow d (fun x => q x + c) where
  periodic k a b := by simp [h.periodic k a b]
  apex_eq k := by simp [h.apex_eq k]
  flat P hP := by simp only [labAngle_add_const]; exact h.flat P hP
  flat_apex := by simp only [labAngle_add_const]; exact h.flat_apex
  sine := by
    obtain ⟨τ, hτ, hs⟩ := h.sine
    exact ⟨τ, hτ, fun P hP j i => by rw [labAngle_add_const]; exact hs P hP j i⟩
  gap := by
    obtain ⟨g, hg, hs⟩ := h.gap
    exact ⟨g, hg, fun P hP j => by simp only [labAngle_add_const]; exact hs P hP j⟩
  tail := by
    obtain ⟨C, r₁, hr₁, hs⟩ := h.tail
    refine ⟨C, r₁, hr₁, fun P hP hr j => ?_⟩
    have e : cornerDev d (fun x => q x + c) (coneNbr d j P) - cornerDev d (fun x => q x + c) P =
        cornerDev d q (coneNbr d j P) - cornerDev d q P := by
      simp only [cornerDev]
      ring
    rw [e]
    exact hs P hP hr j

/-! ## Checks: the zero row -/

theorem labAngle_zero (f : ConeLabel × ConeLabel × ConeLabel) (i : Fin 3) :
    labAngle (fun _ => 0) f i = π / 3 := by
  simp only [labAngle, add_zero, Real.exp_zero]
  exact triAngle_one

/-- The zero row is a corner row of the flat lattice `C_6`: every angle is `π/3`. -/
theorem isCornerRow_six_zero : IsCornerRow 6 (fun _ => 0) where
  periodic _ _ _ := rfl
  apex_eq _ := rfl
  flat _ _ := by
    simp only [labAngle_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  flat_apex := by
    simp only [labAngle_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  sine := by
    refine ⟨1 / 2, by norm_num, fun _ _ _ _ => ?_⟩
    rw [labAngle_zero, Real.sin_pi_div_three]
    have : (1 : ℝ) ≤ √3 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  gap := ⟨π / 3, by positivity, fun _ _ _ => by rw [labAngle_zero, labAngle_zero]; linarith⟩
  tail := ⟨0, 2, le_refl _, fun _ _ _ _ => by simp [cornerDev]⟩

/-- The zero row is a corner row of neither `C_4` nor `C_5`: its apex angles sum to `d π/3`. -/
theorem not_isCornerRow_zero {d : ℕ} (hd : d = 4 ∨ d = 5) : ¬ IsCornerRow d (fun _ => 0) := by
  intro h
  have e := h.flat_apex
  simp only [labAngle_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at e
  rcases hd with rfl | rfl <;> push_cast at e <;> linarith [Real.pi_pos]

end

end FixedSep.CornerRow
