import FixedSep.SeamLoad
import FixedSep.DiscreteTests

/-!
# The seam loads (E4, part 1): controls

On the hexagonal star `star6` at `q = 0`, where every sine is `√3/2`:

* the rim path `1, 2, 3` with loads `1, 0, −1` meets every hypothesis of `dualLe_path` (positive
  control); the one-vertex path `1` with load `1` meets all but the zero sum, and with every vertex
  free its load has no dual bound, since the constant row `1` has energy `0` (negative control);
* the rotation `1 → 2 → ⋯ → 6 → 1` of the rim with loads `1, −1, …` meets every hypothesis of
  `dualLe_cycles` (positive control); the loads `1` meet all but the zero sums and have no dual bound
  (negative control);
* for `c = (2, 0)` and `T = 0` the seam is the row `v.2 = 0` with successor `v ↦ v + (1, 0)`; the
  labelling of the lattice by `1, 2, 1, 2, …` along each row, with loads `1, −1, …`, meets every
  hypothesis of `dualLe_seam`, and the seam labels are `{1, 2}` (positive control); the loads `1`
  meet all but the zero sums and have no dual bound (negative control);
* for `c = (2, 0)` the seam of threshold `6` is the row `v.2 = 1`, and its label at `(0, 1)` is the
  label of `(0, 0)` on the seam of threshold `0`: no load equals `v.2` at the labels of both seams
  (negative control: `exists_seam_loads` needs disjoint seam labels).

The exact exponential model of the period `(5000, 0)` meets the hypotheses of
`chordExcess_eq_zero_of_model` with `θ = 0` at every vertex (positive control). The square of the
lattice map has six positively oriented triangles at `0` and chord excess `2π` there (negative
control: the bound `|excess| < 2π` of `chordExcess_eq_zero_of_ccw` is sharp); the lattice map with
the image of `(1, −1)` moved to `−1` has chord excess `2π/3` at `0`, and its triangle in sector 4 is
not positively oriented (negative control: the orientation is needed). The constant `84300` of
`seam_const_le` cannot be lowered to `84290`.
-/

set_option autoImplicit false

namespace FixedSep.SeamLoadTests

noncomputable section

open FixedSep Net Complex Seam LatChart LatDev FixedSep.SeamAssembly FixedSep.SeamLoad
  FixedSep.DiscreteTests
open scoped Real

/-! ## Loads without a dual bound -/

/-- The constant row `1` has energy `0` on the star. -/
theorem star6_energy_one : star6.energy 0 (fun _ => 1) = 0 := by
  simp [Net.energy, Net.energyForm, Net.energyFormT]

/-- With every vertex of the star free, a load of positive total has no dual bound. -/
theorem not_dualLe_of_pos_sum {x : Fin 7 → ℝ} (hx : 0 < ∑ v, x v) (M : ℝ) :
    ¬star6.DualLe Finset.univ 0 x M := by
  intro h
  have h1 := h (fun _ => 1) (fun v hv => absurd (Finset.mem_univ v) hv)
  rw [star6_energy_one, Real.sqrt_zero, mul_zero] at h1
  simp only [mul_one] at h1
  linarith

/-! ## Paths -/

/-- The rim path `1, 2, 3`. -/
def rimPath (i : ℕ) : Fin 7 := if i = 0 then 1 else if i = 1 then 2 else 3

/-- The loads `1, 0, −1`. -/
def rimLoad (i : ℕ) : ℝ := 1 - i

/-- **Positive control.** The rim path `1, 2, 3` of the star with loads `1, 0, −1` meets every
hypothesis of `dualLe_path`. -/
theorem path_rim (free : Finset (Fin 7)) :
    star6.DualLe free 0 (fun v => ∑ i ∈ Finset.range 3, if rimPath i = v then rimLoad i else 0)
      (√(3 * (3 : ℕ)) * (3 : ℕ) * 1 / (√3 / 2)) := by
  refine dualLe_path sqrt3_half_pos star6_sineMargin ?_ ?_ ?_ ?_
  · intro i hi j hj h
    interval_cases i <;> interval_cases j <;> simp_all [rimPath]
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨(0, 1, 2), by simp, 1, 2, by decide, by decide⟩
    · exact ⟨(0, 2, 3), by simp, 1, 2, by decide, by decide⟩
  · norm_num [Finset.sum_range_succ, rimLoad]
  · intro i hi
    interval_cases i <;> norm_num [rimLoad]

/-- **Negative control: the zero sum is needed.** The one-vertex path `1` with load `1` meets every
hypothesis of `dualLe_path` but the zero sum, and with every vertex free its load has no dual
bound. -/
theorem path_single_unbounded :
    (∀ i < 1, ∀ j < 1, (fun _ : ℕ => (1 : Fin 7)) i = (fun _ : ℕ => (1 : Fin 7)) j → i = j) ∧
    (∀ i, i + 1 < 1 → ∃ f ∈ star6.faces, ∃ a b : Fin 3,
      star6.faceVertex f a = (1 : Fin 7) ∧ star6.faceVertex f b = (1 : Fin 7)) ∧
    (∀ i < 1, |(fun _ : ℕ => (1 : ℝ)) i| ≤ 1) ∧
    ∑ i ∈ Finset.range 1, (fun _ : ℕ => (1 : ℝ)) i = 1 ∧
    ∀ M, ¬star6.DualLe Finset.univ 0
      (fun v => ∑ i ∈ Finset.range 1,
        if (fun _ : ℕ => (1 : Fin 7)) i = v then (fun _ : ℕ => (1 : ℝ)) i else 0) M := by
  refine ⟨fun i hi j hj _ => by omega, fun i hi => by omega, fun i _ => by simp, by simp,
    fun M => not_dualLe_of_pos_sum ?_ M⟩
  simp

/-! ## Cycles -/

/-- The rotation `1 → 2 → ⋯ → 6 → 1` of the rim (fixing the centre). -/
def rimRot : Fin 7 → Fin 7 := ![0, 2, 3, 4, 5, 6, 1]

/-- The rim. -/
def rimSet : Finset (Fin 7) := {1, 2, 3, 4, 5, 6}

/-- The loads `1, −1, 1, −1, 1, −1` on the rim, as integers. -/
def rimAltZ : Fin 7 → ℤ := ![0, 1, -1, 1, -1, 1, -1]

/-- The loads `1, −1, 1, −1, 1, −1` on the rim. -/
def rimAlt (u : Fin 7) : ℝ := rimAltZ u

theorem rimRot_mem : ∀ u ∈ rimSet, rimRot u ∈ rimSet := by decide

theorem rimRot_inj : ∀ u ∈ rimSet, ∀ u' ∈ rimSet, rimRot u = rimRot u' → u = u' := by decide

theorem rimRot_adj : ∀ u ∈ rimSet, ∃ f ∈ star6.faces, ∃ a b : Fin 3,
    star6.faceVertex f a = u ∧ star6.faceVertex f b = rimRot u := by decide

theorem rimRot_six : ∀ u ∈ rimSet, rimRot^[6] u = u := by decide

theorem rimRot_lt_six : ∀ u ∈ rimSet, ∀ n, 1 ≤ n → n < 6 → rimRot^[n] u ≠ u := by
  intro u hu n h1 h6
  interval_cases n <;> revert u <;> decide

theorem rimAlt_sum : ∀ u ∈ rimSet, ∑ i ∈ Finset.range 6, rimAlt (rimRot^[i] u) = 0 := by
  have h : ∀ u ∈ rimSet, ∑ i ∈ Finset.range 6, rimAltZ (rimRot^[i] u) = 0 := by decide
  intro u hu
  simpa [rimAlt] using congrArg (fun z : ℤ => (z : ℝ)) (h u hu)

theorem rimAlt_le : ∀ u ∈ rimSet, |rimAlt u| ≤ 1 := by
  have h : ∀ u ∈ rimSet, |rimAltZ u| ≤ 1 := by decide
  intro u hu
  have h1 := h u hu
  simp only [rimAlt]
  exact_mod_cast h1

/-- **Positive control.** The rotation of the rim with loads `1, −1, …` meets every hypothesis of
`dualLe_cycles` (with `L = 6`). -/
theorem cycles_rim (free : Finset (Fin 7)) :
    star6.DualLe free 0 (fun v => if v ∈ rimSet then rimAlt v else 0)
      (√(3 * (6 : ℕ)) * rimSet.card * 1 / (√3 / 2)) := by
  refine dualLe_cycles sqrt3_half_pos star6_sineMargin rimSet rimRot_mem rimRot_inj rimRot_adj
    (fun u hu => ⟨6, by norm_num, le_rfl, rimRot_six u hu⟩) ?_ ?_
  · intro u hu n h1 h6 hn
    rcases (show n < 6 ∨ n = 6 by omega) with h | rfl
    · exact absurd hn (rimRot_lt_six u hu n h1 h)
    · exact rimAlt_sum u hu
  · exact rimAlt_le

/-- **Negative control: the zero sums are needed.** The loads `1` on the rim meet every hypothesis
of `dualLe_cycles` but the zero sums (the others as in `cycles_rim`): around the rim they sum to
`6`, and with every vertex free they have no dual bound. -/
theorem cycles_const_unbounded :
    ∑ i ∈ Finset.range 6, (fun _ : Fin 7 => (1 : ℝ)) (rimRot^[i] 1) = 6 ∧
    ∀ M, ¬star6.DualLe Finset.univ 0 (fun v => if v ∈ rimSet then (1 : ℝ) else 0) M := by
  refine ⟨by norm_num, fun M => not_dualLe_of_pos_sum ?_ M⟩
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp [rimSet]

/-! ## A seam -/

/-- The labelling of the lattice by `1, 2, 1, 2, …` along each row. -/
def rowLab (v : ℤ × ℤ) : Fin 7 := if Even v.1 then 1 else 2

/-- The loads `1, −1, …` along each row. -/
def rowAlt (v : ℤ × ℤ) : ℝ := if Even v.1 then 1 else -1

/-- The loads on the labels. -/
def rowLoad (y : Fin 7) : ℝ := if y = 1 then 1 else if y = 2 then -1 else 0

theorem offsBound_2_0 : offsBound (2, 0) = 4 := by norm_num [offsBound]

/-- The seam of `c = (2, 0)`, `T = 0` is the row `v.2 = 0`. -/
theorem isSeam_row_iff (v : ℤ × ℤ) : IsSeam (2, 0) 0 v ↔ v.2 = 0 := by
  constructor
  · intro hv
    have h := band hv
    rw [offsBound_2_0] at h
    simp [cH] at h
    omega
  · intro hv
    refine ⟨⟨0, ?_⟩, ⟨3, ?_⟩⟩ <;> simp [Deep, fH_sector, offs, cH, hv]

/-- Along the seam the successor is `v + (1, 0)`. -/
theorem seamNext_row {v : ℤ × ℤ} (hv : v.2 = 0) : seamNext (2, 0) 0 v = v + (1, 0) := by
  have hs := (isSeam_row_iff v).2 hv
  have hup : IsUp (2, 0) 0 v 0 := by
    refine ⟨?_, ?_⟩ <;> simp [Deep, fH_sector, offs, cH, hv]
  rw [seamNext, up_unique (isUp_upStep hs) hup]
  rfl

theorem iterate_seamNext_row {v : ℤ × ℤ} (hv : v.2 = 0) (n : ℕ) :
    (seamNext (2, 0) 0)^[n] v = v + ((n : ℤ), 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, seamNext_row (by simp [hv])]
    ext <;> simp; ring

/-- The loads sum to zero along an even number of consecutive vertices of a row. -/
theorem sum_rowAlt (v : ℤ × ℤ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), rowAlt (v + ((i : ℤ), 0)) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      zero_add]
    simp only [rowAlt, Prod.fst_add]
    push_cast
    rcases Int.even_or_odd v.1 with h | h
    · have e1 : Even (v.1 + 2 * (m : ℤ)) := h.add (even_two_mul _)
      have e2 : ¬Even (v.1 + (2 * (m : ℤ) + 1)) := by
        rw [Int.not_even_iff_odd, ← add_assoc]; exact e1.add_one
      simp [e1, e2]
    · have e1 : ¬Even (v.1 + 2 * (m : ℤ)) := by
        rw [Int.not_even_iff_odd]; exact h.add_even (even_two_mul _)
      have e2 : Even (v.1 + (2 * (m : ℤ) + 1)) := by
        rw [← add_assoc]; exact (h.add_even (even_two_mul _)).add_one
      simp [e1, e2]

theorem row_zero {v : ℤ × ℤ} (hv : IsSeam (2, 0) 0 v) (n : ℕ) (j : ℤ)
    (h : (seamNext (2, 0) 0)^[n] v = v + j • (2, 0)) :
    ∑ i ∈ Finset.range n, rowAlt ((seamNext (2, 0) 0)^[i] v) = 0 := by
  have hv' := (isSeam_row_iff v).1 hv
  rw [iterate_seamNext_row hv'] at h
  have hn : (n : ℤ) = 2 * j := by
    have := congrArg Prod.fst h
    simp at this
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  simp_rw [iterate_seamNext_row hv']
  exact sum_rowAlt v m

theorem seamSet_row : seamSet (N := star6) rowLab (2, 0) 0 = {1, 2} := by
  ext y
  rw [mem_seamSet]
  constructor
  · rintro ⟨v, -, rfl⟩
    by_cases h : Even v.1 <;> simp [rowLab, h]
  · intro hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨(0, 0), (isSeam_row_iff _).2 rfl, by simp [rowLab]⟩
    · exact ⟨(1, 0), (isSeam_row_iff _).2 rfl, by simp [rowLab]⟩

/-- **Positive control.** For `c = (2, 0)` and `T = 0`, the labelling `1, 2, 1, 2, …` of the rows
with loads `1, −1, …` meets every hypothesis of `dualLe_seam` (with `ℓ = 2` and `M = 1`); the seam
labels are `{1, 2}`, so the load is `rowLoad`, which is not zero. -/
theorem seam_row (free : Finset (Fin 7)) :
    seamSet (N := star6) rowLab (2, 0) 0 = {1, 2} ∧
    star6.DualLe free 0 (fun y => if y ∈ seamSet (N := star6) rowLab (2, 0) 0 then rowLoad y else 0)
      (√(12 * 2) * (10 / 3 * 2) * 1 / (√3 / 2)) := by
  refine ⟨seamSet_row, dualLe_seam (d := rowAlt) sqrt3_half_pos star6_sineMargin (by decide) ?_ ?_
    ?_ ?_ ?_ zero_le_one ?_ ?_ ?_⟩
  · simp [ellOf, latPt]
  · intro v
    simp [rowLab]
  · intro v w hv hw h
    rw [isSeam_row_iff] at hv hw
    have he : Even (v.1 - w.1) := by
      unfold rowLab at h
      rcases Int.even_or_odd v.1 with h1 | h1 <;> rcases Int.even_or_odd w.1 with h2 | h2
      · exact h1.sub h2
      · rw [if_pos h1, if_neg (Int.not_even_iff_odd.2 h2)] at h
        exact absurd h (by decide)
      · rw [if_neg (Int.not_even_iff_odd.2 h1), if_pos h2] at h
        exact absurd h (by decide)
      · exact h1.sub_odd h2
    obtain ⟨k, hk⟩ := he
    exact ⟨k, by ext <;> simp [hv, hw]; omega⟩
  · intro v hv
    rw [seamNext_row ((isSeam_row_iff v).1 hv)]
    refine ⟨(0, 1, 2), by simp, if Even v.1 then 1 else 2, if Even v.1 then 2 else 1, ?_, ?_⟩ <;>
      by_cases h : Even v.1 <;> simp [rowLab, h, Net.faceVertex]
  · intro v _
    by_cases h : Even v.1 <;> simp [rowLoad, rowLab, rowAlt, h]
  · intro v _
    by_cases h : Even v.1 <;> simp [rowAlt, h]
  · intro v hv
    refine ⟨2, 1, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [iterate_seamNext_row ((isSeam_row_iff v).1 hv)]
    ext <;> simp
  · intro v hv n j _ _ h
    exact row_zero hv n j h

/-- **Negative control: the zero sums are needed.** With loads `1` on both labels, every hypothesis
of `dualLe_seam` but the zero sums holds (the others as in `seam_row`): the two-step closing at
`(0, 0)` sums to `2`, and with every vertex free the load has no dual bound. -/
theorem seam_row_const_unbounded :
    (seamNext (2, 0) 0)^[2] (0, 0) = (0, 0) + (1 : ℤ) • (2, 0) ∧
    ∑ i ∈ Finset.range 2, (fun _ : ℤ × ℤ => (1 : ℝ)) ((seamNext (2, 0) 0)^[i] (0, 0)) = 2 ∧
    ∀ M, ¬star6.DualLe Finset.univ 0
      (fun y => if y ∈ seamSet (N := star6) rowLab (2, 0) 0 then (1 : ℝ) else 0) M := by
  refine ⟨?_, by norm_num, fun M => not_dualLe_of_pos_sum ?_ M⟩
  · rw [iterate_seamNext_row rfl]
    ext <;> simp
  · rw [seamSet_row, Finset.sum_ite_mem, Finset.univ_inter]
    simp

/-- The seam of `((2, 0), 6)` contains `(0, 1)`. -/
theorem isSeam_row_one : IsSeam (2, 0) 6 (0, 1) := by
  refine ⟨⟨0, ?_⟩, ⟨3, ?_⟩⟩ <;> simp [Deep, fH_sector, offs, cH]

/-- Negative control for `exists_seam_loads`: the seams `((2, 0), 0)` and `((2, 0), 6)` share the
label `1` under `rowLab`, and no loads at the labels equal the periodic function `v ↦ v.2` on both
seams: the disjoint labels are needed. -/
theorem seam_loads_need_disjoint :
    ¬Disjoint (seamSet (N := star6) rowLab (2, 0) 0) (seamSet (N := star6) rowLab (2, 0) 6) ∧
    ¬∃ x : Fin 7 → ℝ, (∀ v, IsSeam (2, 0) 0 v → x (rowLab v) = (v.2 : ℝ)) ∧
      ∀ v, IsSeam (2, 0) 6 v → x (rowLab v) = (v.2 : ℝ) := by
  refine ⟨fun h => ?_, fun ⟨x, h0, h6⟩ => ?_⟩
  · exact Finset.disjoint_left.1 h (mem_seamSet.2 ⟨(0, 0), (isSeam_row_iff _).2 rfl, rfl⟩)
      (mem_seamSet.2 ⟨(0, 1), isSeam_row_one, rfl⟩)
  · have a := h0 (0, 0) ((isSeam_row_iff _).2 rfl)
    have b := h6 (0, 1) isSeam_row_one
    have e : rowLab (0, 0) = rowLab (0, 1) := rfl
    rw [e, b] at a
    norm_num at a

/-! ## The flat star -/

/-- **Positive control.** The exact exponential model of the period `(5000, 0)` meets the hypotheses
of `chordExcess_eq_zero_of_model` with `θ = 0` at every vertex. -/
theorem flat_model (v : ℤ × ℤ) :
    chordExcess (devX (expE 5000 0 1) (ω * expE 5000 0 1)) v = 0 := by
  have hℓ : ellOf 5000 0 = 5000 := by simp [ellOf, latPt]
  have hℓ32 : 32 * π ≤ ellOf 5000 0 := by rw [hℓ]; linarith [Real.pi_lt_d2]
  have hℓ0 : 0 < ellOf 5000 0 := by rw [hℓ]; norm_num
  have hκ0 : 0 < kappaOf 5000 0 := div_pos (by positivity) hℓ0
  have hκ : kappaOf 5000 0 ≤ 1 / 16 := by
    rw [kappaOf, div_le_iff₀ hℓ0, hℓ]; linarith [Real.pi_lt_d2]
  have hAE : ‖expE 5000 0 1‖ = kappaOf 5000 0 := norm_expE (Or.inl rfl)
  have hccw : ∀ k, Ccw (devX (expE 5000 0 1) (ω * expE 5000 0 1)) v k :=
    ccw_devX hκ0 hκ hAE (by simp only [sub_self, norm_zero, add_zero]; exact pow_nonneg hκ0.le 3) v
  exact chordExcess_eq_zero_of_model (Or.inl rfl) hℓ32 (θ := 0) (by linarith [Real.pi_pos]) hccw
    (fun k => by simp)

theorem norm_omega_ne_zero : ω ≠ 0 := by
  intro h
  have h1 := norm_ω
  rw [h, norm_zero] at h1
  norm_num at h1

theorem norm_two_sub_omega : ‖(2 : ℂ) - ω‖ = √3 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, ω_re, ω_im, Complex.re_ofNat, Complex.im_ofNat]
  congr 1
  linear_combination (1 / 4 : ℝ) * sqrt3_mul_self

/-- The square of the lattice map: the star of `0` winds twice. -/
def wind2 (v : ℤ × ℤ) : ℂ := latZ v ^ 2

theorem wind2_zero : wind2 0 = 0 := by simp [wind2, latZ_zero]

theorem wind2_zero_add (k : Fin 6) : wind2 (0 + ustep k) = ω ^ (2 * (k : ℕ)) := by
  rw [zero_add, wind2, latZ_ustep, ← pow_mul, mul_comm]

theorem wind2_zero_add_succ (k : Fin 6) :
    wind2 (0 + ustep (k + 1)) = ω ^ (2 * (k : ℕ)) * ω ^ 2 := by
  rw [zero_add, wind2, latZ_ustep_succ, ← pow_mul, ← pow_add]
  ring_nf

theorem ccw_wind2 (k : Fin 6) : Ccw wind2 0 k := by
  unfold Ccw
  rw [wind2_zero_add_succ, wind2_zero_add, wind2_zero, sub_zero, sub_zero,
    mul_div_cancel_left₀ _ (pow_ne_zero _ norm_omega_ne_zero), ω_sq]
  simp

theorem chordAngle_wind2 (k : Fin 6) :
    chordAngle wind2 (sector 0 k).1 (sector 0 k).2 = 2 * π / 3 := by
  rw [chordAngle_sector, wind2_zero_add_succ, wind2_zero_add, wind2_zero, sub_zero, sub_zero]
  have h1 : ‖ω ^ (2 * (k : ℕ))‖ = 1 := by rw [norm_pow, norm_ω, one_pow]
  have h2 : ‖ω ^ (2 * (k : ℕ)) - ω ^ (2 * (k : ℕ)) * ω ^ 2‖ = √3 := by
    rw [← mul_one_sub, norm_mul, h1, one_mul, ω_sq, show (1 : ℂ) - (ω - 1) = 2 - ω by ring,
      norm_two_sub_omega]
  rw [h2, norm_mul, h1, norm_pow, norm_ω, one_pow, one_mul, triAngle,
    show ((1 : ℝ) ^ 2 + 1 ^ 2 - √3 ^ 2) / (2 * 1 * 1) = -(1 / 2) by rw [sqrt3_sq]; norm_num,
    Real.arccos_neg, ← Real.cos_pi_div_three,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  ring

/-- **Negative control: the bound `|excess| < 2π` is sharp.** The six triangles of the squared
lattice map at `0` are positively oriented, and its chord excess there is `2π`. -/
theorem wind2_excess : (∀ k, Ccw wind2 0 k) ∧ chordExcess wind2 0 = 2 * π := by
  refine ⟨ccw_wind2, ?_⟩
  rw [chordExcess, starSum_eq_sum_sector]
  simp only [chordAngle_wind2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The lattice map with the image `1 − ω` of `(1, −1)` moved to `−1`. -/
def bentX (v : ℤ × ℤ) : ℂ := if v = (1, -1) then -1 else latZ v

theorem bentX_zero : bentX 0 = 0 := by
  rw [bentX, if_neg (by decide), latZ_zero]

theorem bentX_zero_add {k : Fin 6} (hk : k ≠ 5) : bentX (0 + ustep k) = ω ^ (k : ℕ) := by
  rw [zero_add, bentX, if_neg, latZ_ustep]
  fin_cases k <;> simp_all [ustep]

theorem bentX_zero_add_succ {k : Fin 6} (hk : k + 1 ≠ 5) :
    bentX (0 + ustep (k + 1)) = ω ^ ((k : ℕ) + 1) := by
  rw [zero_add, bentX, if_neg, latZ_ustep_succ]
  fin_cases k <;> simp_all [ustep]

theorem bentX_five : bentX (0 + ustep 5) = -1 := by
  rw [zero_add, bentX, if_pos (by decide)]

theorem omega_pow_four : ω ^ 4 = -ω := by
  rw [show 4 = 3 + 1 by rfl, pow_succ, ω_pow_three, neg_one_mul]

theorem norm_one_sub_omega : ‖1 - ω‖ = 1 := by
  rw [norm_sub_rev, norm_ω_sub_one]

theorem chordAngle_bentX_lt_four {k : Fin 6} (hk : (k : ℕ) < 4) :
    chordAngle bentX (sector 0 k).1 (sector 0 k).2 = π / 3 := by
  have h5 : k ≠ 5 := by intro h; rw [h] at hk; simp at hk
  have h5' : k + 1 ≠ 5 := by
    intro h
    have := congrArg Fin.val h
    rw [Fin.val_add_one_of_lt (by omega)] at this
    simp at this; omega
  rw [chordAngle_sector, bentX_zero_add_succ h5', bentX_zero_add h5, bentX_zero, sub_zero,
    sub_zero, pow_succ, ← mul_one_sub]
  simp only [norm_mul, norm_pow, norm_ω, one_pow, mul_one, norm_one_sub_omega]
  exact triAngle_one

theorem chordAngle_bentX_four : chordAngle bentX (sector 0 4).1 (sector 0 4).2 = π / 3 := by
  rw [chordAngle_sector, show (4 : Fin 6) + 1 = 5 by rfl, bentX_five,
    bentX_zero_add (k := 4) (by decide), bentX_zero, sub_zero, sub_zero,
    show ((4 : Fin 6) : ℕ) = 4 from rfl, omega_pow_four, show -ω - -1 = 1 - ω by ring,
    norm_one_sub_omega, norm_neg, norm_neg, norm_ω, norm_one, triAngle_one]

theorem chordAngle_bentX_five : chordAngle bentX (sector 0 5).1 (sector 0 5).2 = π := by
  rw [chordAngle_sector, bentX_five, show (5 : Fin 6) + 1 = 0 by rfl,
    bentX_zero_add (by decide), bentX_zero, sub_zero, sub_zero]
  simp only [Fin.val_zero, pow_zero, norm_neg, norm_one]
  rw [show (-1 : ℂ) - 1 = -2 by ring, norm_neg, Complex.norm_two, triAngle]
  norm_num

/-- **Negative control: the orientation is needed.** For the lattice map with the image of `(1, −1)`
moved to `−1`, the triangle in sector 4 at `0` is not positively oriented, and the chord excess at
`0` is `2π/3`: less than `2π` in size, but not `0`. -/
theorem bentX_excess : ¬Ccw bentX 0 4 ∧ chordExcess bentX 0 = 2 * π / 3 := by
  refine ⟨?_, ?_⟩
  · unfold Ccw
    rw [show (4 : Fin 6) + 1 = 5 by rfl, bentX_five, bentX_zero_add (k := 4) (by decide),
      bentX_zero, sub_zero, sub_zero, show ((4 : Fin 6) : ℕ) = 4 from rfl, omega_pow_four,
      neg_div_neg_eq, one_div, Complex.inv_im, ω_im, Complex.normSq_apply, ω_re, ω_im]
    rw [not_lt]
    have h := sqrt3_pos
    apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith
  · rw [chordExcess, starSum_eq_sum_sector, Fin.sum_univ_six,
      chordAngle_bentX_lt_four (k := 0) (by decide), chordAngle_bentX_lt_four (k := 1) (by decide),
      chordAngle_bentX_lt_four (k := 2) (by decide), chordAngle_bentX_lt_four (k := 3) (by decide),
      chordAngle_bentX_four, chordAngle_bentX_five]
    ring

/-! ## The constant -/

/-- **Negative control: the constant of `seam_const_le`.** The left side exceeds `84290/(√ℓ τ)` at
every `ℓ, τ > 0` (`√12 · 73000/3 > 84290`), so `84300` cannot be lowered to `84290`. -/
theorem seam_const_gt {ℓ τ : ℝ} (hℓ : 0 < ℓ) (hτ : 0 < τ) :
    84290 / √ℓ / τ < √(12 * ℓ) * (10 / 3 * ℓ) * (7300 / ℓ ^ 2) / τ := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ ℓ = s ^ 2 :=
    ⟨√ℓ, Real.sqrt_pos.2 hℓ, (Real.sq_sqrt hℓ.le).symm⟩
  have h12 : (34640 / 10000 : ℝ) < √12 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hs.le]
  apply div_lt_div_of_pos_right _ hτ
  rw [show √12 * s * (10 / 3 * s ^ 2) * (7300 / (s ^ 2) ^ 2) = √12 * (73000 / 3) / s by
    field_simp; ring]
  apply div_lt_div_of_pos_right _ hs
  nlinarith

end

end FixedSep.SeamLoadTests
