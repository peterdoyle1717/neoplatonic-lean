import FixedSep.DiscreteExp

/-!
# The seam lemma (blueprint E3): combinatorics of the seam in the lattice cylinder
-/

set_option autoImplicit false

namespace FixedSep.Seam

noncomputable section

open FixedSep Complex Fin.NatCast
open scoped Real

/-- The six unit steps, counterclockwise from `1`: `1, ω, ω − 1, −1, −ω, 1 − ω`. -/
def ustep : Fin 6 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

/-- The face of the star of `v` between `ustep k` and `ustep (k + 1)`, with the index of its corner
at `v`. -/
def sector (v : ℤ × ℤ) : Fin 6 → LatFace × Fin 3 :=
  ![(upFace v.1 v.2, 0), (downFace (v.1 - 1) v.2, 0), (upFace (v.1 - 1) v.2, 1),
    (downFace (v.1 - 1) (v.2 - 1), 1), (upFace v.1 (v.2 - 1), 2), (downFace v.1 (v.2 - 1), 2)]

theorem corner_sector (v : ℤ × ℤ) (k : Fin 6) :
    corner (sector v k).1 (sector v k).2 = v ∧
    corner (sector v k).1 ((sector v k).2 + 1) = v + ustep k ∧
    corner (sector v k).1 ((sector v k).2 + 2) = v + ustep (k + 1) := by
  obtain ⟨a, b⟩ := v
  fin_cases k <;> simp [sector, ustep, upFace, downFace, Prod.ext_iff] <;> omega

theorem isLatFace_sector (v : ℤ × ℤ) (k : Fin 6) : IsLatFace (sector v k).1 := by
  fin_cases k <;> first | exact ⟨_, _, Or.inl rfl⟩ | exact ⟨_, _, Or.inr rfl⟩

/-- The star sum of `v`, sector by sector. -/
theorem starSum_eq_sum_sector (ang : LatFace → Fin 3 → ℝ) (v : ℤ × ℤ) :
    starSum ang v = ∑ k : Fin 6, ang (sector v k).1 (sector v k).2 := by
  rw [starSum_eq, Fin.sum_univ_six]
  simp [sector]
  ring

theorem ustep_add_ustep_add_three (k : Fin 6) : ustep k + ustep (k + 3) = 0 := by
  fin_cases k <;> decide

/-! ## Heights along the period -/

/-- The height functional of the period `c`: `(2/√3) Im (z c̄)` for `z = m + nω`, `c = m_c + n_c ω`. -/
def cH (c v : ℤ × ℤ) : ℤ := v.2 * c.1 - v.1 * c.2

/-- The position functional along `c`: `2 Re (z c̄)`. -/
def cX (c v : ℤ × ℤ) : ℤ := v.1 * (2 * c.1 + c.2) + v.2 * (c.1 + 2 * c.2)

theorem cH_add (c v w : ℤ × ℤ) : cH c (v + w) = cH c v + cH c w := by
  simp [cH]; ring

theorem cX_add (c v w : ℤ × ℤ) : cX c (v + w) = cX c v + cX c w := by
  simp [cX]; ring

theorem cH_zsmul (c v : ℤ × ℤ) (j : ℤ) : cH c (j • v) = j * cH c v := by
  simp [cH]; ring

theorem cX_zsmul (c v : ℤ × ℤ) (j : ℤ) : cX c (j • v) = j * cX c v := by
  simp [cX]; ring

theorem cH_self (c : ℤ × ℤ) : cH c c = 0 := by simp [cH]; ring

theorem cX_self (c : ℤ × ℤ) : cX c c = 2 * (c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2) := by simp [cX]; ring

/-- The sum of the heights of the corners of a face (three times the height of its centroid). -/
def fH (c : ℤ × ℤ) (F : LatFace) : ℤ := cH c F.1 + cH c F.2.1 + cH c F.2.2

/-- A face is deep (threshold `T`) when its corner heights sum to at least `T`. -/
def Deep (c : ℤ × ℤ) (T : ℤ) (F : LatFace) : Prop := T ≤ fH c F

instance (c : ℤ × ℤ) (T : ℤ) (F : LatFace) : Decidable (Deep c T F) :=
  inferInstanceAs (Decidable (T ≤ _))

/-- The offsets of the six sectors: `fH` of sector `k` at `v` is `3 cH v + offs c k`. -/
def offs (c : ℤ × ℤ) : Fin 6 → ℤ :=
  ![c.1 - c.2, 2 * c.1 + c.2, c.1 + 2 * c.2, c.2 - c.1, -2 * c.1 - c.2, -c.1 - 2 * c.2]

theorem fH_sector (c v : ℤ × ℤ) (k : Fin 6) : fH c (sector v k).1 = 3 * cH c v + offs c k := by
  obtain ⟨a, b⟩ := v
  fin_cases k <;> simp [sector, offs, fH, cH, upFace, downFace] <;> ring

/-- The largest offset. -/
def offsBound (c : ℤ × ℤ) : ℤ := max (max |c.1 - c.2| |2 * c.1 + c.2|) |c.1 + 2 * c.2|

theorem offs_bounds (c : ℤ × ℤ) (k : Fin 6) : -offsBound c ≤ offs c k ∧ offs c k ≤ offsBound c := by
  have e1 := abs_le.1 (le_trans (le_max_left |c.1 - c.2| |2 * c.1 + c.2|) (le_max_left _ |c.1 + 2 * c.2|))
  have e2 := abs_le.1 (le_trans (le_max_right |c.1 - c.2| |2 * c.1 + c.2|) (le_max_left _ |c.1 + 2 * c.2|))
  have e3 := abs_le.1 (le_max_right (max |c.1 - c.2| |2 * c.1 + c.2|) |c.1 + 2 * c.2|)
  simp only [offsBound] at *
  fin_cases k <;> simp [offs] <;> omega

/-- `v` is on the seam when its star has a deep and a shallow face. -/
def IsSeam (c : ℤ × ℤ) (T : ℤ) (v : ℤ × ℤ) : Prop :=
  (∃ k, Deep c T (sector v k).1) ∧ ∃ k, ¬Deep c T (sector v k).1

/-- Going counterclockwise across `ustep k`, a shallow sector is followed by a deep one. -/
def IsUp (c : ℤ × ℤ) (T : ℤ) (v : ℤ × ℤ) (k : Fin 6) : Prop :=
  ¬Deep c T (sector v (k - 1)).1 ∧ Deep c T (sector v k).1

/-- Going counterclockwise across `ustep k`, a deep sector is followed by a shallow one. -/
def IsDown (c : ℤ × ℤ) (T : ℤ) (v : ℤ × ℤ) (k : Fin 6) : Prop :=
  Deep c T (sector v (k - 1)).1 ∧ ¬Deep c T (sector v k).1

section transitions

variable {c : ℤ × ℤ} {T : ℤ} {v : ℤ × ℤ}

/-- Seam vertices lie in the band `T − offsBound ≤ 3 cH v < T + offsBound`. -/
theorem band (hv : IsSeam c T v) : T - offsBound c ≤ 3 * cH c v ∧ 3 * cH c v < T + offsBound c := by
  obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := hv
  simp only [Deep, fH_sector] at hk hk'
  have h1 := offs_bounds c k
  have h2 := offs_bounds c k'
  constructor <;> omega

theorem exists_up (hv : IsSeam c T v) : ∃ k, IsUp c T v k := by
  obtain ⟨⟨k1, h1⟩, ⟨k2, h2⟩⟩ := hv
  by_contra hne
  have step : ∀ k : Fin 6, ¬Deep c T (sector v (k - 1)).1 → ¬Deep c T (sector v k).1 :=
    fun k hk hd => hne ⟨k, hk, hd⟩
  have key : ∀ i : ℕ, ¬Deep c T (sector v (k2 + (i : Fin 6))).1 := by
    intro i
    induction i with
    | zero => simpa using h2
    | succ n ih =>
      apply step
      have e : k2 + ((n + 1 : ℕ) : Fin 6) - 1 = k2 + ((n : ℕ) : Fin 6) := by push_cast; abel
      rw [e]; exact ih
  have := key (k1 - k2).val
  rw [Fin.cast_val_eq_self, show k2 + (k1 - k2) = k1 by abel] at this
  exact this h1

theorem exists_down (hv : IsSeam c T v) : ∃ k, IsDown c T v k := by
  obtain ⟨⟨k1, h1⟩, ⟨k2, h2⟩⟩ := hv
  by_contra hne
  have step : ∀ k : Fin 6, Deep c T (sector v (k - 1)).1 → Deep c T (sector v k).1 :=
    fun k hk => by_contra fun hd => hne ⟨k, hk, hd⟩
  have key : ∀ i : ℕ, Deep c T (sector v (k1 + (i : Fin 6))).1 := by
    intro i
    induction i with
    | zero => simpa using h1
    | succ n ih =>
      apply step
      have e : k1 + ((n + 1 : ℕ) : Fin 6) - 1 = k1 + ((n : ℕ) : Fin 6) := by push_cast; abel
      rw [e]; exact ih
  have := key (k2 - k1).val
  rw [Fin.cast_val_eq_self, show k1 + (k2 - k1) = k2 by abel] at this
  exact h2 this

theorem up_unique {k k' : Fin 6} (h : IsUp c T v k) (h' : IsUp c T v k') : k = k' := by
  simp only [IsUp, Deep, fH_sector] at h h'
  fin_cases k <;> fin_cases k' <;> simp [offs] at h h' ⊢ <;> omega

theorem down_unique {k k' : Fin 6} (h : IsDown c T v k) (h' : IsDown c T v k') : k = k' := by
  simp only [IsDown, Deep, fH_sector] at h h'
  fin_cases k <;> fin_cases k' <;> simp [offs] at h h' ⊢ <;> omega

/-- The position along `c` increases across an up step. -/
theorem cX_pos_of_up {k : Fin 6} (h : IsUp c T v k) : 0 < cX c (ustep k) := by
  simp only [IsUp, Deep, fH_sector] at h
  fin_cases k <;> simp [offs, ustep, cX] at h ⊢ <;> omega

theorem cX_neg_of_down {k : Fin 6} (h : IsDown c T v k) : cX c (ustep k) < 0 := by
  simp only [IsDown, Deep, fH_sector] at h
  fin_cases k <;> simp [offs, ustep, cX] at h ⊢ <;> omega

end transitions

/-! ## The successor along the seam -/

open Classical in
/-- The up step at a seam vertex (`0` elsewhere). -/
def upStep (c : ℤ × ℤ) (T : ℤ) (v : ℤ × ℤ) : Fin 6 :=
  if h : ∃ k, IsUp c T v k then h.choose else 0

open Classical in
/-- The down step at a seam vertex (`0` elsewhere). -/
def downStep (c : ℤ × ℤ) (T : ℤ) (v : ℤ × ℤ) : Fin 6 :=
  if h : ∃ k, IsDown c T v k then h.choose else 0

/-- The next vertex of the seam: across the up step. -/
def seamNext (c : ℤ × ℤ) (T : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := v + ustep (upStep c T v)

section next

variable {c : ℤ × ℤ} {T : ℤ} {v : ℤ × ℤ}

theorem isUp_upStep (hv : IsSeam c T v) : IsUp c T v (upStep c T v) := by
  have h := exists_up hv
  rw [upStep, dif_pos h]
  exact h.choose_spec

theorem isDown_downStep (hv : IsSeam c T v) : IsDown c T v (downStep c T v) := by
  have h := exists_down hv
  rw [downStep, dif_pos h]
  exact h.choose_spec

theorem fH_sector_next (c v : ℤ × ℤ) (k : Fin 6) :
    fH c (sector (v + ustep k) (k + 2)).1 = fH c (sector v k).1 ∧
      fH c (sector (v + ustep k) (k + 3)).1 = fH c (sector v (k - 1)).1 := by
  simp only [fH_sector, cH_add]
  fin_cases k <;> simp [offs, ustep, cH] <;> constructor <;> ring

theorem isSeam_seamNext (hv : IsSeam c T v) : IsSeam c T (seamNext c T v) := by
  obtain ⟨h1, h2⟩ := isUp_upStep hv
  obtain ⟨e2, e3⟩ := fH_sector_next c v (upStep c T v)
  refine ⟨⟨upStep c T v + 2, ?_⟩, ⟨upStep c T v + 3, ?_⟩⟩
  · rw [seamNext, Deep, e2]; exact h2
  · rw [seamNext, Deep, e3]; exact h1

theorem isDown_seamNext (hv : IsSeam c T v) : IsDown c T (seamNext c T v) (upStep c T v + 3) := by
  obtain ⟨h1, h2⟩ := isUp_upStep hv
  obtain ⟨e2, e3⟩ := fH_sector_next c v (upStep c T v)
  have e : upStep c T v + 3 - 1 = upStep c T v + 2 := by
    generalize upStep c T v = k; fin_cases k <;> rfl
  refine ⟨?_, ?_⟩
  · rw [e, seamNext, Deep, e2]; exact h2
  · rw [seamNext, Deep, e3]; exact h1

theorem downStep_seamNext (hv : IsSeam c T v) :
    downStep c T (seamNext c T v) = upStep c T v + 3 :=
  down_unique (isDown_downStep (isSeam_seamNext hv)) (isDown_seamNext hv)

/-- The down step of the next vertex leads back. -/
theorem seamNext_add_downStep (hv : IsSeam c T v) :
    seamNext c T v + ustep (downStep c T (seamNext c T v)) = v := by
  rw [downStep_seamNext hv, seamNext, add_assoc, ustep_add_ustep_add_three, add_zero]

theorem seamNext_injOn {v w : ℤ × ℤ} (hv : IsSeam c T v) (hw : IsSeam c T w)
    (h : seamNext c T v = seamNext c T w) : v = w := by
  rw [← seamNext_add_downStep hv, ← seamNext_add_downStep hw, h]

theorem cX_lt_seamNext (hv : IsSeam c T v) : cX c v < cX c (seamNext c T v) := by
  rw [seamNext, cX_add]
  linarith [cX_pos_of_up (isUp_upStep hv)]

/-! ### Invariance under translations along the cylinder -/

variable {w : ℤ × ℤ}

theorem deep_add (hw : cH c w = 0) (v : ℤ × ℤ) (k : Fin 6) :
    Deep c T (sector (v + w) k).1 ↔ Deep c T (sector v k).1 := by
  simp only [Deep, fH_sector, cH_add, hw, add_zero]

theorem isSeam_add (hw : cH c w = 0) (v : ℤ × ℤ) : IsSeam c T (v + w) ↔ IsSeam c T v := by
  simp only [IsSeam, deep_add hw]

theorem isUp_add (hw : cH c w = 0) (v : ℤ × ℤ) : IsUp c T (v + w) = IsUp c T v := by
  funext k
  simp only [IsUp, deep_add hw]

theorem isDown_add (hw : cH c w = 0) (v : ℤ × ℤ) : IsDown c T (v + w) = IsDown c T v := by
  funext k
  simp only [IsDown, deep_add hw]

theorem upStep_add (hw : cH c w = 0) (v : ℤ × ℤ) : upStep c T (v + w) = upStep c T v := by
  unfold upStep
  rw [isUp_add hw]

theorem downStep_add (hw : cH c w = 0) (v : ℤ × ℤ) : downStep c T (v + w) = downStep c T v := by
  unfold downStep
  rw [isDown_add hw]

theorem seamNext_add (hw : cH c w = 0) (v : ℤ × ℤ) :
    seamNext c T (v + w) = seamNext c T v + w := by
  rw [seamNext, seamNext, upStep_add hw]
  abel

theorem seamNext_iterate_add (hw : cH c w = 0) (n : ℕ) (v : ℤ × ℤ) :
    (seamNext c T)^[n] (v + w) = (seamNext c T)^[n] v + w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, seamNext_add hw]

theorem isSeam_iterate (hv : IsSeam c T v) (n : ℕ) : IsSeam c T ((seamNext c T)^[n] v) := by
  induction n with
  | zero => exact hv
  | succ n ih => rw [Function.iterate_succ_apply']; exact isSeam_seamNext ih

theorem cX_lt_iterate (hv : IsSeam c T v) {n : ℕ} (hn : 1 ≤ n) :
    cX c v < cX c ((seamNext c T)^[n] v) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact cX_lt_seamNext hv
    · exact lt_trans (ih hpos) (cX_lt_seamNext (isSeam_iterate hv n))

theorem seamNext_iterate_injOn {v w : ℤ × ℤ} (hv : IsSeam c T v) (hw : IsSeam c T w) (n : ℕ)
    (h : (seamNext c T)^[n] v = (seamNext c T)^[n] w) : v = w := by
  induction n generalizing v w with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact seamNext_injOn hv hw (ih (isSeam_seamNext hv) (isSeam_seamNext hw) h)

end next

end

end FixedSep.Seam

/-! # Seam cycles and their length -/

namespace FixedSep.Seam

noncomputable section

open FixedSep Complex
open scoped Real

/-- The Bézout coordinate of `v` along `c`: `sC c c = gcd (c.1, c.2)`. -/
def sC (c v : ℤ × ℤ) : ℤ := v.1 * Int.gcdA c.1 c.2 + v.2 * Int.gcdB c.1 c.2

theorem sC_sub (c v w : ℤ × ℤ) : sC c (v - w) = sC c v - sC c w := by
  simp [sC]; ring

theorem cH_sub (c v w : ℤ × ℤ) : cH c (v - w) = cH c v - cH c w := by
  simp [cH]; ring

theorem ne_zero_or {c : ℤ × ℤ} (hc : c ≠ 0) : c.1 ≠ 0 ∨ c.2 ≠ 0 := by
  by_contra h
  simp only [not_or, not_not] at h
  exact hc (Prod.ext h.1 h.2)

/-- `gcd • x = sC x • c + cH x • d` with `d = (−gcdB, gcdA)`: a lattice vector is determined by its
height and its Bézout coordinate. -/
theorem gcd_smul_eq (c x : ℤ × ℤ) :
    (Int.gcd c.1 c.2 : ℤ) • x = sC c x • c + cH c x • (-Int.gcdB c.1 c.2, Int.gcdA c.1 c.2) := by
  rw [Int.gcd_eq_gcd_ab]
  ext <;> simp [sC, cH] <;> ring

theorem eq_zsmul_of_cH_sC {c x : ℤ × ℤ} (hc : c ≠ 0) (hH : cH c x = 0) {k : ℤ}
    (hs : sC c x = k * Int.gcd c.1 c.2) : x = k • c := by
  have hg : (Int.gcd c.1 c.2 : ℤ) ≠ 0 := by
    have : 0 < Int.gcd c.1 c.2 := Int.gcd_pos_iff.2 (ne_zero_or hc)
    exact_mod_cast this.ne'
  apply smul_right_injective (ℤ × ℤ) hg
  simp only
  rw [gcd_smul_eq, hH, hs, zero_smul, add_zero, smul_smul, mul_comm]

theorem cH_dvd (c v : ℤ × ℤ) : (Int.gcd c.1 c.2 : ℤ) ∣ cH c v :=
  Dvd.dvd.sub (Dvd.dvd.mul_left (Int.gcd_dvd_left _ _) _) (Dvd.dvd.mul_left (Int.gcd_dvd_right _ _) _)

theorem cX_self_pos {c : ℤ × ℤ} (hc : c ≠ 0) : 0 < cX c c := by
  rw [cX_self]
  have h := ne_zero_or hc
  rcases h with h | h
  · have := pow_pos (abs_pos.2 h) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (c.1 + 2 * c.2)]
  · have := pow_pos (abs_pos.2 h) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (2 * c.1 + c.2)]

variable {c : ℤ × ℤ} {T : ℤ}

/-- Every seam vertex lies on a cycle of the successor map that closes after `N` steps up to `j`
periods, `j ≥ 1`, with `3N < 2G + 6 gcd`. -/
theorem exists_cycle (hc : c ≠ 0) {v : ℤ × ℤ} (hv : IsSeam c T v) :
    ∃ N : ℕ, ∃ j : ℤ, 1 ≤ N ∧ 3 * (N : ℤ) < 2 * offsBound c + 6 * Int.gcd c.1 c.2 ∧ 0 < j ∧
      (seamNext c T)^[N] v = v + j • c := by
  have hg0 : 0 < Int.gcd c.1 c.2 := Int.gcd_pos_iff.2 (ne_zero_or hc)
  set g : ℤ := (Int.gcd c.1 c.2 : ℤ) with hgdef
  have hg : 0 < g := by rw [hgdef]; exact_mod_cast hg0
  set lo : ℤ := (T - offsBound c) / (3 * g)
  set hi : ℤ := (T + offsBound c) / (3 * g)
  have h3g : 0 < 3 * g := by positivity
  set tgt : Finset (ℤ × ℤ) := Finset.Ico 0 g ×ˢ Finset.Icc lo hi
  let f : ℕ → ℤ × ℤ := fun i =>
    (sC c ((seamNext c T)^[i] v) % g, cH c ((seamNext c T)^[i] v) / g)
  have maps : Set.MapsTo f ↑(Finset.range (tgt.card + 1)) ↑tgt := by
    intro i _
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Ico, Finset.coe_Icc, Set.mem_Ico,
      Set.mem_Icc, f, tgt]
    refine ⟨⟨Int.emod_nonneg _ hg.ne', Int.emod_lt_of_pos _ hg⟩, ?_, ?_⟩
    · obtain ⟨b1, -⟩ := band (isSeam_iterate hv i)
      have e := Int.ediv_mul_cancel (cH_dvd c ((seamNext c T)^[i] v))
      rw [← hgdef] at e
      have : (T - offsBound c) / (3 * g) < cH c ((seamNext c T)^[i] v) / g + 1 := by
        rw [Int.ediv_lt_iff_lt_mul h3g]
        nlinarith
      omega
    · obtain ⟨-, b2⟩ := band (isSeam_iterate hv i)
      have e := Int.ediv_mul_cancel (cH_dvd c ((seamNext c T)^[i] v))
      rw [← hgdef] at e
      rw [Int.le_ediv_iff_mul_le h3g]
      nlinarith
  obtain ⟨a, ha, b, hb, hab, hfab⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) maps
  -- the general step, for `a < b`
  have key : ∀ a b : ℕ, a < b → b ≤ tgt.card → f a = f b →
      ∃ N : ℕ, ∃ j : ℤ, 1 ≤ N ∧ 3 * (N : ℤ) < 2 * offsBound c + 6 * g ∧ 0 < j ∧
        (seamNext c T)^[N] v = v + j • c := by
    intro a b hlt hb hf
    simp only [f, Prod.mk.injEq] at hf
    obtain ⟨hs, hh⟩ := hf
    set va := (seamNext c T)^[a] v
    set vb := (seamNext c T)^[b] v
    have hHa := Int.ediv_mul_cancel (cH_dvd c va)
    have hHb := Int.ediv_mul_cancel (cH_dvd c vb)
    rw [← hgdef] at hHa hHb
    have hH : cH c (vb - va) = 0 := by rw [cH_sub]; rw [← hHa, ← hHb, hh]; ring
    have hdvd : g ∣ sC c (vb - va) := by
      rw [sC_sub]; exact Int.ModEq.dvd hs
    obtain ⟨k, hk⟩ := hdvd
    have hx : vb - va = k • c := eq_zsmul_of_cH_sC hc hH (by rw [hk]; ring)
    have hHk : cH c (k • c) = 0 := by rw [cH_zsmul, cH_self, mul_zero]
    have hstep : (seamNext c T)^[b - a] v = v + k • c := by
      apply seamNext_iterate_injOn (isSeam_iterate hv _) ((isSeam_add hHk v).2 hv) a
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, seamNext_iterate_add hHk]
      change vb = va + k • c
      rw [← hx]; abel
    refine ⟨b - a, k, by omega, ?_, ?_, hstep⟩
    · -- the count
      have hcard : (tgt.card : ℤ) = g * (hi + 1 - lo).toNat := by
        simp only [tgt, Finset.card_product, Int.card_Ico, Int.card_Icc, sub_zero]
        push_cast
        rw [Int.toNat_of_nonneg hg.le]
      have e1 := Int.ediv_mul_le (T + offsBound c) h3g.ne'
      have e2 := Int.lt_ediv_add_one_mul_self (T - offsBound c) h3g
      have hba : ((b - a : ℕ) : ℤ) ≤ tgt.card := by
        have : b - a ≤ tgt.card := le_trans (Nat.sub_le b a) hb
        exact_mod_cast this
      rcases le_or_gt (hi + 1 - lo) 0 with hle | hgt
      · simp only [Int.toNat_of_nonpos hle, Nat.cast_zero, mul_zero] at hcard
        rw [hcard] at hba
        have := offs_bounds c 0
        nlinarith
      · rw [Int.toNat_of_nonneg hgt.le] at hcard
        rw [hcard] at hba
        have := offs_bounds c 0
        nlinarith
    · -- `j ≥ 1`
      have hlt' := cX_lt_iterate hv (n := b - a) (by omega)
      rw [hstep, cX_add, cX_zsmul] at hlt'
      have hpos := cX_self_pos hc
      by_contra hk0
      have hk0 : k ≤ 0 := not_lt.1 hk0
      nlinarith
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h (by simpa [Nat.lt_succ_iff] using hb) hfab
  · exact key b a h (by simpa [Nat.lt_succ_iff] using ha) hfab.symm

/-! ## Bounds in terms of the circumference -/

theorem ellOf_sq (c : ℤ × ℤ) :
    ellOf c.1 c.2 ^ 2 = (c.1 : ℝ) ^ 2 + c.1 * c.2 + c.2 ^ 2 := norm_latPt_sq c.1 c.2

theorem offsBound_le_two_ell (c : ℤ × ℤ) : (offsBound c : ℝ) ≤ 2 * ellOf c.1 c.2 := by
  have hℓ := ellOf_sq c
  have h0 : 0 ≤ ellOf c.1 c.2 := norm_nonneg _
  have b : ∀ x : ℝ, x ^ 2 ≤ (2 * ellOf c.1 c.2) ^ 2 → |x| ≤ 2 * ellOf c.1 c.2 :=
    fun x hx => abs_le_of_sq_le_sq hx (by positivity)
  simp only [offsBound, Int.cast_max, Int.cast_abs, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat]
  refine max_le (max_le (b _ ?_) (b _ ?_)) (b _ ?_) <;> rw [mul_pow, hℓ] <;>
    nlinarith [sq_nonneg ((c.1 : ℝ) + c.2), sq_nonneg (c.1 : ℝ), sq_nonneg (c.2 : ℝ)]

theorem gcd_le_ell {c : ℤ × ℤ} (hc : c ≠ 0) : (Int.gcd c.1 c.2 : ℝ) ≤ ellOf c.1 c.2 := by
  have hpos : 0 < c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 := by
    have := cX_self_pos hc; rw [cX_self] at this; omega
  have hdvd : (Int.gcd c.1 c.2 : ℤ) ^ 2 ∣ c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 := by
    have h1 := Int.gcd_dvd_left c.1 c.2
    have h2 := Int.gcd_dvd_right c.1 c.2
    refine Dvd.dvd.add (Dvd.dvd.add (pow_dvd_pow_of_dvd h1 2) ?_) (pow_dvd_pow_of_dvd h2 2)
    rw [sq]; exact mul_dvd_mul h1 h2
  have hle : ((Int.gcd c.1 c.2 : ℤ) : ℝ) ^ 2 ≤ ellOf c.1 c.2 ^ 2 := by
    rw [ellOf_sq]
    exact_mod_cast Int.le_of_dvd hpos hdvd
  have := abs_le_of_sq_le_sq hle (norm_nonneg _)
  rw [abs_of_nonneg (by positivity)] at this
  exact_mod_cast this

/-- Every seam vertex lies on a closed seam cycle of at most `4ℓ` vertices. -/
theorem exists_cycle_ell (hc : c ≠ 0) {v : ℤ × ℤ} (hv : IsSeam c T v) :
    ∃ N : ℕ, ∃ j : ℤ, 1 ≤ N ∧ (N : ℝ) ≤ 4 * ellOf c.1 c.2 ∧ 0 < j ∧
      (seamNext c T)^[N] v = v + j • c := by
  obtain ⟨N, j, h1, h2, h3, h4⟩ := exists_cycle hc hv
  refine ⟨N, j, h1, ?_, h3, h4⟩
  have h2' : 3 * (N : ℝ) < 2 * (offsBound c : ℝ) + 6 * (Int.gcd c.1 c.2 : ℝ) := by exact_mod_cast h2
  have := offsBound_le_two_ell c
  have := gcd_le_ell hc
  have : 0 ≤ ellOf c.1 c.2 := norm_nonneg _
  linarith

end

end FixedSep.Seam

/-! # Turning: the angle sums of the shallow fans along a seam cycle -/

namespace FixedSep.Seam

noncomputable section

open FixedSep Complex
open scoped Real

/-- `X`'s triangle in sector `k` at `v` is positively oriented. -/
def Ccw (X : ℤ × ℤ → ℂ) (v : ℤ × ℤ) (k : Fin 6) : Prop :=
  0 < ((X (v + ustep (k + 1)) - X v) / (X (v + ustep k) - X v)).im

/-- The sum of the angles at `v` of the shallow faces, for the chord angles of `X`. -/
def capX (X : ℤ × ℤ → ℂ) (c : ℤ × ℤ) (T : ℤ) (v : ℤ × ℤ) : ℝ :=
  ∑ k : Fin 6, if Deep c T (sector v k).1 then 0 else chordAngle X (sector v k).1 (sector v k).2

theorem ne_zero_of_im_div_pos {a b : ℂ} (h : 0 < (b / a).im) : a ≠ 0 ∧ b ≠ 0 := by
  refine ⟨?_, ?_⟩ <;> rintro rfl <;> simp at h

/-- For a positively oriented triangle `0, a, b`, the angle at `0` from its side lengths is
`arg (b / a)`. -/
theorem triAngle_eq_arg {a b : ℂ} (h : 0 < (b / a).im) :
    triAngle ‖a - b‖ ‖b‖ ‖a‖ = arg (b / a) := by
  obtain ⟨ha, hb⟩ := ne_zero_of_im_div_pos h
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb
  have num : ‖b‖ ^ 2 + ‖a‖ ^ 2 - ‖a - b‖ ^ 2 = 2 * (a.re * b.re + a.im * b.im) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  have key : (‖b‖ ^ 2 + ‖a‖ ^ 2 - ‖a - b‖ ^ 2) / (2 * ‖b‖ * ‖a‖) = Real.cos (arg (b / a)) := by
    rw [Complex.cos_arg (div_ne_zero hb ha), norm_div, Complex.div_re, Complex.normSq_eq_norm_sq,
      num]
    field_simp
  rw [triAngle, key, Real.arccos_cos (Complex.arg_nonneg_iff.2 h.le) (Complex.arg_le_pi _)]

theorem chordAngle_sector (X : ℤ × ℤ → ℂ) (v : ℤ × ℤ) (k : Fin 6) :
    chordAngle X (sector v k).1 (sector v k).2 =
      triAngle ‖(X (v + ustep k) - X v) - (X (v + ustep (k + 1)) - X v)‖
        ‖X (v + ustep (k + 1)) - X v‖ ‖X (v + ustep k) - X v‖ := by
  obtain ⟨h0, h1, h2⟩ := corner_sector v k
  rw [chordAngle, h0, h1, h2, sub_sub_sub_cancel_right, norm_sub_rev (X v)]

theorem chordAngle_sector_eq_arg {X : ℤ × ℤ → ℂ} {v : ℤ × ℤ} {k : Fin 6} (h : Ccw X v k) :
    chordAngle X (sector v k).1 (sector v k).2 =
      arg ((X (v + ustep (k + 1)) - X v) / (X (v + ustep k) - X v)) := by
  rw [chordAngle_sector]
  exact triAngle_eq_arg h

theorem coe_chordAngle_sector {X : ℤ × ℤ → ℂ} {v : ℤ × ℤ} {k : Fin 6} (h : Ccw X v k) :
    (chordAngle X (sector v k).1 (sector v k).2 : Real.Angle) =
      (arg (X (v + ustep (k + 1)) - X v) : Real.Angle) - arg (X (v + ustep k) - X v) := by
  obtain ⟨ha, hb⟩ := ne_zero_of_im_div_pos h
  rw [chordAngle_sector_eq_arg h, Complex.arg_div_coe_angle hb ha]

theorem coe_angle_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : Real.Angle) = ∑ i ∈ s, (f i : Real.Angle) :=
  map_sum Real.Angle.coeHom f s

/-- A sum over the shallow sectors of a cyclic difference telescopes to the values at the up and
down steps. -/
theorem sum_shallow_telescope {M : Type*} [AddCommGroup M] (D : Fin 6 → Prop) [DecidablePred D]
    (θ : Fin 6 → M) {ku kd : Fin 6} (hu : ∀ k, (¬D (k - 1) ∧ D k) ↔ k = ku)
    (hd : ∀ k, (D (k - 1) ∧ ¬D k) ↔ k = kd) :
    ∑ k, (if D k then 0 else θ (k + 1) - θ k) = θ ku - θ kd := by
  have h1 : ∑ k, (if D k then 0 else θ (k + 1)) = ∑ k, (if D (k - 1) then 0 else θ k) := by
    apply Fintype.sum_equiv (Equiv.addRight 1)
    intro k
    simp
  have h2 : ∀ k, (if D k then 0 else θ (k + 1) - θ k) =
      (if D k then 0 else θ (k + 1)) - (if D k then 0 else θ k) := by
    intro k; split_ifs <;> simp
  have h3 : ∀ k, (if D (k - 1) then 0 else θ k) - (if D k then 0 else θ k) =
      (if k = ku then θ k else 0) - (if k = kd then θ k else 0) := by
    intro k
    by_cases a : D (k - 1) <;> by_cases b : D k
    · have h1 : k ≠ ku := fun h => ((hu k).2 h).1 a
      have h2 : k ≠ kd := fun h => ((hd k).2 h).2 b
      rw [if_pos a, if_pos b, if_neg h1, if_neg h2]
    · have h1 : k ≠ ku := fun h => ((hu k).2 h).1 a
      have h2 : k = kd := (hd k).1 ⟨a, b⟩
      rw [if_pos a, if_neg b, if_neg h1, if_pos h2]
    · have h1 : k = ku := (hu k).1 ⟨a, b⟩
      have h2 : k ≠ kd := fun h => a ((hd k).2 h).1
      rw [if_neg a, if_pos b, if_pos h1, if_neg h2]
    · have h1 : k ≠ ku := fun h => b ((hu k).2 h).2
      have h2 : k ≠ kd := fun h => a ((hd k).2 h).1
      rw [if_neg a, if_neg b, if_neg h1, if_neg h2, sub_self, sub_self]
  rw [Finset.sum_congr rfl (fun k _ => h2 k), Finset.sum_sub_distrib, h1, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (fun k _ => h3 k), Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp

section turning

variable {X : ℤ × ℤ → ℂ} {c : ℤ × ℤ} {T : ℤ} {v : ℤ × ℤ}

theorem isUp_iff (hv : IsSeam c T v) (k : Fin 6) : IsUp c T v k ↔ k = upStep c T v :=
  ⟨fun h => up_unique h (isUp_upStep hv), fun h => h ▸ isUp_upStep hv⟩

theorem isDown_iff (hv : IsSeam c T v) (k : Fin 6) : IsDown c T v k ↔ k = downStep c T v :=
  ⟨fun h => down_unique h (isDown_downStep hv), fun h => h ▸ isDown_downStep hv⟩

/-- At a seam vertex whose shallow triangles are positively oriented, the shallow angle sum is the
angle from the down edge to the up edge, mod `2π`. -/
theorem coe_capX (hv : IsSeam c T v) (hccw : ∀ k, ¬Deep c T (sector v k).1 → Ccw X v k) :
    (capX X c T v : Real.Angle) =
      (arg (X (v + ustep (upStep c T v)) - X v) : Real.Angle) -
        arg (X (v + ustep (downStep c T v)) - X v) := by
  have e : (capX X c T v : Real.Angle) = ∑ k : Fin 6, (if Deep c T (sector v k).1 then 0 else
      ((arg (X (v + ustep (k + 1)) - X v) : Real.Angle) - arg (X (v + ustep k) - X v))) := by
    rw [capX, coe_angle_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · simp
    · rw [coe_chordAngle_sector (hccw k hk)]
  rw [e]
  exact sum_shallow_telescope (fun k => Deep c T (sector v k).1)
    (fun k => (arg (X (v + ustep k) - X v) : Real.Angle)) (isUp_iff hv) (isDown_iff hv)

theorem periodic_zsmul (hX : ∀ v, X (v + c) = X v) (j : ℤ) (v : ℤ × ℤ) : X (v + j • c) = X v := by
  induction j using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_smul, one_smul, ← add_assoc, hX, ih]
  | pred n ih =>
    rw [← ih, ← hX (v + (-(n : ℤ) - 1) • c)]
    congr 1
    rw [sub_smul, one_smul]
    abel

/-- Along a closed seam cycle of `N` vertices, the shallow angle sums add up to `N π` mod `2π`
(the turning of the closed polygon `X(w_i)`). -/
theorem coe_sum_capX_cycle (hX : ∀ v, X (v + c) = X v) {w : ℕ → ℤ × ℤ}
    (hws : ∀ i, IsSeam c T (w i)) (hsucc : ∀ i, w (i + 1) = seamNext c T (w i)) {N : ℕ}
    (hN : 1 ≤ N) {j : ℤ} (hcyc : w N = w 0 + j • c)
    (hccw : ∀ i k, ¬Deep c T (sector (w i) k).1 → Ccw X (w i) k) :
    ((∑ i ∈ Finset.range N, capX X c T (w i) : ℝ) : Real.Angle) =
      -((N : ℤ) • (π : Real.Angle)) := by
  let up : ℕ → Real.Angle := fun i => (arg (X (w (i + 1)) - X (w i)) : Real.Angle)
  let dn : ℕ → Real.Angle :=
    fun i => (arg (X (w i + ustep (downStep c T (w i))) - X (w i)) : Real.Angle)
  have hcap : ∀ i, (capX X c T (w i) : Real.Angle) = up i - dn i := by
    intro i
    rw [coe_capX (hws i) (hccw i)]
    simp only [up, dn, hsucc, seamNext]
  -- the up edge is a nonzero vector
  have hne : ∀ i, X (w (i + 1)) - X (w i) ≠ 0 := by
    intro i
    obtain ⟨h1, -⟩ := isUp_upStep (hws i)
    have := (ne_zero_of_im_div_pos (hccw i _ h1)).2
    rwa [sub_add_cancel, ← seamNext, ← hsucc] at this
  have hdn : ∀ i, dn (i + 1) = up i + (π : Real.Angle) := by
    intro i
    simp only [dn, up]
    rw [hsucc i, seamNext_add_downStep (hws i), ← hsucc i,
      show X (w i) - X (w (i + 1)) = -(X (w (i + 1)) - X (w i)) by ring,
      Complex.arg_neg_coe_angle (hne i)]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hHj : cH c (j • c) = 0 := by rw [cH_zsmul, cH_self, mul_zero]
  have hdn0 : dn 0 = dn (n + 1) := by
    simp only [dn]
    rw [hcyc, downStep_add hHj, add_right_comm, periodic_zsmul hX, periodic_zsmul hX]
  have hsum : ∑ i ∈ Finset.range (n + 1), dn i =
      ∑ i ∈ Finset.range (n + 1), up i + ((n + 1 : ℕ) : ℤ) • (π : Real.Angle) := by
    rw [Finset.sum_range_succ', hdn0, hdn n, Finset.sum_range_succ (fun i => up i)]
    simp only [hdn]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
    push_cast
    rw [add_smul, one_smul, natCast_zsmul]
    abel
  rw [coe_angle_sum, Finset.sum_congr rfl (fun i _ => hcap i), Finset.sum_sub_distrib, hsum]
  abel

/-- Two periodic maps with positively oriented shallow triangles have the same total shallow angle
along a closed seam cycle, as soon as the two totals differ by less than `2π`. -/
theorem sum_capX_sub_eq_zero {Y : ℤ × ℤ → ℂ} (hX : ∀ v, X (v + c) = X v)
    (hY : ∀ v, Y (v + c) = Y v) {w : ℕ → ℤ × ℤ} (hws : ∀ i, IsSeam c T (w i))
    (hsucc : ∀ i, w (i + 1) = seamNext c T (w i)) {N : ℕ} (hN : 1 ≤ N) {j : ℤ}
    (hcyc : w N = w 0 + j • c)
    (hccwX : ∀ i k, ¬Deep c T (sector (w i) k).1 → Ccw X (w i) k)
    (hccwY : ∀ i k, ¬Deep c T (sector (w i) k).1 → Ccw Y (w i) k)
    (hlt : |∑ i ∈ Finset.range N, (capX X c T (w i) - capX Y c T (w i))| < 2 * π) :
    ∑ i ∈ Finset.range N, (capX X c T (w i) - capX Y c T (w i)) = 0 := by
  have h0 : ((∑ i ∈ Finset.range N, (capX X c T (w i) - capX Y c T (w i)) : ℝ) :
      Real.Angle) = 0 := by
    rw [Finset.sum_sub_distrib, Real.Angle.coe_sub, coe_sum_capX_cycle hX hws hsucc hN hcyc hccwX,
      coe_sum_capX_cycle hY hws hsucc hN hcyc hccwY, sub_self]
  obtain ⟨m, hm⟩ := Real.Angle.coe_eq_zero_iff.1 h0
  have hpi : 0 < 2 * π := by positivity
  rw [← hm, zsmul_eq_mul, abs_mul, abs_of_pos hpi] at hlt
  have h1 : |(m : ℝ)| < 1 := lt_of_mul_lt_mul_right (by rwa [one_mul]) hpi.le
  rw [abs_lt] at h1
  have a : (-1 : ℤ) < m := by exact_mod_cast h1.1
  have b : m < 1 := by exact_mod_cast h1.2
  have hm0 : m = 0 := by omega
  rw [← hm, hm0, zero_smul]

end turning

end

end FixedSep.Seam

/-! # The seam lemma -/

namespace FixedSep.Seam

noncomputable section

open FixedSep Complex
open scoped Real

/-! ## The discrete exponential turns counterclockwise -/

theorem latPt_ustep_succ (k : Fin 6) :
    latPt (ustep (k + 1)).1 (ustep (k + 1)).2 = ω * latPt (ustep k).1 (ustep k).2 := by
  have h := ω_sq
  fin_cases k <;> simp [latPt, ustep] <;>
    first | ring1 | linear_combination (-1 : ℂ) * h | linear_combination h

theorem norm_latPt_ustep (k : Fin 6) : ‖latPt (ustep k).1 (ustep k).2‖ = 1 := by
  have h := norm_latPt_sq (ustep k).1 (ustep k).2
  have h1 : ((ustep k).1 : ℝ) ^ 2 + (ustep k).1 * (ustep k).2 + ((ustep k).2 : ℝ) ^ 2 = 1 := by
    fin_cases k <;> simp [ustep]
  rw [h1] at h
  have h0 := norm_nonneg (latPt (ustep k).1 (ustep k).2)
  nlinarith

theorem step_close {A B AE : ℂ} {κ : ℝ} (hc : ‖A - AE‖ + ‖B - ω * AE‖ ≤ κ ^ 3) (k : Fin 6) :
    ‖((ustep k).1 : ℂ) * A + (ustep k).2 * B - latPt (ustep k).1 (ustep k).2 * AE‖ ≤ κ ^ 3 := by
  have e : ((ustep k).1 : ℂ) * A + (ustep k).2 * B - latPt (ustep k).1 (ustep k).2 * AE =
      ((ustep k).1 : ℂ) * (A - AE) + (ustep k).2 * (B - ω * AE) := by
    simp only [latPt]; ring
  have h1 : ‖(((ustep k).1 : ℤ) : ℂ)‖ ≤ 1 := by fin_cases k <;> simp [ustep]
  have h2 : ‖(((ustep k).2 : ℤ) : ℂ)‖ ≤ 1 := by fin_cases k <;> simp [ustep]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have t1 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (A - AE))
  have t2 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (B - ω * AE))
  linarith

theorem im_div_pos_of {x y : ℂ} (h : 0 < (x * (starRingEnd ℂ) y).im) : 0 < (x / y).im := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have hn : 0 < Complex.normSq y := Complex.normSq_pos.2 hy
  have e : (x / y).im = (x * (starRingEnd ℂ) y).im / Complex.normSq y := by
    rw [Complex.div_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [e]
  exact div_pos h hn

theorem norm_add4_le (p q s t : ℂ) : ‖p + q + s + t‖ ≤ ‖p‖ + ‖q‖ + ‖s‖ + ‖t‖ := by
  have h1 := norm_add_le (p + q + s) t
  have h2 := norm_add_le (p + q) s
  have h3 := norm_add_le p q
  linarith

/-- Two consecutive chords of an exponential whose steps are within `κ³` of `z₀` and `ω z₀`,
`‖z₀‖ = κ ≤ 1/16`, turn counterclockwise. -/
theorem im_exp_ratio_pos {a b z0 : ℂ} {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 16) (nz0 : ‖z0‖ = κ)
    (hda : ‖a - z0‖ ≤ κ ^ 3) (hdb : ‖b - ω * z0‖ ≤ κ ^ 3) :
    0 < ((Complex.exp b - 1) / (Complex.exp a - 1)).im := by
  apply im_div_pos_of
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = κ + κ ^ 3 := ⟨_, rfl⟩
  have nz1 : ‖ω * z0‖ = κ := by rw [norm_mul, norm_ω, one_mul, nz0]
  have hna : ‖a‖ ≤ r := by have := norm_sub_norm_le a z0; linarith
  have hnb : ‖b‖ ≤ r := by have := norm_sub_norm_le b (ω * z0); linarith
  have hk2 : κ ^ 2 ≤ 1 / 256 := by nlinarith
  have hk3' : κ ^ 3 ≤ κ / 256 := by nlinarith
  have hrle : r ≤ 17 / 16 * κ := by linarith
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by linarith
  have hra : ‖Complex.exp a - 1 - a‖ ≤ r ^ 2 :=
    (Complex.norm_exp_sub_one_sub_id_le (hna.trans hr1)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hna 2)
  have hrb : ‖Complex.exp b - 1 - b‖ ≤ r ^ 2 :=
    (Complex.norm_exp_sub_one_sub_id_le (hnb.trans hr1)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hnb 2)
  have hny : ‖Complex.exp a - 1‖ ≤ r + r ^ 2 := by
    have := norm_sub_norm_le (Complex.exp a - 1) a; linarith
  have hdecomp : (Complex.exp b - 1) * (starRingEnd ℂ) (Complex.exp a - 1) -
      ω * z0 * (starRingEnd ℂ) z0 =
      (Complex.exp b - 1 - b) * (starRingEnd ℂ) (Complex.exp a - 1) +
        b * (starRingEnd ℂ) (Complex.exp a - 1 - a) + (b - ω * z0) * (starRingEnd ℂ) a +
        ω * z0 * (starRingEnd ℂ) (a - z0) := by
    simp only [map_sub]; ring
  have e1 : ‖(Complex.exp b - 1 - b) * (starRingEnd ℂ) (Complex.exp a - 1)‖ ≤
      r ^ 2 * (r + r ^ 2) := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul hrb hny (norm_nonneg _) (by positivity)
  have e2 : ‖b * (starRingEnd ℂ) (Complex.exp a - 1 - a)‖ ≤ r * r ^ 2 := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul hnb hra (norm_nonneg _) hr0
  have e3 : ‖(b - ω * z0) * (starRingEnd ℂ) a‖ ≤ κ ^ 3 * r := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul hdb hna (norm_nonneg _) (by positivity)
  have e4 : ‖ω * z0 * (starRingEnd ℂ) (a - z0)‖ ≤ κ * κ ^ 3 := by
    rw [norm_mul, Complex.norm_conj, nz1]
    exact mul_le_mul_of_nonneg_left hda hκ0.le
  have herr := (norm_add4_le _ _ _ _).trans (add_le_add (add_le_add (add_le_add e1 e2) e3) e4)
  rw [← hdecomp] at herr
  have hmain : (ω * z0 * (starRingEnd ℂ) z0).im = √3 / 2 * κ ^ 2 := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, nz0, Complex.im_mul_ofReal, ω_im]
  have hIm := (abs_le.1 ((Complex.abs_im_le_norm _).trans herr)).1
  rw [Complex.sub_im, hmain] at hIm
  have hs3 : (1.72 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr3 : r ^ 3 ≤ 4913 / 4096 * κ ^ 3 := by
    calc r ^ 3 ≤ (17 / 16 * κ) ^ 3 := pow_le_pow_left₀ hr0 hrle 3
      _ = 4913 / 4096 * κ ^ 3 := by ring
  have hr4 : r ^ 4 ≤ 83521 / 65536 * κ ^ 4 := by
    calc r ^ 4 ≤ (17 / 16 * κ) ^ 4 := pow_le_pow_left₀ hr0 hrle 4
      _ = 83521 / 65536 * κ ^ 4 := by ring
  have hk3r : κ ^ 3 * r ≤ 17 / 16 * κ ^ 4 := by
    calc κ ^ 3 * r ≤ κ ^ 3 * (17 / 16 * κ) := mul_le_mul_of_nonneg_left hrle (by positivity)
      _ = 17 / 16 * κ ^ 4 := by ring
  have hk20 : 0 < κ ^ 2 := by positivity
  have hk3 : κ ^ 3 ≤ κ ^ 2 / 16 := by nlinarith
  have hk4 : κ ^ 4 ≤ κ ^ 2 / 256 := by nlinarith
  have hm : 43 / 50 * κ ^ 2 ≤ √3 / 2 * κ ^ 2 := by nlinarith
  have q1 : r ^ 2 * (r + r ^ 2) = r ^ 3 + r ^ 4 := by ring
  have q2 : r * r ^ 2 = r ^ 3 := by ring
  have q3 : κ * κ ^ 3 = κ ^ 4 := by ring
  rw [q1, q2, q3] at hIm
  linarith

/-- Item: every triangle of the discrete exponential `devX A B` is positively oriented, when
`(A, B)` is within `κ³` of `(A_E, ω A_E)`, `‖A_E‖ = κ ≤ 1/16`. -/
theorem ccw_devX {A B AE : ℂ} {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 16) (hAE : ‖AE‖ = κ)
    (hc : ‖A - AE‖ + ‖B - ω * AE‖ ≤ κ ^ 3) (v : ℤ × ℤ) (k : Fin 6) : Ccw (devX A B) v k := by
  have hstep : ∀ u : ℤ × ℤ, devX A B (v + u) - devX A B v =
      devX A B v * (Complex.exp ((u.1 : ℂ) * A + u.2 * B) - 1) := by
    intro u; rw [devX_add]; simp only [devX]; ring
  unfold Ccw
  rw [hstep, hstep, mul_div_mul_left _ _ (devX_ne_zero A B v)]
  refine im_exp_ratio_pos hκ0 hκ (z0 := latPt (ustep k).1 (ustep k).2 * AE) ?_
    (step_close hc k) ?_
  · rw [norm_mul, norm_latPt_ustep, one_mul, hAE]
  · rw [← mul_assoc, ← latPt_ustep_succ]; exact step_close hc (k + 1)

/-! ## Closing -/

theorem exp_closing_eq_one {mc nc : ℤ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {A B : ℂ}
    (h : (mc : ℂ) * A + nc * B = 2 * π * I * ε) : Complex.exp ((mc : ℂ) * A + nc * B) = 1 := by
  rcases hε with rfl | rfl
  · exact exp_eq_one_of_winding A B (k := 1) (by rw [h]; push_cast; ring)
  · exact exp_eq_one_of_winding A B (k := -1) (by rw [h]; push_cast; ring)

theorem latPt_ne_zero_of_ell {mc nc : ℤ} (hℓ : 0 < ellOf mc nc) : latPt mc nc ≠ 0 := by
  intro h; rw [ellOf, h, norm_zero] at hℓ; exact lt_irrefl _ hℓ

theorem expE_closing {mc nc : ℤ} {ε : ℝ} (hℓ : 0 < ellOf mc nc) :
    (mc : ℂ) * expE mc nc ε + nc * (ω * expE mc nc ε) = 2 * π * I * ε := by
  have h := latPt_ne_zero_of_ell hℓ
  rw [show (mc : ℂ) * expE mc nc ε + nc * (ω * expE mc nc ε) = latPt mc nc * expE mc nc ε by
    simp only [latPt]; ring, expE]
  field_simp

/-! ## The reference defect -/

/-- The reference defect at `v`: the chord angles of `P` on the deep sectors and of `Z` on the
others, summed, minus `2π`. -/
def refDefect (Z P : ℤ × ℤ → ℂ) (c : ℤ × ℤ) (T : ℤ) (v : ℤ × ℤ) : ℝ :=
  (∑ k : Fin 6, if Deep c T (sector v k).1 then chordAngle P (sector v k).1 (sector v k).2
    else chordAngle Z (sector v k).1 (sector v k).2) - 2 * π

theorem refDefect_eq {Z P : ℤ × ℤ → ℂ} {c : ℤ × ℤ} {T : ℤ} {v : ℤ × ℤ}
    (hP : chordExcess P v = 0) : refDefect Z P c T v = capX Z c T v - capX P c T v := by
  have h2 : ∑ k : Fin 6, chordAngle P (sector v k).1 (sector v k).2 = 2 * π := by
    rw [← starSum_eq_sum_sector]; unfold chordExcess at hP; linarith
  have e : refDefect Z P c T v = ∑ k : Fin 6,
      ((if Deep c T (sector v k).1 then chordAngle P (sector v k).1 (sector v k).2
        else chordAngle Z (sector v k).1 (sector v k).2) -
        chordAngle P (sector v k).1 (sector v k).2) := by
    rw [refDefect, Finset.sum_sub_distrib, h2]
  rw [e, capX, capX, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem abs_capX_sub_le {X Y : ℤ × ℤ → ℂ} {c : ℤ × ℤ} {T : ℤ} {v : ℤ × ℤ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ k, ¬Deep c T (sector v k).1 →
      |chordAngle X (sector v k).1 (sector v k).2 - chordAngle Y (sector v k).1 (sector v k).2| ≤
        δ) :
    |capX X c T v - capX Y c T v| ≤ 6 * δ := by
  rw [capX, capX, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : Fin 6, |(if Deep c T (sector v k).1 then 0 else
          chordAngle X (sector v k).1 (sector v k).2) -
        (if Deep c T (sector v k).1 then 0 else chordAngle Y (sector v k).1 (sector v k).2)|
      ≤ ∑ _k : Fin 6, δ := Finset.sum_le_sum fun k _ => by
        split_ifs with hk
        · simpa using hδ
        · exact h k hk
    _ = 6 * δ := by simp

/-! ## The seam lemma -/

/-- The seam lemma (proof §4) at the near seam of threshold `T`. Let `P = devX A B` be Lemma P's
exponential for the holonomy `c = (mc, nc)`, `E = devX A_E (ω A_E)` the model, and `Z` any
`c`-periodic map whose shallow triangles at seam vertices are positively oriented with angles within
`θ` of `E`'s. Then the reference defect (deep sectors from `P`, the others from `Z`) is at most
`6 (θ + (160/(3√3)) κ²)` at every seam vertex; every seam vertex lies on a seam cycle of at most
`4ℓ` vertices, closing up after `j ≥ 1` turns of `c`; and along every seam cycle of at most `4ℓ`
vertices (in particular the shortest one) the reference defect sums to zero. -/
theorem seam_lemma {mc nc : ℤ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hℓ : 32 * π ≤ ellOf mc nc)
    {A B : ℂ} (hcl : (mc : ℂ) * A + nc * B = 2 * π * I * ε) (hM : ModulusEq A B)
    (hc : ‖A - expE mc nc ε‖ + ‖B - ω * expE mc nc ε‖ ≤ kappaOf mc nc ^ 3) (T : ℤ)
    {Z : ℤ × ℤ → ℂ} (hZ : ∀ v, Z (v + (mc, nc)) = Z v) {θ : ℝ}
    (hZccw : ∀ v, IsSeam (mc, nc) T v → ∀ k, ¬Deep (mc, nc) T (sector v k).1 → Ccw Z v k)
    (hZang : ∀ v, IsSeam (mc, nc) T v → ∀ k, ¬Deep (mc, nc) T (sector v k).1 →
      |chordAngle Z (sector v k).1 (sector v k).2 -
        chordAngle (devX (expE mc nc ε) (ω * expE mc nc ε)) (sector v k).1 (sector v k).2| ≤ θ)
    (hsmall : 24 * ellOf mc nc * (θ + 160 / (3 * √3) * kappaOf mc nc ^ 2) < 2 * π) :
    (∀ v, IsSeam (mc, nc) T v →
      |refDefect Z (devX A B) (mc, nc) T v| ≤ 6 * (θ + 160 / (3 * √3) * kappaOf mc nc ^ 2)) ∧
    (∀ v, IsSeam (mc, nc) T v → ∃ N : ℕ, ∃ j : ℤ, 1 ≤ N ∧ (N : ℝ) ≤ 4 * ellOf mc nc ∧ 0 < j ∧
      (seamNext (mc, nc) T)^[N] v = v + j • (mc, nc)) ∧
    ∀ v, IsSeam (mc, nc) T v → ∀ (N : ℕ) (j : ℤ), 1 ≤ N → (N : ℝ) ≤ 4 * ellOf mc nc →
      (seamNext (mc, nc) T)^[N] v = v + j • (mc, nc) →
      ∑ i ∈ Finset.range N,
        refDefect Z (devX A B) (mc, nc) T ((seamNext (mc, nc) T)^[i] v) = 0 := by
  have hπ := Real.pi_pos
  have hℓ0 : 0 < ellOf mc nc := by linarith
  have hκ0 : 0 < kappaOf mc nc := div_pos (by positivity) hℓ0
  have hκ : kappaOf mc nc ≤ 1 / 16 := by
    rw [kappaOf, div_le_iff₀ hℓ0]; linarith
  have hAE : ‖expE mc nc ε‖ = kappaOf mc nc := norm_expE hε
  have hS : 0 < sinhSq (A / 2) := sinhSq_half_pos_of_close hκ0 (by linarith) hAE hc
  have hc0 : ((mc, nc) : ℤ × ℤ) ≠ 0 := by
    intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 h
    simp [ellOf, latPt] at hℓ0
  have hPper : ∀ v, devX A B (v + (mc, nc)) = devX A B v :=
    devX_add_period A B (exp_closing_eq_one hε hcl)
  have hPflat : ∀ v, chordExcess (devX A B) v = 0 := fun v =>
    lemmaP_chordExcess hε hℓ hc hM
      (by rw [sub_self, sub_self, norm_zero, add_zero]; exact pow_nonneg hκ0.le 3) v
  have hPccw : ∀ v k, Ccw (devX A B) v k := ccw_devX hκ0 hκ hAE hc
  have hEP : ∀ F, IsLatFace F → ∀ j,
      |chordAngle (devX (expE mc nc ε) (ω * expE mc nc ε)) F j - chordAngle (devX A B) F j| ≤
        160 / (3 * √3) * kappaOf mc nc ^ 2 := by
    intro F hF j
    rw [chordAngle_devX_eq_rowAngle hM hS hF j]
    exact (lemmaP_chordAngle hε hℓ hc hM
      (by rw [norm_sub_rev, norm_sub_rev (ω * expE mc nc ε)]; exact hc) hF j).1
  have hvert : ∀ v, IsSeam (mc, nc) T v →
      |capX Z (mc, nc) T v - capX (devX A B) (mc, nc) T v| ≤
        6 * (θ + 160 / (3 * √3) * kappaOf mc nc ^ 2) := by
    intro v hv
    obtain ⟨k0, hk0⟩ := hv.2
    have hθ : 0 ≤ θ := (abs_nonneg _).trans (hZang v hv k0 hk0)
    apply abs_capX_sub_le (add_nonneg hθ (by positivity))
    intro k hk
    have h1 := hZang v hv k hk
    have h2 := hEP _ (isLatFace_sector v k) (sector v k).2
    have := abs_sub_le (chordAngle Z (sector v k).1 (sector v k).2)
      (chordAngle (devX (expE mc nc ε) (ω * expE mc nc ε)) (sector v k).1 (sector v k).2)
      (chordAngle (devX A B) (sector v k).1 (sector v k).2)
    linarith
  refine ⟨fun v hv => ?_, fun v hv => exists_cycle_ell hc0 hv, fun v hv N j hN hNl' hcyc => ?_⟩
  · rw [refDefect_eq (hPflat v)]; exact hvert v hv
  · have e : ∀ i, refDefect Z (devX A B) (mc, nc) T ((seamNext (mc, nc) T)^[i] v) =
        capX Z (mc, nc) T ((seamNext (mc, nc) T)^[i] v) -
          capX (devX A B) (mc, nc) T ((seamNext (mc, nc) T)^[i] v) :=
      fun i => refDefect_eq (hPflat _)
    rw [Finset.sum_congr rfl fun i _ => e i]
    have hθ : 0 ≤ θ := by
      obtain ⟨k0, hk0⟩ := hv.2
      exact (abs_nonneg _).trans (hZang v hv k0 hk0)
    have hD : 0 ≤ θ + 160 / (3 * √3) * kappaOf mc nc ^ 2 := add_nonneg hθ (by positivity)
    refine sum_capX_sub_eq_zero (w := fun i => (seamNext (mc, nc) T)^[i] v) hZ hPper
      (isSeam_iterate hv) (fun i => Function.iterate_succ_apply' _ _ _) hN hcyc
      (fun i => hZccw _ (isSeam_iterate hv i)) (fun i k _ => hPccw _ k) ?_
    calc _ ≤ ∑ i ∈ Finset.range N, |capX Z (mc, nc) T ((seamNext (mc, nc) T)^[i] v) -
          capX (devX A B) (mc, nc) T ((seamNext (mc, nc) T)^[i] v)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range N, 6 * (θ + 160 / (3 * √3) * kappaOf mc nc ^ 2) :=
          Finset.sum_le_sum fun i _ => hvert _ (isSeam_iterate hv i)
      _ = N * (6 * (θ + 160 / (3 * √3) * kappaOf mc nc ^ 2)) := by simp
      _ ≤ 4 * ellOf mc nc * (6 * (θ + 160 / (3 * √3) * kappaOf mc nc ^ 2)) :=
          mul_le_mul_of_nonneg_right hNl' (by linarith)
      _ = 24 * ellOf mc nc * (θ + 160 / (3 * √3) * kappaOf mc nc ^ 2) := by ring
      _ < 2 * π := hsmall

/-! ## The far seam -/

theorem latPt_neg (mc nc : ℤ) : latPt (-mc) (-nc) = -latPt mc nc := by
  simp only [latPt, Int.cast_neg]; ring

theorem ellOf_neg (mc nc : ℤ) : ellOf (-mc) (-nc) = ellOf mc nc := by
  rw [ellOf, ellOf, latPt_neg, norm_neg]

theorem kappaOf_neg (mc nc : ℤ) : kappaOf (-mc) (-nc) = kappaOf mc nc := by
  rw [kappaOf, kappaOf, ellOf_neg]

theorem expE_neg (mc nc : ℤ) (ε : ℝ) : expE (-mc) (-nc) (-ε) = expE mc nc ε := by
  rw [expE, expE, latPt_neg, Complex.ofReal_neg, mul_neg, neg_div_neg_eq]

theorem fH_neg (c : ℤ × ℤ) (F : LatFace) : fH (-c.1, -c.2) F = -fH c F := by
  simp only [fH, cH]; ring

/-- For the reversed holonomy and the threshold `1 - T`, the deep faces are those with
`fH c F < T`. -/
theorem deep_neg_iff (c : ℤ × ℤ) (T : ℤ) (F : LatFace) :
    Deep (-c.1, -c.2) (1 - T) F ↔ ¬Deep c T F := by
  simp only [Deep, fH_neg]
  constructor <;> intro h <;> omega

/-- The seam lemma at the far seam: `seam_lemma` for the reversed holonomy `(-mc, -nc)` and
winding `-ε`, with the same `A`, `B`, `Z` and model `E` (`expE_neg`). With threshold `1 - T_f`
its deep faces are the faces with `fH c F < T_f` (`deep_neg_iff`). -/
theorem seam_lemma_far {mc nc : ℤ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hℓ : 32 * π ≤ ellOf mc nc)
    {A B : ℂ} (hcl : (mc : ℂ) * A + nc * B = 2 * π * I * ε) (hM : ModulusEq A B)
    (hc : ‖A - expE mc nc ε‖ + ‖B - ω * expE mc nc ε‖ ≤ kappaOf mc nc ^ 3) (T : ℤ)
    {Z : ℤ × ℤ → ℂ} (hZ : ∀ v, Z (v + (mc, nc)) = Z v) {θ : ℝ}
    (hZccw : ∀ v, IsSeam (-mc, -nc) T v → ∀ k, ¬Deep (-mc, -nc) T (sector v k).1 → Ccw Z v k)
    (hZang : ∀ v, IsSeam (-mc, -nc) T v → ∀ k, ¬Deep (-mc, -nc) T (sector v k).1 →
      |chordAngle Z (sector v k).1 (sector v k).2 -
        chordAngle (devX (expE mc nc ε) (ω * expE mc nc ε)) (sector v k).1 (sector v k).2| ≤ θ)
    (hsmall : 24 * ellOf mc nc * (θ + 160 / (3 * √3) * kappaOf mc nc ^ 2) < 2 * π) :
    (∀ v, IsSeam (-mc, -nc) T v →
      |refDefect Z (devX A B) (-mc, -nc) T v| ≤ 6 * (θ + 160 / (3 * √3) * kappaOf mc nc ^ 2)) ∧
    (∀ v, IsSeam (-mc, -nc) T v → ∃ N : ℕ, ∃ j : ℤ, 1 ≤ N ∧ (N : ℝ) ≤ 4 * ellOf mc nc ∧ 0 < j ∧
      (seamNext (-mc, -nc) T)^[N] v = v + j • (-mc, -nc)) ∧
    ∀ v, IsSeam (-mc, -nc) T v → ∀ (N : ℕ) (j : ℤ), 1 ≤ N → (N : ℝ) ≤ 4 * ellOf mc nc →
      (seamNext (-mc, -nc) T)^[N] v = v + j • (-mc, -nc) →
      ∑ i ∈ Finset.range N,
        refDefect Z (devX A B) (-mc, -nc) T ((seamNext (-mc, -nc) T)^[i] v) = 0 := by
  have hZ' : ∀ v, Z (v + (-mc, -nc)) = Z v := by
    intro v
    have h := hZ (v + (-mc, -nc))
    rw [show v + (-mc, -nc) + (mc, nc) = v by ext <;> simp] at h
    exact h.symm
  have h := seam_lemma (mc := -mc) (nc := -nc) (ε := -ε)
    (by rcases hε with rfl | rfl <;> norm_num) (by rw [ellOf_neg]; exact hℓ)
    (by push_cast; linear_combination (-1 : ℂ) * hcl) hM
    (by rw [expE_neg, kappaOf_neg]; exact hc) T hZ' hZccw
    (by simpa only [expE_neg] using hZang) (by rw [ellOf_neg, kappaOf_neg]; exact hsmall)
  rw [ellOf_neg, kappaOf_neg] at h
  exact h

end

end FixedSep.Seam
