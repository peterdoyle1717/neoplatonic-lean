import IdealPrime.NoRise
import IdealPrime.RowBound

/-!
# No label reaches thirteen (second proof, nw3000 §5)

Let `L ≥ 13` be the largest label, on the spoke `ell m` of the fan at `x`, with the unit spoke `ell (m+1)` after it
and the sector `0, …, m+1` between unit spokes. Its last corner is `pred L / L < 1/2`, so the sector has more than
one nonunit spoke, and its labels climb into `L` (`fan_run`). A short first corner forces the ear `1, 2, 5, 13`, the
rise excluded by `rise_false`. A long first corner makes `x` a head; `row_next` twice and `row_three` force
`L = 13` and heads `x₁, x₂` with the single spokes `v = ell m` (labels `5`, `2`), and the fan at `v` reads
`x₃, x₂, x₁, x` with labels `1, 2, 5, 13` and first corner `1/2`, again a rise.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests Finset
open scoped Real

noncomputable section

/-- A unit Markov corner `1 + c² + k² = 3ck` with `k ≥ 2` is short (`2c ≤ k`) or long (`5k ≤ 2c`). -/
theorem corner_split {k c : ℤ} (hk : 2 ≤ k) (hm : 1 + c ^ 2 + k ^ 2 = 3 * c * k) : 2 * c ≤ k ∨ 5 * k ≤ 2 * c := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]

/-- Below a label `L ≥ 3` with a unit third side, the smaller neighbour is less than `L/2`. -/
theorem pred_half {L c : ℤ} (hL : 3 ≤ L) (hcL : c ≤ L) (hm : L ^ 2 + c ^ 2 + 1 = 3 * L * c) : 2 * c < L := by
  by_contra h
  push Not at h
  have h1 : c ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hcL)]
  have h2 : c ≤ 1 := by nlinarith
  nlinarith

/-- The smaller neighbour of a label `≥ 13` is at least five. -/
theorem pred_five {L c : ℤ} (hL : 13 ≤ L) (hm : L ^ 2 + c ^ 2 + 1 = 3 * L * c) : 5 ≤ c := by
  by_contra h
  push Not at h
  nlinarith

/-- A neighbour below five of a label `≥ 5` is `2`, below `5`. -/
theorem pred_two {K c : ℤ} (hK : 5 ≤ K) (hc : 1 ≤ c) (hc5 : c < 5) (hm : K ^ 2 + c ^ 2 + 1 = 3 * K * c) :
    c = 2 ∧ K = 5 := by
  have hK3 : K < 3 * c := by nlinarith
  have hK12 : K ≤ 12 := by omega
  interval_cases c <;> interval_cases K <;> omega

/-- A label `≥ 13` beside `5` with a unit third side is `13`. -/
theorem thirteen {L : ℤ} (hL : 13 ≤ L) (hm : L ^ 2 + 5 ^ 2 + 1 = 3 * L * 5) : L = 13 := by
  have : (L - 2) * (L - 13) = 0 := by linear_combination hm
  rcases mul_eq_zero.1 this with h | h <;> omega

/-- A strictly increasing run: its first value is below every later one. -/
theorem inc_lt {k : ℕ → ℤ} {a b : ℕ} (h : ∀ i, a ≤ i → i + 1 ≤ b → k i < k (i + 1)) :
    ∀ i, a + 1 ≤ i → i ≤ b → k a < k i := by
  intro i hai
  induction i, hai using Nat.le_induction with
  | base => intro hb; exact h a le_rfl hb
  | succ i hai ih => intro hb; exact (ih (by omega)).trans (h i (by omega) hb)

variable {N : Net} {R : RivinWitness N}

/-- In a first-long sector `0, …, m+1` of the fan at `x`, the first nonunit label is at most the last. -/
theorem climb_first_le (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 1 / 2 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (h0 : fanB F₀ Y₀ 0 = 0)
    (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) {m : ℕ}
    (hmid : ∀ i, 0 < i → i < m + 1 → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i) (hm2 : 2 ≤ m) :
    tlam R (fseq F₀ 1).t (fseq F₀ 1).i < tlam R (fseq F₀ 2).t (fseq F₀ 2).i ∧
      tlam R (fseq F₀ 2).t (fseq F₀ 2).i ≤ tlam R (fseq F₀ m).t (fseq F₀ m).i := by
  obtain ⟨hk, hc, hdl, hnn, hu, hmk, hone⟩ := fan_ladder hN hP hL hM hE hmin hq hq1 F₀ hXY
  simp only at hk hc hdl hnn hu hmk hone
  have hk0 := unit_zero F₀ hXY h0
  have hlt : tlam R (fseq F₀ 1).t (fseq F₀ 1).i < tlam R (fseq F₀ 2).t (fseq F₀ 2).i :=
    Ladder.long_climbs (k := fun j => tlam R (fseq F₀ j).t (fseq F₀ j).i)
      (c := fun j => tlam R (fseq F₀ j).t ((fseq F₀ j).i + 1)) (p := fun j => -fanB F₀ Y₀ j)
      hdl hnn hmk hone (j := 0) hk0 (hmid 1 (by omega) (by omega)) (hmid 2 (by omega) (by omega))
      (by simp only; linarith)
  refine ⟨hlt, ?_⟩
  have := Ladder.climb_le_top (k := fun j => tlam R (fseq F₀ j).t (fseq F₀ j).i)
      (c := fun j => tlam R (fseq F₀ j).t ((fseq F₀ j).i + 1)) (p := fun j => -fanB F₀ Y₀ j)
      hdl hnn hmk hone (a := 1) (b := m) (fun i h1 h2 => hmid i (by omega) (by omega)) hlt 2 (by omega) hm2
  simpa only using this

/-- **The largest label closes its sector** (nw3000 §5). In the fan at `x` from a unit spoke at position `0`, a sector
`0, …, m+1` whose last nonunit label `L = k m ≥ 13` is the largest label of `T` is impossible. -/
theorem sector_rise (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) (hC : N.connectedB = true) {q : ℝ}
    (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 543 / 1000 < q) (hq1 : q < 1)
    (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (h0 : fanB F₀ Y₀ 0 = 0) {m : ℕ}
    (hmid : ∀ i, 0 < i → i < m + 1 → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i)
    (hum : tlam R (fseq F₀ (m + 1)).t (fseq F₀ (m + 1)).i = 1)
    (hbig : 13 ≤ tlam R (fseq F₀ m).t (fseq F₀ m).i)
    (hmax : ∀ t ∈ R.T, ∀ i, tlam R t i ≤ tlam R (fseq F₀ m).t (fseq F₀ m).i) : False := by
  have hq' : 1 / 2 < q := by linarith
  obtain ⟨hk, hc, hdl, hnn, hu, hmk, hone⟩ := fan_ladder hN hP hL hM hE hmin hq' hq1 F₀ hXY
  simp only at hk hc hdl hnn hu hmk hone
  have hk0 := unit_zero F₀ hXY h0
  have hm0 : m ≠ 0 := by rintro rfl; omega
  -- the last corner is below `1/2`
  have hMm := hmk m
  rw [hum] at hMm
  have hcm : 2 * tlam R (fseq F₀ m).t ((fseq F₀ m).i + 1) < tlam R (fseq F₀ m).t (fseq F₀ m).i :=
    pred_half (by omega) (hmax _ (fseq F₀ m).mem _) (by linear_combination hMm)
  have hM0 := hmk 0
  rw [hk0, zero_add] at hM0
  have hd0 := drop_labels F₀ hXY 0
  rw [hk0, zero_add] at hd0
  push_cast at hd0
  rw [one_mul] at hd0
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · -- a single nonunit spoke: the sector is shorter than one
    obtain rfl : m = 1 := by omega
    have hc0 : 2 * tlam R (fseq F₀ 0).t ((fseq F₀ 0).i + 1) < tlam R (fseq F₀ 1).t (fseq F₀ 1).i :=
      pred_half (by omega) (hmax _ (fseq F₀ 0).mem _) (by linear_combination hM0)
    obtain ⟨n, hn⟩ := int_of_unit F₀ hXY hum
    have hd1 := drop_labels F₀ hXY 1
    rw [hum] at hd1
    push_cast at hd1
    have hL0 : (0 : ℝ) < tlam R (fseq F₀ 1).t (fseq F₀ 1).i := by
      exact_mod_cast (show 0 < tlam R (fseq F₀ 1).t (fseq F₀ 1).i by omega)
    have a0 : ((2 * tlam R (fseq F₀ 0).t ((fseq F₀ 0).i + 1) : ℤ) : ℝ) < tlam R (fseq F₀ 1).t (fseq F₀ 1).i := by
      exact_mod_cast hc0
    have a1 : ((2 * tlam R (fseq F₀ 1).t ((fseq F₀ 1).i + 1) : ℤ) : ℝ) < tlam R (fseq F₀ 1).t (fseq F₀ 1).i := by
      exact_mod_cast hcm
    have p0 : (0 : ℝ) < tlam R (fseq F₀ 0).t ((fseq F₀ 0).i + 1) := by exact_mod_cast hc 0
    have p1 : (0 : ℝ) < tlam R (fseq F₀ 1).t ((fseq F₀ 1).i + 1) := by exact_mod_cast hc 1
    push_cast at a0 a1
    rw [h0, zero_sub, eq_div_iff hL0.ne'] at hd0
    rw [eq_div_iff (by positivity)] at hd1
    have hlo : (-1 : ℝ) < n := by rw [← hn]; nlinarith
    have hhi : (n : ℝ) < 0 := by rw [← hn]; nlinarith
    have : (-1 : ℤ) < n := by exact_mod_cast hlo
    have : n < 0 := by exact_mod_cast hhi
    omega
  -- the labels climb into `L`
  have hinc : ∀ i, 1 ≤ i → i + 1 ≤ m →
      tlam R (fseq F₀ i).t (fseq F₀ i).i < tlam R (fseq F₀ (i + 1)).t (fseq F₀ (i + 1)).i := by
    rcases fan_run hN hP hL hM hE hmin hq' hq1 F₀ hXY (a := 1) (b := m) (by omega)
      (fun i h1 h2 => hmid i (by omega) (by omega)) with hinc | hdec
    · exact hinc
    · have h' : -tlam R (fseq F₀ 1).t (fseq F₀ 1).i < -tlam R (fseq F₀ m).t (fseq F₀ m).i :=
        inc_lt (k := fun j => -tlam R (fseq F₀ j).t (fseq F₀ j).i) (fun i h1 h2 => neg_lt_neg (hdec i h1 h2))
          m (by omega) le_rfl
      have := hmax _ (fseq F₀ 1).mem (fseq F₀ 1).i
      omega
  have hk1 : 2 ≤ tlam R (fseq F₀ 1).t (fseq F₀ 1).i := hmid 1 (by omega) (by omega)
  have hk12 := hinc 1 le_rfl (by omega)
  rcases corner_split hk1 (c := tlam R (fseq F₀ 0).t ((fseq F₀ 0).i + 1)) (by linear_combination hM0) with hshort | hlong
  · -- a short first corner: the ear `1, 2, 5, 13`
    rcases (show tlam R (fseq F₀ 1).t (fseq F₀ 1).i = 2 ∨ 3 ≤ tlam R (fseq F₀ 1).t (fseq F₀ 1).i by omega)
      with h2 | h3
    · have hc0 : tlam R (fseq F₀ 0).t ((fseq F₀ 0).i + 1) = 1 := by have := hc 0; omega
      have hk2 : tlam R (fseq F₀ 2).t (fseq F₀ 2).i = 5 :=
        Ladder.two_five (k := fun j => tlam R (fseq F₀ j).t (fseq F₀ j).i)
          (c := fun j => tlam R (fseq F₀ j).t ((fseq F₀ j).i + 1)) hmk hone (i := 1) h2 (hmid 2 (by omega) (by omega))
      have hm3 : 3 ≤ m := by
        by_contra h
        obtain rfl : m = 2 := by omega
        omega
      have hk3 : tlam R (fseq F₀ 3).t (fseq F₀ 3).i = 13 :=
        Ladder.five_thirteen (k := fun j => tlam R (fseq F₀ j).t (fseq F₀ j).i)
          (c := fun j => tlam R (fseq F₀ j).t ((fseq F₀ j).i + 1)) (p := fun j => -fanB F₀ Y₀ j)
          hdl hnn hmk hone (i := 1) h2 hk2 (hmid 3 (by omega) (by omega))
      exact rise_false hN hP hL hM hE hC hmin hq hq1 F₀ hXY h0 (by rw [hd0, hc0, h2]; norm_num) h2 hk2 hk3
    · have := Ladder.short_descends (k := fun j => tlam R (fseq F₀ j).t (fseq F₀ j).i)
          (c := fun j => tlam R (fseq F₀ j).t ((fseq F₀ j).i + 1)) (p := fun j => -fanB F₀ Y₀ j)
          hc hdl hnn hmk hone (j := 0) hk0 h3 (hmid 2 (by omega) (by omega)) (by
            have hB : (0 : ℝ) < tlam R (fseq F₀ 1).t (fseq F₀ 1).i := by exact_mod_cast (show 0 < tlam R (fseq F₀ 1).t (fseq F₀ 1).i by omega)
            have : ((2 * tlam R (fseq F₀ 0).t ((fseq F₀ 0).i + 1) : ℤ) : ℝ) ≤ tlam R (fseq F₀ 1).t (fseq F₀ 1).i := by
              exact_mod_cast hshort
            push_cast at this
            simp only
            have e : fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1 ≤ 1 / 2 := by
              rw [hd0, div_le_iff₀ (by positivity)]; linarith
            linarith)
      have h21 : tlam R (fseq F₀ 2).t (fseq F₀ 2).i < tlam R (fseq F₀ 1).t (fseq F₀ 1).i := this
      have h12 : tlam R (fseq F₀ 1).t (fseq F₀ 1).i < tlam R (fseq F₀ 2).t (fseq F₀ 2).i := hk12
      omega
  -- a long first corner: `x` is a head
  have hlong' : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1 := by
    have hB : (0 : ℝ) < tlam R (fseq F₀ 1).t (fseq F₀ 1).i := by
      exact_mod_cast (show 0 < tlam R (fseq F₀ 1).t (fseq F₀ 1).i by omega)
    have : ((5 * tlam R (fseq F₀ 1).t (fseq F₀ 1).i : ℤ) : ℝ) ≤ ((2 * tlam R (fseq F₀ 0).t ((fseq F₀ 0).i + 1) : ℤ) : ℝ) := by
      exact_mod_cast hlong
    push_cast at this
    rw [hd0, le_div_iff₀ hB]; linarith
  obtain ⟨m', hcap', hmid'⟩ := cap_end hN hP hL hM hE hmin hq' hq1 F₀ hXY h0 hlong'
  have hmm : m' = m := by
    rcases lt_trichotomy m' m with h | h | h
    · have := unit_at F₀ hXY (n := 3) (j := m' + 1) (by rw [hcap']; norm_num)
      have := hmid (m' + 1) (by omega) (by omega)
      omega
    · exact h
    · have := hmid' (m + 1) (by omega) (by omega)
      omega
  rw [hmm] at hcap'
  -- the next head `x₁`, first label `P = pred L ≥ 5`
  obtain ⟨F₁, Y₁, hx1, hXY₁, h01, he0, he1, hen, hfirst, hk1'⟩ :=
    row_next hN hP hL hM hE hmin hq' hq1 F₀ hXY h0 hlong' hcap' (by omega)
  have hP5 : 5 ≤ tlam R (fseq F₀ m).t ((fseq F₀ m).i + 1) := pred_five hbig (by linear_combination hMm)
  obtain ⟨m₁, hcap₁, hmid₁⟩ := cap_end hN hP hL hM hE hmin hq' hq1 F₁ hXY₁ h01 hfirst
  have hm₁ : m₁ ≠ 0 := by
    rintro rfl
    rw [zero_add] at hcap₁
    have := unit_at F₁ hXY₁ (n := 3) (j := 1) (by rw [hcap₁]; norm_num)
    omega
  have hK₁ : tlam R (fseq F₁ 1).t (fseq F₁ 1).i ≤ tlam R (fseq F₁ m₁).t (fseq F₁ m₁).i ∧
      (2 ≤ m₁ → tlam R (fseq F₁ 1).t (fseq F₁ 1).i < tlam R (fseq F₁ m₁).t (fseq F₁ m₁).i) := by
    rcases Nat.lt_or_ge m₁ 2 with h | h
    · obtain rfl : m₁ = 1 := by omega
      exact ⟨le_rfl, fun h' => by omega⟩
    · have := climb_first_le hN hP hL hM hE hmin hq' hq1 F₁ hXY₁ h01 hfirst hmid₁ h
      exact ⟨by omega, fun _ => by omega⟩
  -- the head `x₂`, and `row_three`
  obtain ⟨F₂, Y₂, hx2, hXY₂, h02, he0₂, he1₂, hen₂, hfirst₂, hk2'⟩ :=
    row_next hN hP hL hM hE hmin hq' hq1 F₁ hXY₁ h01 hfirst hcap₁ (by omega)
  obtain ⟨m₂, hcap₂, hmid₂⟩ := cap_end hN hP hL hM hE hmin hq' hq1 F₂ hXY₂ h02 hfirst₂
  have h5 := row_three hN hP hL hM hE hmin hq hq1 F₀ hXY h0 hlong' hcap' hmid (by omega) F₁ hx1 hXY₁ h01 he0 he1
    hen hfirst hcap₁ hmid₁ (by omega) F₂ hx2 hXY₂ h02 he0₂ he1₂ hen₂ hfirst₂ hcap₂ hmid₂
  obtain ⟨hk₁, hc₁, hdl₁, hnn₁, hu₁, hmk₁, hone₁⟩ := fan_ladder hN hP hL hM hE hmin hq' hq1 F₁ hXY₁
  simp only at hk₁ hc₁ hdl₁ hnn₁ hu₁ hmk₁ hone₁
  have hum₁ := unit_at F₁ hXY₁ (n := 3) (j := m₁ + 1) (by rw [hcap₁]; norm_num)
  have hM₁ := hmk₁ m₁
  rw [hum₁] at hM₁
  have hm₂ : m₂ ≠ 0 := by
    rintro rfl
    rw [zero_add] at hcap₂
    have := unit_at F₂ hXY₂ (n := 3) (j := 1) (by rw [hcap₂]; norm_num)
    have h1 : tlam R (fseq F₁ m₁).t ((fseq F₁ m₁).i + 1) = 1 := by rw [← hk2']; exact this
    rw [h1] at hM₁
    have : 5 ≤ tlam R (fseq F₁ m₁).t (fseq F₁ m₁).i := by omega
    nlinarith
  have hK₂ : tlam R (fseq F₂ 1).t (fseq F₂ 1).i ≤ tlam R (fseq F₂ m₂).t (fseq F₂ m₂).i ∧
      (2 ≤ m₂ → tlam R (fseq F₂ 2).t (fseq F₂ 2).i ≤ tlam R (fseq F₂ m₂).t (fseq F₂ m₂).i ∧
        tlam R (fseq F₂ 1).t (fseq F₂ 1).i < tlam R (fseq F₂ 2).t (fseq F₂ 2).i) := by
    rcases Nat.lt_or_ge m₂ 2 with h | h
    · obtain rfl : m₂ = 1 := by omega
      exact ⟨le_rfl, fun h' => by omega⟩
    · have := climb_first_le hN hP hL hM hE hmin hq' hq1 F₂ hXY₂ h02 hfirst₂ hmid₂ h
      exact ⟨by omega, fun _ => ⟨this.2, this.1⟩⟩
  -- `P₁ = 2`, `K₁ = 5`
  obtain ⟨hP₁, hK₁5⟩ := pred_two (K := tlam R (fseq F₁ m₁).t (fseq F₁ m₁).i)
    (c := tlam R (fseq F₁ m₁).t ((fseq F₁ m₁).i + 1)) (by omega) (hc₁ m₁) (by rw [← hk2']; omega)
    (by linear_combination hM₁)
  have e₁ : m₁ = 1 := by
    by_contra h
    have := hK₁.2 (by omega)
    omega
  subst e₁
  have hPeq : tlam R (fseq F₀ m).t ((fseq F₀ m).i + 1) = 5 := by omega
  have hL13 : tlam R (fseq F₀ m).t (fseq F₀ m).i = 13 := thirteen hbig (by rw [← hPeq]; linear_combination hMm)
  have hk21 : tlam R (fseq F₂ 1).t (fseq F₂ 1).i = 2 := by rw [hk2', hP₁]
  obtain ⟨hk₂, hc₂, hdl₂, hnn₂, hu₂, hmk₂, hone₂⟩ := fan_ladder hN hP hL hM hE hmin hq' hq1 F₂ hXY₂
  simp only at hk₂ hc₂ hdl₂ hnn₂ hu₂ hmk₂ hone₂
  have e₂ : m₂ = 1 := by
    by_contra h
    obtain ⟨a, b⟩ := hK₂.2 (by omega)
    have := Ladder.two_five (k := fun j => tlam R (fseq F₂ j).t (fseq F₂ j).i)
      (c := fun j => tlam R (fseq F₂ j).t ((fseq F₂ j).i + 1)) hmk₂ hone₂ (i := 1) hk21
      (hmid₂ 2 (by omega) (by omega))
    have h25 : tlam R (fseq F₂ 2).t (fseq F₂ 2).i = 5 := this
    omega
  subst e₂
  -- the sector at `x₂`: corners `5/2, 1/2`
  have hk20 := unit_zero F₂ hXY₂ h02
  have hk22 := unit_at F₂ hXY₂ (n := 3) (j := 1 + 1) (by rw [hcap₂]; norm_num)
  have hc21 : tlam R (fseq F₂ 1).t ((fseq F₂ 1).i + 1) = 1 := by
    have d0 := drop_labels F₂ hXY₂ 0
    have d1 := drop_labels F₂ hXY₂ 1
    rw [hk20, zero_add, hk21] at d0
    rw [hk21, hk22] at d1
    rw [h02] at d0 hfirst₂
    rw [hcap₂] at d1
    push_cast at d0 d1
    have : ((tlam R (fseq F₂ 1).t ((fseq F₂ 1).i + 1) : ℤ) : ℝ) ≤ 1 := by linarith
    have : tlam R (fseq F₂ 1).t ((fseq F₂ 1).i + 1) ≤ 1 := by exact_mod_cast this
    have := hc₂ 1
    omega
  -- the fan at `v`: `x₃, x₂, x₁, x` with labels `1, 2, 5, 13`
  obtain ⟨H, Y, hHx, hXYH, h0H, -, -, eH2, d0, -, kH1⟩ := spoke_fan F₂ 0 hc21
  have hs : fanB H Y 0 - fanB H Y 1 ≤ 1 / 2 := by
    rw [d0, show (0 + 2 : ℕ) = 1 + 1 from rfl, show (0 + 1 : ℕ) = 1 from rfl, hk22, hk21]; norm_num
  have kH2 : tlam R (fseq H 2).t (fseq H 2).i = 5 := by
    have n2 := near_sq H 2
    rw [hHx, eH2, zero_add, he1₂, he0₂, mink_comm, ← near_sq F₁ 1, hk1', hPeq] at n2
    exact int_eq_of_sq (tlam_pos R (fseq H 2).mem _) (by norm_num) n2
  have l1 : ell F₁ 1 = F₁.labs.2.2 := by
    show (fseq F₁ 1).labs.2.1 = _
    rw [fseq_succ, (TFace.turn_labs _).2]
    rfl
  have e3 : ell H 3 = F₀.labs.1 := by
    have a := F₁.rot.rot.arc_mem
    rw [TFace.labs_rot, TFace.labs_rot] at a
    simp only [rot3] at a
    rw [ell_succ H 2, eH2, hHx, zero_add, he1₂, he0₂, l1, linkNext_eq_of_mem R.closed a]
    exact he0
  have kH3 : tlam R (fseq H 3).t (fseq H 3).i = 13 := by
    have n3 := near_sq H 3
    rw [hHx, e3, zero_add, he1₂, he1, mink_comm, ← near_sq F₀ m, hL13] at n3
    exact int_eq_of_sq (tlam_pos R (fseq H 3).mem _) (by norm_num) n3
  exact rise_false hN hP hL hM hE hC hmin hq hq1 H hXYH h0H hs (kH1.trans hk21) kH2 kH3

/-- **A largest label `≥ 13` followed by a unit spoke** is impossible: the sector before it, from the last unit spoke,
closes (`sector_rise`). -/
theorem max_unit_false (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) (hC : N.connectedB = true) {q : ℝ}
    (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 543 / 1000 < q) (hq1 : q < 1) (F : TFace R)
    (hbig : 13 ≤ tlam R F.t F.i) (hu : tlam R (fseq F 1).t (fseq F 1).i = 1)
    (hmax : ∀ t ∈ R.T, ∀ i, tlam R t i ≤ tlam R F.t F.i) : False := by
  classical
  have hper : ∀ j, tlam R (fseq F (j + nper R F.labs.1)).t (fseq F (j + nper R F.labs.1)).i =
      tlam R (fseq F j).t (fseq F j).i := fun j => by
    have a := near_sq F (j + nper R F.labs.1)
    rw [ell_period F j, ← near_sq F j] at a
    exact int_eq_of_sq (tlam_pos R (fseq F _).mem _) (tlam_pos R (fseq F j).mem _) a
  have hk0 : tlam R (fseq F 0).t (fseq F 0).i = tlam R F.t F.i := rfl
  have hn1 : 2 ≤ nper R F.labs.1 := by
    have := nper_pos F
    by_contra h
    have e := hper 0
    rw [show 0 + nper R F.labs.1 = 1 by omega] at e
    omega
  -- the last unit spoke before position `n`
  set n := nper R F.labs.1 with hn
  set s := Nat.findGreatest (fun j => tlam R (fseq F j).t (fseq F j).i = 1) (n - 1) with hs
  have hs1 : 1 ≤ s := Nat.le_findGreatest (P := fun j => tlam R (fseq F j).t (fseq F j).i = 1) (by omega) hu
  have hsu : tlam R (fseq F s).t (fseq F s).i = 1 :=
    Nat.findGreatest_spec (P := fun j => tlam R (fseq F j).t (fseq F j).i = 1) (m := 1) (by omega) hu
  have hsn : s ≤ n - 1 := Nat.findGreatest_le _
  have hgt : ∀ j, s < j → j ≤ n - 1 → tlam R (fseq F j).t (fseq F j).i ≠ 1 := fun j h1 h2 =>
    Nat.findGreatest_is_greatest (P := fun j => tlam R (fseq F j).t (fseq F j).i = 1) h1 h2
  set F₀ := fseq F s with hF₀
  obtain ⟨Y₀, hXY, ha, hb⟩ := exists_aligned F₀
  have h0 := (unit_near F₀ hXY ha hb hsu).1
  have hn0 : tlam R (fseq F n).t (fseq F n).i = tlam R F.t F.i := by
    have := hper 0; rw [zero_add] at this; rw [this]; rfl
  refine sector_rise hN hP hL hM hE hC hmin hq hq1 F₀ hXY h0 (m := n - s) (fun i h1 h2 => ?_) ?_ ?_ ?_
  · rw [hF₀, fseq_fseq]
    rcases Nat.lt_or_ge (i + s) n with h | h
    · have := hgt (i + s) (by omega) (by omega)
      have := tlam_pos R (fseq F (i + s)).mem (fseq F (i + s)).i
      omega
    · rw [show i + s = n by omega, hn0]; omega
  · rw [hF₀, fseq_fseq, show n - s + 1 + s = 1 + n by omega, hper]; exact hu
  · rw [hF₀, fseq_fseq, show n - s + s = n by omega, hn0]; exact hbig
  · intro t ht i
    rw [hF₀, fseq_fseq, show n - s + s = n by omega, hn0]; exact hmax t ht i

/-- A face with a unit side and the other two at most `12` is 111, 112 or 125. -/
theorem small_of_unit {b c : ℤ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hb12 : b ≤ 12) (hc12 : c ≤ 12)
    (hd : defect 1 b c = 0) : Small 1 b c := by
  simp only [Small, defect] at hd ⊢
  interval_cases b <;> interval_cases c <;> revert hd <;> norm_num

/-- **Every face is 111, 112 or 125** (nw3000 §5). The largest label is at most `12`: a largest label `≥ 13` has a
unit side after it (`max_unit_false`) or before it (the same in the reflected witness). -/
theorem all_small (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) (hC : N.connectedB = true) {q : ℝ}
    (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 543 / 1000 < q) (hq1 : q < 1) :
    ∀ t ∈ R.T, SmallT R t := by
  classical
  intro t ht
  have hq' : 1 / 2 < q := by linarith
  obtain ⟨p₀, hp₀, hmaxp⟩ := Finset.exists_max_image (R.T.toFinset ×ˢ Finset.range 3)
    (fun p => tlam R p.1 p.2) ⟨(t, 0), by simp [ht]⟩
  simp only [Finset.mem_product, List.mem_toFinset, Finset.mem_range] at hp₀
  have hmax : ∀ t ∈ R.T, ∀ i, tlam R t i ≤ tlam R p₀.1 p₀.2 := fun t ht i => by
    rw [tlam_mod]
    exact hmaxp (t, i % 3) (by
      simp only [Finset.mem_product, List.mem_toFinset, Finset.mem_range]
      exact ⟨ht, Nat.mod_lt _ (by norm_num)⟩)
  rcases le_or_gt (tlam R p₀.1 p₀.2) 12 with h12 | h13
  · -- all labels at most `12`
    have hz := all_markov hN hP hL hM hE hmin hq' hq1 t ht
    obtain ⟨i, hi, h1⟩ := unit_edge_low hN hP hL hM hmin hq' hq1 ht hz.ge
    have l : ∀ j, 1 ≤ tlam R t j ∧ tlam R t j ≤ 12 := fun j => ⟨tlam_pos R ht j, (hmax t ht j).trans h12⟩
    simp only [defectT] at hz
    simp only [SmallT]
    interval_cases i
    · rw [h1] at hz ⊢; exact small_of_unit (l 1).1 (l 2).1 (l 1).2 (l 2).2 hz
    · rw [← small_rot, h1]
      rw [← defect_rot, h1] at hz
      exact small_of_unit (l 2).1 (l 0).1 (l 2).2 (l 0).2 hz
    · rw [← small_rot, ← small_rot, h1]
      rw [← defect_rot, ← defect_rot, h1] at hz
      exact small_of_unit (l 0).1 (l 1).1 (l 0).2 (l 1).2 hz
  -- the largest label `L ≥ 13`
  exfalso
  set F := TFace.ofT p₀.1 hp₀.1 p₀.2 with hF
  have hFL : tlam R F.t F.i = tlam R p₀.1 p₀.2 := rfl
  obtain ⟨Y, hXY, -, -⟩ := exists_aligned F
  obtain ⟨-, -, -, -, -, -, hone⟩ := fan_ladder hN hP hL hM hE hmin hq' hq1 F hXY
  simp only at hone
  have l1 : ∀ G : TFace R, ell G 1 = G.labs.2.2 := fun G => by
    show (fseq G 1).labs.2.1 = _
    rw [fseq_succ, (TFace.turn_labs _).2]
    rfl
  rcases hone 0 with h | h | h
  · have : tlam R F.t F.i = 1 := h
    omega
  · -- a unit side before `L`: the reflected witness
    set R' := R.refl hN with hR'
    set F' := F.rot.refl hN with hF'
    have hlabs : F'.labs = rev3 F.rot.labs := F.rot.refl_labs hN
    rw [TFace.labs_rot] at hlabs
    have hmk : ∀ a b, mink (R'.vec a) (R'.vec b) = mink (R.vec a) (R.vec b) := fun a b => mink_reflV _ _
    have hN' : N.rev.ClosedOriented := closedOriented_rev hN
    have hP' : PolyhedronFaces R'.T R'.vec := polyhedronFaces_refl hP
    have hL' : ∀ v, N.rev.linkCycleB v = true := fun v => linkCycleB_rev hN (hL v)
    have hM' : N.rev.maxDeg ≤ 6 := by rw [maxDeg_rev hN]; exact hM
    have hE' : N.rev.eulerB = true := by rw [eulerB_rev]; exact hE
    have hC' : N.rev.connectedB = true := by rw [connectedB_rev]; exact hC
    have hmin' : ∀ u v, u ≠ v → q ≤ -mink (R'.vec u) (R'.vec v) := fun u v h => by rw [hmk]; exact hmin u v h
    have hx : F'.labs.1 = F.labs.2.1 := by rw [hlabs]; rfl
    have he0 : ell F' 0 = F.labs.1 := by
      show F'.labs.2.1 = _
      rw [hlabs]; rfl
    have he1 : ell F' 1 = F.labs.2.2 := by
      show (fseq F' 1).labs.2.1 = _
      rw [fseq_succ, (TFace.turn_labs _).2]
      show F'.labs.2.2 = _
      rw [hlabs]; rfl
    have hk' : tlam R' F'.t F'.i = tlam R p₀.1 p₀.2 := by
      have a := near_sq F' 0
      rw [hmk, hx, he0, mink_comm] at a
      have b := near_sq F 0
      rw [show ell F 0 = F.labs.2.1 from rfl] at b
      rw [← b] at a
      exact int_eq_of_sq (tlam_pos R' F'.mem _) (tlam_pos R F.mem _) a
    have hu' : tlam R' (fseq F' 1).t (fseq F' 1).i = 1 := by
      have a := near_sq F' 1
      rw [hmk, hx, he1] at a
      have b := far_sq F 0
      rw [show ell F 0 = F.labs.2.1 from rfl, zero_add, l1, h] at b
      rw [← b] at a
      exact int_eq_of_sq (tlam_pos R' (fseq F' 1).mem _) one_pos a
    have hmax' : ∀ t' ∈ R'.T, ∀ i, tlam R' t' i ≤ tlam R' F'.t F'.i := by
      intro t' ht' i
      rw [hk']
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (show t' ∈ R.T.map rev3 from ht')
      have a := neg_mink_tlam R' ht' i
      rw [rot3_rev3_edge, hmk, mink_comm, neg_mink_tlam R ht] at a
      have e := int_eq_of_sq (tlam_pos R' ht' i) (tlam_pos R ht (2 - i % 3)) a.symm
      have := hmax t ht (2 - i % 3)
      omega
    exact max_unit_false hN' hP' hL' hM' hE' hC' hmin' hq hq1 F' (by omega) hu' hmax'
  · exact max_unit_false hN hP hL hM hE hC hmin hq hq1 F (by omega) h (by rw [hFL]; exact hmax)

end

end IdealPrime
