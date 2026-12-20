import FixedSep.ConvexTurn

/-!
# Lemma M, Step 6: the lower bound on the half-angle sine sum

Copied unchanged in statement from `neoconvex/manager/probe/lean-test-2026-11-04/results/opus-Target.lean` (the
manager's probe, 2026-11-04), inside namespace `IdealPrime`.
-/

namespace IdealPrime


/-!
The lower bound on the half-angle sine sum in the polygon inequality (see `brief.md`).
`g i` are the angles that the sides of a polygon subtend at an interior point, and `γ` is the
angle in `(0, π)` with `sin (γ / 2) = 11 / 13` and `cos (γ / 2) = 4 √3 / 13`, about `115.59°`.
Hypothesis `hlong` says that two sides subtending more than `γ` leave enough angle for the rest.
Equality holds at the angles `π`, `γ`, `π - γ`.
-/

/-- (B) Subadditivity of `x ↦ sin (x / 2)` on `[0, 2π]`. -/
lemma sin_half_subadd {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 2 * Real.pi) :
    Real.sin ((u + v) / 2) ≤ Real.sin (u / 2) + Real.sin (v / 2) := by
  have hu' : 0 ≤ Real.sin (u / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hv' : 0 ≤ Real.sin (v / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h : (u + v) / 2 = u / 2 + v / 2 := by ring
  rw [h, Real.sin_add]
  have c1 := Real.cos_le_one (v / 2)
  have c2 := Real.cos_le_one (u / 2)
  nlinarith

/-- (B) for finite sums. -/
lemma sin_half_subadd_sum {ι : Type*} [DecidableEq ι] (g : ι → ℝ) (t : Finset ι)
    (ht : ∀ i ∈ t, 0 ≤ g i) (hle : ∑ i ∈ t, g i ≤ 2 * Real.pi) :
    Real.sin ((∑ i ∈ t, g i) / 2) ≤ ∑ i ∈ t, Real.sin (g i / 2) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha] at *
    have hx0 := ht a (Finset.mem_insert_self a t)
    have ht' : ∀ i ∈ t, 0 ≤ g i := fun i hi => ht i (Finset.mem_insert_of_mem hi)
    have hS := Finset.sum_nonneg ht'
    have := ih ht' (by linarith)
    have := sin_half_subadd hx0 hS hle
    linarith

/-- (C) Sum to product comparison. -/
lemma sin_half_pair_le {x y x' y' : ℝ} (hp : x + y = x' + y')
    (hs : 0 ≤ Real.sin ((x + y) / 4)) (hd : |x - y| ≤ |x' - y'|)
    (hd' : |x' - y'| ≤ 4 * Real.pi) :
    Real.sin (x' / 2) + Real.sin (y' / 2) ≤ Real.sin (x / 2) + Real.sin (y / 2) := by
  have key : ∀ u v : ℝ, Real.sin (u / 2) + Real.sin (v / 2)
      = 2 * Real.sin ((u + v) / 4) * Real.cos ((u - v) / 4) := by
    intro u v
    have h1 : u / 2 = (u + v) / 4 + (u - v) / 4 := by ring
    have h2 : v / 2 = (u + v) / 4 - (u - v) / 4 := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring_nf
  rw [key x y, key x' y', ← hp]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  rw [← Real.cos_abs ((x - y) / 4), ← Real.cos_abs ((x' - y') / 4), abs_div, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
  linarith

/-- (D) Exchange. -/
lemma sin_half_exchange {γ x y : ℝ} (hγπ : γ < Real.pi) (hx0 : 0 ≤ x) (hxγ : x ≤ γ)
    (hy0 : 0 ≤ y) (hyγ : y ≤ γ) :
    Real.sin (γ / 2) + Real.sin ((x + y - γ) / 2) ≤ Real.sin (x / 2) + Real.sin (y / 2) := by
  apply sin_half_pair_le (by ring)
  · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ γ - (x + y - γ)), abs_le]
    constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- (E) Counting. -/
lemma sin_half_count (γ : ℝ) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hsin : Real.sin (γ / 2) = 11 / 13) {ι : Type*} [DecidableEq ι] (g : ι → ℝ)
    (t : Finset ι) (ht : ∀ i ∈ t, 0 ≤ g i ∧ g i ≤ γ) :
    ∃ k : ℕ, ∃ r : ℝ, 0 ≤ r ∧ r ≤ γ ∧ ∑ i ∈ t, g i = k * γ + r ∧
      (k : ℝ) * (11 / 13) + Real.sin (r / 2) ≤ ∑ i ∈ t, Real.sin (g i / 2) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0, 0, le_refl _, hγ0.le, by simp, by simp⟩
  | insert a t ha ih =>
    obtain ⟨k, r, hr0, hrγ, hsum, hbd⟩ :=
      ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))
    obtain ⟨hx0, hxγ⟩ := ht a (Finset.mem_insert_self a t)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    by_cases hc : r + g a ≤ γ
    · refine ⟨k, r + g a, by linarith, hc, by rw [hsum]; ring, ?_⟩
      have := sin_half_subadd hr0 hx0 (by linarith)
      linarith
    · push Not at hc
      refine ⟨k + 1, r + g a - γ, by linarith, by linarith, by rw [hsum]; push_cast; ring, ?_⟩
      have := sin_half_exchange hγπ hr0 hrγ hx0 hxγ
      push_cast
      linarith

theorem sum_sin_half_lower_bound
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℝ) (γ : ℝ)
    (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hsin : Real.sin (γ / 2) = 11 / 13)
    (hcos : Real.cos (γ / 2) = 4 * Real.sqrt 3 / 13)
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ Real.pi)
    (hsum : ∑ i ∈ s, g i = 2 * Real.pi)
    (hlong : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → γ < g i → γ < g j →
      Real.pi - Real.arccos (1 / 3) < 2 * Real.pi - g i - g j) :
    (24 + 4 * Real.sqrt 3) / 13 ≤ ∑ i ∈ s, Real.sin (g i / 2) := by
  have hπ := Real.pi_pos
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3' : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  -- (A)
  have hγhalf : Real.pi / 2 < γ := by
    by_contra hcon
    push Not at hcon
    have h1 : 0 ≤ Real.cos γ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hcon⟩
    have h2 : Real.cos γ = Real.cos (2 * (γ / 2)) := by ring_nf
    rw [h2, Real.cos_two_mul, hcos] at h1
    nlinarith
  by_cases hcase : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ γ < g i ∧ γ < g j
  · obtain ⟨i, hi, j, hj, hij, hgi, hgj⟩ := hcase
    have hl := hlong i hi j hj hij hgi hgj
    have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
    have e1 : g i + ∑ k ∈ s.erase i, g k = ∑ k ∈ s, g k := Finset.add_sum_erase s _ hi
    have e2 : g j + ∑ k ∈ (s.erase i).erase j, g k = ∑ k ∈ s.erase i, g k :=
      Finset.add_sum_erase _ _ hj'
    have f1 : Real.sin (g i / 2) + ∑ k ∈ s.erase i, Real.sin (g k / 2)
        = ∑ k ∈ s, Real.sin (g k / 2) := Finset.add_sum_erase s (fun k => Real.sin (g k / 2)) hi
    have f2 : Real.sin (g j / 2) + ∑ k ∈ (s.erase i).erase j, Real.sin (g k / 2)
        = ∑ k ∈ s.erase i, Real.sin (g k / 2) := Finset.add_sum_erase _ (fun k => Real.sin (g k / 2)) hj'
    have ht : ∀ k ∈ (s.erase i).erase j, 0 ≤ g k := fun k hk =>
      (hg k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))).1
    have hR0 : 0 ≤ ∑ k ∈ (s.erase i).erase j, g k := Finset.sum_nonneg ht
    obtain ⟨hgi0, hgiπ⟩ := hg i hi
    obtain ⟨hgj0, hgjπ⟩ := hg j hj
    have hB := sin_half_subadd_sum g ((s.erase i).erase j) ht (by linarith)
    set R := ∑ k ∈ (s.erase i).erase j, g k
    set ω := Real.arccos (1 / 3)
    have hω0 : 0 ≤ ω := Real.arccos_nonneg _
    have hωπ : ω ≤ Real.pi := Real.arccos_le_pi _
    have hc1 : Real.sin (Real.pi / 2 - ω / 2) ≤ Real.sin (R / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_div_two_sub] at hc1
    have hcω : Real.cos (ω / 2) ^ 2 = 2 / 3 := by
      rw [Real.cos_sq, show 2 * (ω / 2) = ω by ring, Real.cos_arccos (by norm_num) (by norm_num)]
      norm_num
    have hcω0 : 0 ≤ Real.cos (ω / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hs3lt : Real.sqrt 3 < 2 := by nlinarith
    have hq : (2 + 4 * Real.sqrt 3) / 13 ≤ Real.cos (ω / 2) := by
      by_contra hcon
      push Not at hcon
      have := pow_lt_pow_left₀ hcon hcω0 two_ne_zero
      nlinarith
    have hgi' : 11 / 13 ≤ Real.sin (g i / 2) := by
      rw [← hsin]; apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith
    have hgj' : 11 / 13 ≤ Real.sin (g j / 2) := by
      rw [← hsin]; apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith
    linarith
  · push Not at hcase
    have hne : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hsum
    obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image s g hne
    have ht : ∀ i ∈ s.erase i0, 0 ≤ g i ∧ g i ≤ γ := by
      intro i hi
      obtain ⟨hne', his⟩ := Finset.mem_erase.mp hi
      refine ⟨(hg i his).1, ?_⟩
      by_contra hc
      push Not at hc
      have := hcase i0 hi0 i his (Ne.symm hne') (lt_of_lt_of_le hc (hmax i his))
      linarith
    obtain ⟨k, r, hr0, hrγ, hsumr, hbd⟩ := sin_half_count γ hγ0 hγπ hsin g (s.erase i0) ht
    have e1 : g i0 + ∑ k ∈ s.erase i0, g k = ∑ k ∈ s, g k := Finset.add_sum_erase s _ hi0
    have f1 : Real.sin (g i0 / 2) + ∑ k ∈ s.erase i0, Real.sin (g k / 2)
        = ∑ k ∈ s, Real.sin (g k / 2) := Finset.add_sum_erase s (fun k => Real.sin (g k / 2)) hi0
    obtain ⟨ha0, haπ⟩ := hg i0 hi0
    set a := g i0
    have hha : 0 ≤ Real.sin (a / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hhr : 0 ≤ Real.sin (r / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rcases k with _ | _ | _ | k
    · push_cast at hsumr
      linarith
    · -- k = 1
      push_cast at hsumr hbd
      have hC := sin_half_pair_le (x := a) (y := r) (x' := Real.pi) (y' := Real.pi - γ)
        (by linarith)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
        (by
          rw [show Real.pi - (Real.pi - γ) = γ by ring, abs_of_pos hγ0, abs_le]
          constructor <;> linarith)
        (by rw [show Real.pi - (Real.pi - γ) = γ by ring, abs_of_pos hγ0]; linarith)
      rw [Real.sin_pi_div_two, show (Real.pi - γ) / 2 = Real.pi / 2 - γ / 2 by ring,
        Real.sin_pi_div_two_sub, hcos] at hC
      linarith
    · -- k = 2
      push_cast at hsumr hbd
      have hB := sin_half_subadd ha0 hr0 (by linarith)
      have hsγ : Real.sin ((a + r) / 2) = 88 * Real.sqrt 3 / 169 := by
        rw [show (a + r) / 2 = Real.pi - 2 * (γ / 2) by linarith, Real.sin_pi_sub,
          Real.sin_two_mul, hsin, hcos]
        ring
      nlinarith
    · push_cast at hsumr hbd
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith

end IdealPrime
