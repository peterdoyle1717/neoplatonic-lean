import FixedSep.Seam

/-!
# The number of seam classes modulo `c` (blueprint node E3; the G1 audit's fix 1)

G1 spec `notes/g1-specs/2026-10-24-fixedsep-seam.md` (APPROVE WITH FIXES; the fixes in its §7).

A finite set `S` of seam vertices, pairwise incongruent modulo `c`, has `3|S| < 2 offsBound c + 6g`, where
`g = gcd(c₁, c₂)` (`card_classes_mul_three_lt`), hence `|S| < 10ℓ/3` (`card_classes_lt`); E4 sums over the seam
cycles, and this bounds their number. The key `(sC c v mod g, cH c v / g)` determines `v` modulo `c`
(`exists_zsmul_of_seamKey_eq`) and, by `band`, takes fewer than `(2 offsBound c + 6g)/3` values on the seam: the count
in the proof of `exists_cycle`, for any set of classes in place of one orbit.
-/

set_option autoImplicit false

namespace FixedSep.Seam

open FixedSep

variable {c : ℤ × ℤ} {T : ℤ}

/-- The key of `v` along `c`: its Bézout coordinate modulo `gcd (c.1, c.2)` and its height divided by it. -/
def seamKey (c v : ℤ × ℤ) : ℤ × ℤ := (sC c v % Int.gcd c.1 c.2, cH c v / Int.gcd c.1 c.2)

/-- Two lattice vectors with the same key differ by a multiple of `c`. -/
theorem exists_zsmul_of_seamKey_eq (hc : c ≠ 0) {v w : ℤ × ℤ} (h : seamKey c v = seamKey c w) :
    ∃ k : ℤ, v - w = k • c := by
  simp only [seamKey, Prod.mk.injEq] at h
  obtain ⟨hs, hh⟩ := h
  have hHv := Int.ediv_mul_cancel (cH_dvd c v)
  have hHw := Int.ediv_mul_cancel (cH_dvd c w)
  have hH : cH c (v - w) = 0 := by rw [cH_sub, ← hHv, ← hHw, hh]; ring
  have hdvd : (Int.gcd c.1 c.2 : ℤ) ∣ sC c (v - w) := by
    rw [sC_sub]; exact Int.ModEq.dvd hs.symm
  obtain ⟨k, hk⟩ := hdvd
  exact ⟨k, eq_zsmul_of_cH_sC hc hH (by rw [hk]; ring)⟩

/-- A finite set of seam vertices, pairwise incongruent modulo `c`, has `3|S| < 2 offsBound c + 6 gcd`: the keys are
distinct and lie in `[0, gcd) × [lo, hi]`, where `band` bounds the height. -/
theorem card_classes_mul_three_lt (hc : c ≠ 0) (S : Finset (ℤ × ℤ)) (hS : ∀ v ∈ S, IsSeam c T v)
    (hinc : ∀ v ∈ S, ∀ w ∈ S, ∀ k : ℤ, v - w = k • c → v = w) :
    3 * (S.card : ℤ) < 2 * offsBound c + 6 * Int.gcd c.1 c.2 := by
  have hg0 : 0 < Int.gcd c.1 c.2 := Int.gcd_pos_iff.2 (ne_zero_or hc)
  set g : ℤ := (Int.gcd c.1 c.2 : ℤ) with hgdef
  have hg : 0 < g := by rw [hgdef]; exact_mod_cast hg0
  set lo : ℤ := (T - offsBound c) / (3 * g)
  set hi : ℤ := (T + offsBound c) / (3 * g)
  have h3g : 0 < 3 * g := by positivity
  set tgt : Finset (ℤ × ℤ) := Finset.Ico 0 g ×ˢ Finset.Icc lo hi
  have maps : Set.MapsTo (seamKey c) ↑S ↑tgt := by
    intro v hv
    have hv' := hS v hv
    simp only [seamKey, Finset.coe_product, Set.mem_prod, Finset.coe_Ico, Finset.coe_Icc, Set.mem_Ico,
      Set.mem_Icc, tgt]
    rw [← hgdef]
    refine ⟨⟨Int.emod_nonneg _ hg.ne', Int.emod_lt_of_pos _ hg⟩, ?_, ?_⟩
    · obtain ⟨b1, -⟩ := band hv'
      have e := Int.ediv_mul_cancel (cH_dvd c v)
      rw [← hgdef] at e
      have : (T - offsBound c) / (3 * g) < cH c v / g + 1 := by
        rw [Int.ediv_lt_iff_lt_mul h3g]
        nlinarith
      omega
    · obtain ⟨-, b2⟩ := band hv'
      have e := Int.ediv_mul_cancel (cH_dvd c v)
      rw [← hgdef] at e
      rw [Int.le_ediv_iff_mul_le h3g]
      nlinarith
  have inj : Set.InjOn (seamKey c) ↑S := by
    intro v hv w hw h
    obtain ⟨k, hk⟩ := exists_zsmul_of_seamKey_eq hc h
    exact hinc v hv w hw k hk
  have hle := Finset.card_le_card_of_injOn (seamKey c) maps inj
  have hcard : (tgt.card : ℤ) = g * (hi + 1 - lo).toNat := by
    simp only [tgt, Finset.card_product, Int.card_Ico, Int.card_Icc, sub_zero]
    push_cast
    rw [Int.toNat_of_nonneg hg.le]
  have e1 := Int.ediv_mul_le (T + offsBound c) h3g.ne'
  have e2 := Int.lt_ediv_add_one_mul_self (T - offsBound c) h3g
  have hba : (S.card : ℤ) ≤ tgt.card := by exact_mod_cast hle
  rcases le_or_gt (hi + 1 - lo) 0 with hle' | hgt
  · simp only [Int.toNat_of_nonpos hle', Nat.cast_zero, mul_zero] at hcard
    rw [hcard] at hba
    have := offs_bounds c 0
    nlinarith
  · rw [Int.toNat_of_nonneg hgt.le] at hcard
    rw [hcard] at hba
    have := offs_bounds c 0
    nlinarith

/-- Hence fewer than `10ℓ/3` seam classes modulo `c`. -/
theorem card_classes_lt (hc : c ≠ 0) (S : Finset (ℤ × ℤ)) (hS : ∀ v ∈ S, IsSeam c T v)
    (hinc : ∀ v ∈ S, ∀ w ∈ S, ∀ k : ℤ, v - w = k • c → v = w) :
    (S.card : ℝ) < 10 / 3 * ellOf c.1 c.2 := by
  have h := card_classes_mul_three_lt hc S hS hinc
  have h' : 3 * (S.card : ℝ) < 2 * (offsBound c : ℝ) + 6 * (Int.gcd c.1 c.2 : ℝ) := by exact_mod_cast h
  have := offsBound_le_two_ell c
  have := gcd_le_ell hc
  linarith

end FixedSep.Seam
