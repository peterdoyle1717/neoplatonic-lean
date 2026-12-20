import IdealPrime.LabelBound
import IdealPrime.LowQ
import IdealPrime.MinBound
import IdealPrime.Doubled
import IdealPrime.Localize

/-! # The second proof of the ideal prime theorem (nw2920, nw3000; without `K`)

Packing gives strict convexity (`strict_of_pack`). Otherwise a closest pair is a net edge `x y` between degree-6
vertices with `q < 1` (`localize`), the global minimum bound gives `q > 543/1000` (`min_bound`), every face is 111, 112
or 125 (`all_small`: no label reaches 13), and whole125 at low `q` contradicts it (`small_false_low`). The
doubled-polygon case is impossible (`doubled_false`). -/

namespace IdealPrime

open FixedSep FixedSep.Nondeg

/-- **The ideal prime theorem, second proof**: Rivin's existence theorem is the only hypothesis. -/
theorem idealPrime_second (hRiv : RivinExistence) : IdealPrimeTarget := by
  intro N hPr
  obtain ⟨hN, hC, hL, hE, hpr, hM⟩ := isPrimeSixNet_parts hPr
  obtain ⟨R⟩ := hRiv N hPr
  rcases R.shape with hP | hD
  swap
  · exact (doubled_false (R := R) hPr hD).elim
  by_cases hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)
  · exact ⟨realizationOfPack hP hN hL hpack, strict_of_pack hP hN hC hL hpr hM hpack⟩
  exfalso
  obtain ⟨x, y, hyx, hxy, hyx', hdx, hdy, hq1, hmin⟩ := localize hP hN hL hM hC hpack
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hyx
  have hq := min_bound hN hP hyx hxy hyx' (hL x) (hL y) hdx hdy hq1 hmin hF
  exact small_false_low hN hP hL hpr (all_small hN hP hL hM hE hC hmin hq hq1) hyx hxy hdx hdy hq hq1 hmin

/-- The second proof's realization is nondegenerate (`strictNondeg`). -/
theorem idealPrime_second_nondeg (hRiv : RivinExistence) :
    ∀ N : Net, N.IsPrimeSixNet → ∃ R : IdealRealization N, StrictlyConvex R ∧ Nondegenerate R := by
  intro N hPr
  obtain ⟨R, hR⟩ := idealPrime_second hRiv N hPr
  exact ⟨R, hR, strictNondeg N hPr R hR⟩

end IdealPrime
