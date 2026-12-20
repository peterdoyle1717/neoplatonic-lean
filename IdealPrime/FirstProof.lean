import IdealPrime.SmallFaces
import IdealPrime.Anchor
import IdealPrime.Doubled
import IdealPrime.LemmaA

/-! # The first proof of the ideal prime theorem (closest pair, bound `K`)

Packing gives strict convexity (`strict_of_pack`). Otherwise a closest pair is a net edge `x y` between degree-6
vertices with `q < 1` (`localize`), Lemma A gives `q ≥ K > 5/8` (`lemma_A_bound`), and both cases of the faces
contradict it: an anchor face (`exists_anchor`, `no_anchor`) or every face 111, 112 or 125 (`small_false`). The
doubled-polygon case is impossible (`doubled_false`). -/

namespace IdealPrime

open FixedSep FixedSep.Nondeg

theorem five_eighths_lt_K : (5 : ℝ) / 8 < (624 + 192 * Real.sqrt 3) / 1521 := by
  have h : (171 : ℝ) / 100 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- **The ideal prime theorem, first proof**: Rivin's existence theorem is the only hypothesis. -/
theorem idealPrime_first (hRiv : RivinExistence) : IdealPrimeTarget := by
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
  have hq : 5 / 8 < -mink (R.vec x) (R.vec y) :=
    five_eighths_lt_K.trans_le (lemma_A_bound hN hP hyx hxy hyx' (hL x) (hL y) hdx hdy hq1 hmin hF)
  by_cases hs : ∀ t ∈ R.T, SmallT R t
  · exact small_false hN hP hL hpr hs hyx hxy hdx hdy hq hq1 hmin
  · exact no_anchor hN hP hL hM hmin hq hq1 (exists_anchor R hN hE hs)

/-- The first proof's realization is nondegenerate (`strictNondeg`). -/
theorem idealPrime_first_nondeg (hRiv : RivinExistence) :
    ∀ N : Net, N.IsPrimeSixNet → ∃ R : IdealRealization N, StrictlyConvex R ∧ Nondegenerate R := by
  intro N hPr
  obtain ⟨R, hR⟩ := idealPrime_first hRiv N hPr
  exact ⟨R, hR, strictNondeg N hPr R hR⟩

end IdealPrime
