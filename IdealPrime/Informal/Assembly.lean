import IdealPrime.Informal.NoFlat

/-!
# The ideal prime theorem, following the informal proof (assembly in the order of Figure 1)

`neoconvex/top-level/ideal-prime-informal-proof-2026-11-05/review/corrected.md`. Rivin's polyhedron `P` (§2) is not
doubled (`not_doubled`). If the canonical horoballs pack (`q ≥ 1`, Key idea 2), the net refines the faces of `P` and
§8 makes every face strict (`strict`). Otherwise (§§3–7, one proof by contradiction): sixty degrees give a closest
pair that is a lost net edge between degree-6 vertices (`lemma_3_2`); two views of the pair give `q ≥ K > 5/8`
(`q_ge_K`); integer triangles leave only `(1,1,1), (1,1,2), (1,2,5)` (`lemma_5_small`); the partner sits in the kite
(`partner`, with `q ≥ 3/4`); and the bend budget cannot balance (`a_ne_e`, `bend_budget`). Section-by-section
correspondence: `IdealPrime/Informal/CONCORDANCE.md`.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg IdealPrime.Informal

/-- **The ideal prime theorem**, following the informal proof: Rivin's existence theorem is the only hypothesis. -/
theorem idealPrime_informal (hRiv : RivinExistence) : IdealPrimeTarget := by
  intro N hPr
  obtain ⟨hN, hC, hL, hE, -, hM⟩ := isPrimeSixNet_parts hPr
  obtain ⟨R⟩ := hRiv N hPr
  -- §2: `P` is not doubled
  rcases R.shape with hP | hD
  swap
  · exact (Informal.not_doubled hPr hD).elim
  -- Key idea 2 and §8: under packing the net's faces support `P`, strictly
  by_cases hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)
  · exact ⟨Informal.packed hP hN hL hpack, Informal.strict hPr hP hpack⟩
  exfalso
  -- §3: a closest pair is a lost net edge, both ends of degree 6
  obtain ⟨x, y, hyx, hxy, hyx', hdx, hdy, hq1, hmin⟩ := Informal.lemma_3_2 hP hN hL hM hC hpack
  -- §4: `q ≥ K > 5/8`
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hyx
  have hq : 5 / 8 < -mink (R.vec x) (R.vec y) :=
    Informal.five_eighths_lt_K.trans_le (Informal.q_ge_K hN hP hyx hxy hyx' (hL x) (hL y) hdx hdy hq1 hmin hF)
  -- §5: every triangle of `T` is `(1,1,1)`, `(1,1,2)` or `(1,2,5)`
  have hsmall := Informal.lemma_5_small hN hE hP hL hM hmin hq hq1
  -- §6: the partner sits in the kite, `q ≥ 3/4`
  obtain ⟨h34, k, l, a, n, a', e, n', e', -, -, -, -, rfl, rfl, rfl, rfl, rfl, rfl, hxk, hxl, hyk, hyl, hxa, hxn, hxa',
    hye, hyn', hye', hkl, eka, ean, ena', ea'l, eke, een', en'e', ee'l, hka, hla, hke, hle, hsx, hsy⟩ :=
    Informal.partner hN hP hL hsmall hyx hxy hdx hdy hq hq1 hmin
  -- §7: the bend budget
  obtain ⟨hae, hae'⟩ := Informal.a_ne_e hPr hxy hdx hdy
  have up : ∀ u v, (u, v) ∈ N.dedges → -mink (R.vec u) (R.vec v) ≤ 1 := fun u v h =>
    Informal.eq_2_1 hP hN (hL u) h (deg_ne_zero_of_dedge hN h)
  exact Informal.bend_budget R rfl h34 hq1 hmin hxk hxl hyk hyl hxa hxn hxa' hye hyn' hye' hkl (up _ _ eka) (up _ _ ean)
    (up _ _ ena') (up _ _ ea'l) (up _ _ eke) (up _ _ een') (up _ _ en'e') (up _ _ ee'l) hka hla hke hle hae hae' hsx hsy

/-- The realization is nondegenerate (`strictNondeg`, FixedSep). -/
theorem idealPrime_informal_nondeg (hRiv : RivinExistence) :
    ∀ N : Net, N.IsPrimeSixNet → ∃ R : IdealRealization N, StrictlyConvex R ∧ Nondegenerate R := by
  intro N hPr
  obtain ⟨R, hR⟩ := idealPrime_informal hRiv N hPr
  exact ⟨R, hR, strictNondeg N hPr R hR⟩

end IdealPrime
