import FixedSep.ThinCyl
import FixedSep.CylPair

/-!
# Lemma T (ii)

B3: G1 spec `notes/g1-specs/2026-10-30-fixedsep-thincyl.md`; informal proof `notes/b3-cylinder/lemma-T-ii.md` §0, §1 and
§8. The cylinders of `FixedSep/ThinCyl.lean` (`exists_cyl_of_shortClosing`, `cyl_tall`) satisfy Lemma J's hypotheses,
and (S1) for two cylinders (`Topo.CylJ.s1`) puts every thin vertex on the cylinder `C*` of the shortest short closing
vector.
-/

set_option autoImplicit false

namespace FixedSep.ThinCyl

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart LatDev LatBand ConeChart DiscBound Deck Sweep
  NetDiscs LongCyl
open scoped Real

variable {N : Net}

/-- `hH` gives Lemma J's length `17 M ≤ L₁ - L₀` once `|c| ≥ 6`. -/
theorem long_of_hH {c : ℤ × ℤ} {L₀ L₁ : ℤ} (hc : c ≠ 0) (hc6 : 6 ≤ ‖latZ c‖)
    (hH : c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 + 12 * cStep c ≤ L₁ - L₀) : 17 * cStep c ≤ L₁ - L₀ := by
  have hS := sqrt3_mul_cStep_le (norm_latZ_pos hc)
  have hsq := sq_norm_latZ_eq c
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsl : (1.732 : ℝ) < √3 := by nlinarith [Real.sqrt_nonneg 3]
  have hM0 : (0 : ℝ) ≤ cStep c := by exact_mod_cast cStep_nonneg c
  have h1 : (1.732 : ℝ) * cStep c ≤ √3 * cStep c := mul_le_mul_of_nonneg_right hsl.le hM0
  have h2 : 6 * ‖latZ c‖ ≤ ‖latZ c‖ ^ 2 := by nlinarith
  have key : ((5 * cStep c : ℤ) : ℝ) ≤ ((c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 : ℤ) : ℝ) := by
    rw [← hsq]
    push_cast
    linarith
  have : 5 * cStep c ≤ c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 := by exact_mod_cast key
  linarith

/-- **The cylinder of a short closing vector is a Lemma J cylinder**, with both heights of `0` above `|c| + √3`
and total height at least `|c| + 4 + 2√3/3` (Lemma S's bound). -/
theorem tall (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s) (hs : 8 ≤ s) {x : Fin N.V}
    {k₀ : ℕ} {c : ℤ × ℤ} (hc : ShortClosing hP x k₀ c) {σ : ℤ × ℤ → Fin N.V} {L₀ L₁ : ℤ}
    (hC : IsCyl N σ c L₀ L₁) (hσ : σ 0 = x) :
    Topo.CylJ N σ c L₀ L₁ ∧
      ‖latZ c‖ + √3 < √3 * ((cH c 0 : ℝ) - L₀) / (2 * ‖latZ c‖) ∧
      ‖latZ c‖ + √3 < √3 * ((L₁ : ℝ) - cH c 0) / (2 * ‖latZ c‖) ∧
      cylIn c L₀ L₁ 2 0 ∧ ‖latZ c‖ + 4 + 2 * (√3 / 3) ≤ √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hc8 : 8 ≤ ‖latZ c‖ := le_trans hs (le_of_shortClosing hP hsep hc)
  obtain ⟨hc0, -, d, hd, hlt⟩ := hc
  have hd' : ∀ o : Fin N.V, N.deg o ≠ 6 → ENNReal.ofReal d ≤ edist (N.vtxPt h.1 (σ 0)) (N.vtxPt h.1 o) := by
    rw [hσ]
    exact hd
  obtain ⟨hA, hB, h2, hH⟩ := cyl_tall h hC hd' hlt hc8
  have hs0 : 0 < √3 := by positivity
  have e : √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) = √3 * ((cH c 0 : ℝ) - L₀) / (2 * ‖latZ c‖) +
      √3 * ((L₁ : ℝ) - cH c 0) / (2 * ‖latZ c‖) := by ring
  refine ⟨⟨h, hC, hH, long_of_hH hc0 (by linarith) hH⟩, hA, hB, h2, ?_⟩
  rw [e]
  linarith

/-- **Lemma T (ii)** (the desk's strengthened form, with part 1's height bound `ℓ + √3` in place of `ĥ(ℓ)`). If
some vertex is thin, let `c` be a shortest short closing vector, at `x₀` in frame `k₀`, and `ℓ := |c|`. Then
`ℓ ≥ s` and every short closing vector has length at least `ℓ` (S2); the cylinder `C* = (σ, c, L₀, L₁)` of `c` has
`σ 0 = x₀` and T4's height (C*); and every thin vertex is `σ Y` for some `Y ∈ cylIn 2 (C*)` with both heights
above `ℓ + √3` (S1). -/
theorem lemmaT_ii (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s) (hs : 8 ≤ s)
    (hex : ∃ x k₀ t, ShortClosing hP x k₀ t) :
    ∃ (c : ℤ × ℤ) (x₀ : Fin N.V) (k₀ : ℕ) (σ : ℤ × ℤ → Fin N.V) (L₀ L₁ : ℤ),
      ShortClosing hP x₀ k₀ c ∧ s ≤ ‖latZ c‖ ∧
      (∀ x k t, ShortClosing hP x k t → ‖latZ c‖ ≤ ‖latZ t‖) ∧
      IsCyl N σ c L₀ L₁ ∧ σ 0 = x₀ ∧ c.1 ^ 2 + c.1 * c.2 + c.2 ^ 2 + 12 * cStep c ≤ L₁ - L₀ ∧
      ∀ y k t, ShortClosing hP y k t → ∃ Y, σ Y = y ∧ cylIn c L₀ L₁ 2 Y ∧
        ‖latZ c‖ + √3 < √3 * ((cH c Y : ℝ) - L₀) / (2 * ‖latZ c‖) ∧
        ‖latZ c‖ + √3 < √3 * ((L₁ : ℝ) - cH c Y) / (2 * ‖latZ c‖) := by
  obtain ⟨-, hC, -, hE, -, hM⟩ := isPrimeSixNet_parts hP
  have hdeg : ∀ v, N.deg v ≤ 6 := fun v => (deg_le_maxDeg v).trans hM
  obtain ⟨c, x₀, k₀, hc, hmin⟩ := exists_min_shortClosing hP hex
  obtain ⟨σ, L₀, L₁, hCyl, hσ⟩ :=
    exists_cyl_of_shortClosing hP hsep (by linarith) hc fun t ht => hmin x₀ k₀ t ht
  obtain ⟨hJ, -, -, -, hT⟩ := tall hP hsep hs hc hCyl hσ
  refine ⟨c, x₀, k₀, σ, L₀, L₁, hc, le_of_shortClosing hP hsep hc, hmin, hCyl, hσ, hJ.hH, ?_⟩
  intro y k t ht
  obtain ⟨cy, hcy, hminy⟩ := exists_min_at hP ht
  obtain ⟨σy, L₀y, L₁y, hCy, hσy⟩ := exists_cyl_of_shortClosing hP hsep (by linarith) hcy hminy
  obtain ⟨hJy, hy0, hy1, hy2, hTy⟩ := tall hP hsep hs hcy hCy hσy
  have hcc : ‖latZ c‖ ≤ ‖latZ cy‖ := hmin y k cy hcy
  obtain ⟨Y, hY, hY2, hY0, hY1⟩ := hJ.s1 hJy hdeg hC hE hcc (by linarith [norm_nonneg (latZ c)]) hTy hy2
    (X := ‖latZ c‖ + √3) (by linarith) (by linarith)
  exact ⟨Y, hY.trans hσy, hY2, hY0, hY1⟩

end

end FixedSep.ThinCyl
