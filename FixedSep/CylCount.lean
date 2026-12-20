import FixedSep.OneCyl
import FixedSep.TubeNet

/-!
# E4 part 4: the count and the bridge

`notes/e4-rest/PLAN.md` part 4, (C) and (Br). (C): on a cylinder `(σ, c, L₀, L₁)`, `ℓ = ‖c‖`, the vertices `σ u`
whose heights `√3 (cH c u − L₀)/(2ℓ)` lie in `[a, b]` number at most `(2ℓ/√3)(b − a + 1)`: the levels `cH c u` are
multiples of `g = gcd(c)`, the key `Seam.seamKey` determines a point modulo `c` and takes `g` values on each level, and
`σ` is `c`-periodic. Hence at most `4ℓ²(1 + log ℓ)` thin vertices for `ℓ ≥ 300`: all of them when `C*` is not long,
by S1 of `lemmaT_ii`, and those within `X + 2` of an end, `X = 4ℓ + seamHt ℓ`, in any case. (Br): on a long
cylinder, `tube_placed`'s `hH` for the strip height `H* − 8ℓ`, with separation `s ≥ 4644`, `cyl_band` applies
(`H* ≥ 10ℓ`), its band chart meets the hypotheses of `tube_placed` and `tube_net`, and the height of `P₀ + v` in the
cylinder is `4ℓ` plus the strip height of `v`.
-/

set_option autoImplicit false

namespace FixedSep.CylCount

open FixedSep Net Complex Seam LatChart LatDev LatBand FixedSep.EdgeForm FixedSep.SeamBand ThinCyl LongCyl Sweep
  SeamLoad
open scoped Real

variable {N : Net}

/-! ## (C), the count -/

/-- **(C) by levels.** The values of a `c`-periodic map at the points with level `cH c u ∈ [lo, hi]` number at most
`hi − lo + gcd(c)`: the keys `seamKey c u` of chosen points lie in `[0, g) × [⌈lo/g⌉, ⌊hi/g⌋]` and determine the
point modulo `c`. -/
theorem card_le_levels {α : Type*} {σ : ℤ × ℤ → α} {c : ℤ × ℤ} (hc : c ≠ 0)
    (hper : ∀ (u : ℤ × ℤ) (n : ℤ), σ (u + n • c) = σ u) {lo hi : ℤ} (hlh : lo ≤ hi) {W : Finset α}
    (hW : ∀ v ∈ W, ∃ u, σ u = v ∧ lo ≤ cH c u ∧ cH c u ≤ hi) :
    (W.card : ℤ) ≤ hi - lo + Int.gcd c.1 c.2 := by
  have hg0 : 0 < Int.gcd c.1 c.2 := Int.gcd_pos_iff.2 (ne_zero_or hc)
  set g : ℤ := (Int.gcd c.1 c.2 : ℤ) with hgdef
  have hg : 0 < g := by rw [hgdef]; exact_mod_cast hg0
  choose! u hu using hW
  set lo' : ℤ := -((-lo) / g) with hlo'
  set hi' : ℤ := hi / g with hhi'
  set tgt : Finset (ℤ × ℤ) := Finset.Ico 0 g ×ˢ Finset.Icc lo' hi'
  have maps : Set.MapsTo (fun v => seamKey c (u v)) ↑W ↑tgt := by
    intro v hv
    obtain ⟨-, h1, h2⟩ := hu v hv
    have e := Int.ediv_mul_cancel (cH_dvd c (u v))
    rw [← hgdef] at e
    simp only [seamKey, Finset.coe_product, Set.mem_prod, Finset.coe_Ico, Finset.coe_Icc, Set.mem_Ico,
      Set.mem_Icc, tgt]
    rw [← hgdef]
    refine ⟨⟨Int.emod_nonneg _ hg.ne', Int.emod_lt_of_pos _ hg⟩, ?_, ?_⟩
    · have : -(cH c (u v) / g) ≤ (-lo) / g := by
        rw [Int.le_ediv_iff_mul_le hg]
        linarith
      rw [hlo']
      linarith
    · rw [hhi', Int.le_ediv_iff_mul_le hg]
      linarith
  have inj : Set.InjOn (fun v => seamKey c (u v)) ↑W := by
    intro v hv w hw h
    obtain ⟨k, hk⟩ := exists_zsmul_of_seamKey_eq hc h
    have e := hper (u w) k
    rw [← hk, add_sub_cancel] at e
    rw [← (hu v hv).1, ← (hu w hw).1, e]
  have hle := Finset.card_le_card_of_injOn _ maps inj
  have hcard : (tgt.card : ℤ) = g * (hi' + 1 - lo').toNat := by
    simp only [tgt, Finset.card_product, Int.card_Ico, Int.card_Icc, sub_zero]
    push_cast
    rw [Int.toNat_of_nonneg hg.le]
  have e1 : g * hi' ≤ hi := by rw [mul_comm]; exact Int.ediv_mul_le hi hg.ne'
  have e2 : g * ((-lo) / g) ≤ -lo := by rw [mul_comm]; exact Int.ediv_mul_le (-lo) hg.ne'
  have hba : (W.card : ℤ) ≤ tgt.card := by exact_mod_cast hle
  rcases le_or_gt (hi' + 1 - lo') 0 with hle' | hgt
  · simp only [Int.toNat_of_nonpos hle', Nat.cast_zero, mul_zero] at hcard
    rw [hcard] at hba
    linarith
  · rw [Int.toNat_of_nonneg hgt.le] at hcard
    rw [hcard] at hba
    have e3 : g * lo' = -(g * ((-lo) / g)) := by rw [hlo']; ring
    nlinarith

/-- **(C).** On a cylinder, the vertices `σ u` whose heights `√3 (cH c u − L₀)/(2ℓ)` lie in `[a, b]` number at most
`(2ℓ/√3)(b − a + 1)`: their levels lie in `[L₀ + (2ℓ/√3) a, L₀ + (2ℓ/√3) b]`, and `gcd(c) ≤ ℓ ≤ 2ℓ/√3`. -/
theorem card_le_heights {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ} (hC : IsCyl N σ c L₀ L₁) {a b : ℝ}
    (hab : a ≤ b) {W : Finset (Fin N.V)}
    (hW : ∀ v ∈ W, ∃ u, σ u = v ∧ a ≤ √3 * ((cH c u : ℝ) - L₀) / (2 * ‖latZ c‖) ∧
      √3 * ((cH c u : ℝ) - L₀) / (2 * ‖latZ c‖) ≤ b) :
    (W.card : ℝ) ≤ 2 * ‖latZ c‖ / √3 * (b - a + 1) := by
  have hc : 0 < ‖latZ c‖ := norm_latZ_pos hC.ne
  have h3 : 0 < √3 := by positivity
  have h3lt : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hk : 0 < 2 * ‖latZ c‖ / √3 := by positivity
  have hlev : ∀ u : ℤ × ℤ, a ≤ √3 * ((cH c u : ℝ) - L₀) / (2 * ‖latZ c‖) →
      √3 * ((cH c u : ℝ) - L₀) / (2 * ‖latZ c‖) ≤ b →
      ⌈(L₀ : ℝ) + 2 * ‖latZ c‖ / √3 * a⌉ ≤ cH c u ∧ cH c u ≤ ⌊(L₀ : ℝ) + 2 * ‖latZ c‖ / √3 * b⌋ := by
    intro u h1 h2
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)] at h2
    refine ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
    · have : 2 * ‖latZ c‖ / √3 * a ≤ (cH c u : ℝ) - L₀ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h3]
        linarith
      linarith
    · have : (cH c u : ℝ) - L₀ ≤ 2 * ‖latZ c‖ / √3 * b := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h3]
        linarith
      linarith
  rcases W.eq_empty_or_nonempty with hW0 | ⟨v, hv⟩
  · rw [hW0, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hk.le (by linarith)
  obtain ⟨u, -, h1, h2⟩ := hW v hv
  obtain ⟨hl, hh⟩ := hlev u h1 h2
  have key := card_le_levels hC.ne hC.per_zsmul (hl.trans hh) (W := W) fun w hw => by
    obtain ⟨u', hu', h1', h2'⟩ := hW w hw
    exact ⟨u', hu', hlev u' h1' h2'⟩
  have key' : (W.card : ℝ) ≤ (⌊(L₀ : ℝ) + 2 * ‖latZ c‖ / √3 * b⌋ : ℝ) -
      (⌈(L₀ : ℝ) + 2 * ‖latZ c‖ / √3 * a⌉ : ℝ) + (Int.gcd c.1 c.2 : ℝ) := by exact_mod_cast key
  have e1 := Int.floor_le ((L₀ : ℝ) + 2 * ‖latZ c‖ / √3 * b)
  have e2 := Int.le_ceil ((L₀ : ℝ) + 2 * ‖latZ c‖ / √3 * a)
  have hg : (Int.gcd c.1 c.2 : ℝ) ≤ ‖latZ c‖ := gcd_le_ell hC.ne
  have hl2 : ‖latZ c‖ ≤ 2 * ‖latZ c‖ / √3 := by
    rw [le_div_iff₀ h3]
    nlinarith
  nlinarith

/-- `log ℓ > 11/2` for `ℓ ≥ 300`, from `log 256 = 8 log 2`. -/
theorem log_gt_of_ge_300 {ℓ : ℝ} (hℓ : 300 ≤ ℓ) : 11 / 2 < Real.log ℓ := by
  have h2 := Real.log_two_gt_d9
  have h256 : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_le_log (by norm_num : (0 : ℝ) < 256) (by linarith : (256 : ℝ) ≤ ℓ)
  linarith

/-- **(C), `C*` not long.** On `lemmaT_ii`'s cylinder with `H* < ℓ(13 + 2 log ℓ)` and `ℓ ≥ 300`, a set of thin
vertices has at most `4ℓ²(1 + log ℓ)` elements: by S1 every thin vertex is `σ Y` with both heights above `ℓ + √3`,
so at most `(2ℓ/√3)(H* − 2ℓ − 2√3 + 1)`. -/
theorem card_thin_le_short (hP : N.IsPrimeSixNet) {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ}
    (hC : IsCyl N σ c L₀ L₁) (hℓ : 300 ≤ ‖latZ c‖)
    (hshort : √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) < ‖latZ c‖ * (13 + 2 * Real.log ‖latZ c‖))
    (hS1 : ∀ y k t, ShortClosing hP y k t → ∃ Y, σ Y = y ∧ cylIn c L₀ L₁ 2 Y ∧
      ‖latZ c‖ + √3 < √3 * ((cH c Y : ℝ) - L₀) / (2 * ‖latZ c‖) ∧
      ‖latZ c‖ + √3 < √3 * ((L₁ : ℝ) - cH c Y) / (2 * ‖latZ c‖))
    {W : Finset (Fin N.V)} (hW : ∀ v ∈ W, ∃ k t, ShortClosing hP v k t) :
    (W.card : ℝ) ≤ 4 * ‖latZ c‖ ^ 2 * (1 + Real.log ‖latZ c‖) := by
  have hc : 0 < ‖latZ c‖ := by linarith
  have h3 : 0 < √3 := by positivity
  have h3lo : (1.732 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hL := log_gt_of_ge_300 hℓ
  set ℓ := ‖latZ c‖ with hℓdef
  set L := Real.log ℓ
  set Hs := √3 * ((L₁ : ℝ) - L₀) / (2 * ℓ) with hHs
  have hpos : 0 ≤ 4 * ℓ ^ 2 * (1 + L) := by positivity
  rcases W.eq_empty_or_nonempty with hW0 | ⟨v₀, hv₀⟩
  · rw [hW0, Finset.card_empty, Nat.cast_zero]
    exact hpos
  have hflip : ∀ Y : ℤ × ℤ, √3 * ((L₁ : ℝ) - cH c Y) / (2 * ℓ) = Hs - √3 * ((cH c Y : ℝ) - L₀) / (2 * ℓ) := by
    intro Y
    rw [hHs]
    field_simp
    ring
  have hW' : ∀ v ∈ W, ∃ u, σ u = v ∧ ℓ + √3 ≤ √3 * ((cH c u : ℝ) - L₀) / (2 * ℓ) ∧
      √3 * ((cH c u : ℝ) - L₀) / (2 * ℓ) ≤ Hs - ℓ - √3 := by
    intro v hv
    obtain ⟨k, t, ht⟩ := hW v hv
    obtain ⟨Y, hY, -, h1, h2⟩ := hS1 v k t ht
    rw [hflip Y] at h2
    exact ⟨Y, hY, h1.le, by linarith⟩
  have hab : ℓ + √3 ≤ Hs - ℓ - √3 := by
    obtain ⟨u, -, h1, h2⟩ := hW' v₀ hv₀
    linarith
  have hcard := card_le_heights hC hab hW'
  have hk : 0 < 2 * ℓ / √3 := by positivity
  have hX : Hs - ℓ - √3 - (ℓ + √3) + 1 ≤ ℓ * (11 + 2 * L) := by linarith
  have hstep := mul_le_mul_of_nonneg_left hX hk.le
  have e1 : 11 + 2 * L ≤ 2 * √3 * (1 + L) := by
    nlinarith [mul_pos (sub_pos.2 h3lo) (sub_pos.2 hL)]
  have hfin : 2 * ℓ / √3 * (ℓ * (11 + 2 * L)) ≤ 4 * ℓ ^ 2 * (1 + L) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h3]
    nlinarith [mul_le_mul_of_nonneg_left e1 (sq_nonneg ℓ)]
  linarith

/-- **(C), the ends.** On a cylinder with `ℓ ≥ 300`, the vertices `σ u` with both heights above `ℓ + √3` and one of
them at most `X + 2`, `X = 4ℓ + seamHt ℓ`, number at most `4ℓ²(1 + log ℓ)`: twice `(2ℓ/√3)(X + 2 − ℓ − √3 + 1)`. -/
theorem card_thin_le_ends {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ} (hC : IsCyl N σ c L₀ L₁)
    (hℓ : 300 ≤ ‖latZ c‖) {W : Finset (Fin N.V)}
    (hW : ∀ v ∈ W, ∃ u, σ u = v ∧ ‖latZ c‖ + √3 < √3 * ((cH c u : ℝ) - L₀) / (2 * ‖latZ c‖) ∧
      ‖latZ c‖ + √3 < √3 * ((L₁ : ℝ) - cH c u) / (2 * ‖latZ c‖) ∧
      (√3 * ((cH c u : ℝ) - L₀) / (2 * ‖latZ c‖) ≤ 4 * ‖latZ c‖ + seamHt ‖latZ c‖ + 2 ∨
        √3 * ((L₁ : ℝ) - cH c u) / (2 * ‖latZ c‖) ≤ 4 * ‖latZ c‖ + seamHt ‖latZ c‖ + 2)) :
    (W.card : ℝ) ≤ 4 * ‖latZ c‖ ^ 2 * (1 + Real.log ‖latZ c‖) := by
  classical
  have hc : 0 < ‖latZ c‖ := by linarith
  have h3 : 0 < √3 := by positivity
  have h3lo : (1.732 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3hi : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hL := log_gt_of_ge_300 hℓ
  set ℓ := ‖latZ c‖ with hℓdef
  set L := Real.log ℓ
  set Hs := √3 * ((L₁ : ℝ) - L₀) / (2 * ℓ) with hHs
  set X := 4 * ℓ + seamHt ℓ with hXdef
  have hXe : X = ℓ * (6 + L) := by rw [hXdef, seamHt]; ring
  have hflip : ∀ Y : ℤ × ℤ, √3 * ((L₁ : ℝ) - cH c Y) / (2 * ℓ) = Hs - √3 * ((cH c Y : ℝ) - L₀) / (2 * ℓ) := by
    intro Y
    rw [hHs]
    field_simp
    ring
  set p : Fin N.V → Prop := fun v => ∃ u, σ u = v ∧ ℓ + √3 ≤ √3 * ((cH c u : ℝ) - L₀) / (2 * ℓ) ∧
    √3 * ((cH c u : ℝ) - L₀) / (2 * ℓ) ≤ X + 2 with hp
  have hX0 : ℓ + √3 ≤ X + 2 := by rw [hXe]; nlinarith
  have hnear := card_le_heights hC hX0 (W := W.filter p) fun v hv => (Finset.mem_filter.1 hv).2
  have hfar := card_le_heights hC (a := Hs - X - 2) (b := Hs - ℓ - √3) (by linarith) (W := W.filter fun v => ¬p v)
    fun v hv => by
      obtain ⟨hvW, hnp⟩ := Finset.mem_filter.1 hv
      obtain ⟨u, hu, h1, h2, h3'⟩ := hW v hvW
      rw [hflip u] at h2 h3'
      rcases h3' with h3' | h3'
      · exact absurd ⟨u, hu, h1.le, h3'⟩ hnp
      · exact ⟨u, hu, by linarith, by linarith⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := W) p
  have hsum : (W.card : ℝ) ≤ 2 * ℓ / √3 * (X + 2 - (ℓ + √3) + 1) + 2 * ℓ / √3 * (Hs - ℓ - √3 - (Hs - X - 2) + 1) := by
    rw [← hsplit, Nat.cast_add]
    linarith
  have e2 : 3 / 4 ≤ √3 * (1 + L) - 5 - L := by
    nlinarith [mul_pos (sub_pos.2 h3lo) (sub_pos.2 hL)]
  have e3 : ℓ * (5 + L) + 3 - √3 ≤ √3 * ℓ * (1 + L) := by
    nlinarith [mul_le_mul_of_nonneg_left e2 hc.le]
  have hfin : 2 * ℓ / √3 * (X + 2 - (ℓ + √3) + 1) + 2 * ℓ / √3 * (Hs - ℓ - √3 - (Hs - X - 2) + 1) ≤
      4 * ℓ ^ 2 * (1 + L) := by
    have e4 : 2 * ℓ / √3 * (X + 2 - (ℓ + √3) + 1) + 2 * ℓ / √3 * (Hs - ℓ - √3 - (Hs - X - 2) + 1) =
        4 * ℓ * (ℓ * (5 + L) + 3 - √3) / √3 := by
      rw [hXe]
      field_simp
      ring
    rw [e4, div_le_iff₀ h3]
    nlinarith [mul_le_mul_of_nonneg_left e3 (by positivity : (0 : ℝ) ≤ 4 * ℓ)]
  linarith

/-! ## (Br), the bridge -/

/-- **(Br).** On a long cylinder, `2 seamHt ℓ + ℓ ≤ H* − 8ℓ` (`tube_placed`'s `hH` for the strip height `H* − 8ℓ`),
of a net with separation `s ≥ 4644`, and for the hub `h₀` with a cone point `o₁` within `s/4`: `s ≤ ℓ`, so
`4644 ≤ ℓ` (`tube_placed`'s `hℓ`); `H* ≥ 10ℓ`, so `cyl_band` applies; its band data, which are the remaining
hypotheses of `tube_placed` and `tube_net` at `x₀ = σ P₀` with `H = H* − 8ℓ`; its development and band labels are
the cylinder chart; and the height of `P₀ + v` in the cylinder is `4ℓ` plus the strip height of `v`. -/
theorem band_of_long (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s) (hs : 4644 ≤ s)
    {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ} (hC : IsCyl N σ c L₀ L₁)
    (hH : 2 * seamHt ‖latZ c‖ + ‖latZ c‖ ≤ √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) - 8 * ‖latZ c‖)
    {o₁ h₀ : Fin N.V} (ho₁ : N.deg o₁ ≠ 6)
    (hoh : edist (N.vtxPt hP.1 o₁) (N.vtxPt hP.1 h₀) ≤ ENNReal.ofReal (s / 4)) :
    s ≤ ‖latZ c‖ ∧ 4644 ≤ ‖latZ c‖ ∧ 10 * ‖latZ c‖ ≤ √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) ∧
    ∃ (P₀ : ℤ × ℤ) (k₀ : ℕ) (R Y : ℝ) (z₀ : ℂ),
      N.deg (σ P₀) = 6 ∧
      (∀ v : Fin N.V, edist (N.vtxPt hP.1 (σ P₀)) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
        N.deg v = 6) ∧
      ‖latZ c‖ + 1 ≤ R ∧
      (devLabel N (σ P₀) k₀ c = σ P₀ ∧ devLabel N (σ P₀) k₀ (c + ustep 0) = N.lv (σ P₀) k₀) ∧
      (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2 ∧
      (∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
        devLabel N (σ P₀) k₀ u₁ = devLabel N (σ P₀) k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c) ∧
      (∀ u : ℤ × ℤ, ‖latZ u‖ < R → |bandY c (latZ u)| < Y → devLabel N (σ P₀) k₀ u ≠ h₀) ∧
      -Y + 1 + √3 / 3 ≤ bandY c z₀ ∧
      bandY c z₀ + (√3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) - 8 * ‖latZ c‖) + 1 + √3 / 3 ≤ Y ∧
      (∀ w : ℤ × ℤ, ‖latZ w‖ < R → devLabel N (σ P₀) k₀ w = σ (P₀ + w)) ∧
      (∀ u : ℤ × ℤ, |bandY c (latZ u)| ≤ Y → bandLabel N (σ P₀) k₀ c u = σ (P₀ + u)) ∧
      ∀ v : ℤ × ℤ, √3 * ((cH c (P₀ + v) : ℝ) - L₀) / (2 * ‖latZ c‖) = 4 * ‖latZ c‖ + (stripPt c z₀ v).im := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hc : 0 < ‖latZ c‖ := norm_latZ_pos hC.ne
  have hl3 : √3 ≤ ‖latZ c‖ := hC.sqrt3_le h
  have hl1 : 1 ≤ ‖latZ c‖ := le_trans (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) hl3
  have hlog : 0 ≤ Real.log ‖latZ c‖ := Real.log_nonneg hl1
  have hseam : 2 * ‖latZ c‖ ≤ seamHt ‖latZ c‖ := by
    rw [seamHt]
    nlinarith
  have hlong : 10 * ‖latZ c‖ ≤ √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) := by linarith
  obtain ⟨hsl, P₀, k₀, R, Y, z₀, h6, hcone, hcR, hclose, hband, hembc, hpole, hz₀, hz₀H, hy, hdev, hlab⟩ :=
    cyl_band hP hsep hs hC hlong ho₁ hoh
  refine ⟨hsl, by linarith, hlong, P₀, k₀, R, Y, z₀, h6, hcone, hcR, hclose, hband, hembc, hpole, hz₀, hz₀H, hdev,
    hlab, fun v => ?_⟩
  have e1 := bandY_latZ c v
  have e2 := bandY_latZ_eq hc z₀ v
  rw [cH_add, Int.cast_add]
  have e3 : √3 * (((cH c P₀ : ℝ) + (cH c v : ℝ)) - L₀) / (2 * ‖latZ c‖) =
      √3 * ((cH c P₀ : ℝ) - L₀) / (2 * ‖latZ c‖) + √3 * (cH c v : ℝ) / (2 * ‖latZ c‖) := by ring
  rw [e3, ← e1]
  linarith

end FixedSep.CylCount
