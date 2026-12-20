import FixedSep.EdgeForm
import FixedSep.LatBand

/-!
# The seam hypotheses on the band of a long cylinder (C4c part 3b)

On the band of part 2b, (U5) (`strip_latChart_cylinder_band`) writes the uniformizer in the strip
coordinate as `G′ = exp(λ₀ + 2πiεz/ℓ + Λ)` with `‖Λ‖ ≤ 269 η`. The stars of the seam vertices of a
threshold `T` lie in the slab of half-width `1 + √3/3` about the threshold's strip height
`thrHt c z₀ T`; where that slab lies in (U5)'s range, part 3a gives the hypotheses `hZccw` and `hZang`
of both seam lemmas with `θ = 13 · 269 · sup η` there (`seam_hyps_slabs`). On the stars of seam
vertices the one-sided deep faces of each seam are the two-sided deep faces of the proof
(`deep_iff_deep2_near`, `deep_iff_deep2_far`). The proof places the seams near heights
`ℓ(2 + log ℓ)` and `H − ℓ(2 + log ℓ)` of the strip, where `η ≤ 3e^{−4π}ℓ^{−2π}` (`cylEta_seam`), and
then `hsmall` holds once `ℓ ≥ 4644` (`hsmall_seam`, `seam_hyps_strip`). The thresholds are chosen
so that the two-sided deep faces are exactly those whose centroid has strip height strictly between
those two heights (`seam_placement`, `deep2_iff_centroidHt`). On the band of a net, the lattice model
`latModel v = f (latChart (bandLabel …) (latZ v))` is `G ∘ stripPt` and is `c`-periodic
(`seam_hyps_placed`).
-/

set_option autoImplicit false

namespace FixedSep.SeamBand

noncomputable section

open FixedSep Net Complex Seam LatChart LatDev LatBand FixedSep.EdgeForm
open scoped Real

/-! ## Heights of seam stars in the strip coordinate -/

/-- The strip height of the threshold `T` for the period `c`: the strip height `Im stripPt c z₀ v` of
a lattice point `v` with `3 cH c v = T`. A face is deep for `(c, T)` when the strip height of its
centroid is at least this. -/
def thrHt (c : ℤ × ℤ) (z₀ : ℂ) (T : ℤ) : ℝ :=
  (√3 / 6 * T - (z₀ * (starRingEnd ℂ) (latPt c.1 c.2)).im) / ‖latPt c.1 c.2‖

theorem im_stripPt_sub_thrHt {c : ℤ × ℤ} (hc : latPt c.1 c.2 ≠ 0) (z₀ : ℂ) (v : ℤ × ℤ) (T : ℤ) :
    (stripPt c z₀ v).im - thrHt c z₀ T = √3 / 6 * (3 * (cH c v : ℝ) - T) / ‖latPt c.1 c.2‖ := by
  rw [im_stripPt hc, thrHt]
  ring

/-- The window of a seam vertex: `|3 cH c v − T| ≤ offsBound c` (`Seam.band`). -/
theorem abs_three_cH_sub_le {c : ℤ × ℤ} {T : ℤ} {v : ℤ × ℤ} (hv : IsSeam c T v) :
    |3 * cH c v - T| ≤ offsBound c := by
  obtain ⟨h1, h2⟩ := Seam.band hv
  rw [abs_le]
  constructor <;> omega

theorem cH_neg (c v : ℤ × ℤ) : cH (-c.1, -c.2) v = -cH c v := by
  simp only [cH]
  ring

theorem offsBound_neg (c : ℤ × ℤ) : offsBound (-c.1, -c.2) = offsBound c := by
  simp only [offsBound]
  rw [show -c.1 - -c.2 = -(c.1 - c.2) by ring, show 2 * -c.1 + -c.2 = -(2 * c.1 + c.2) by ring,
    show -c.1 + 2 * -c.2 = -(c.1 + 2 * c.2) by ring, abs_neg, abs_neg, abs_neg]

/-- The window of a far seam vertex: a seam vertex of `(−c, T)` has `|3 cH c v + T| ≤ offsBound c`. -/
theorem abs_three_cH_add_le {c : ℤ × ℤ} {T : ℤ} {v : ℤ × ℤ} (hv : IsSeam (-c.1, -c.2) T v) :
    |3 * cH c v - -T| ≤ offsBound c := by
  obtain ⟨h1, h2⟩ := Seam.band hv
  rw [cH_neg, offsBound_neg] at h1 h2
  rw [abs_le]
  constructor <;> omega

/-- A point of a segment whose ends have heights within `r` of `t` has height within `r` of `t`. -/
theorem abs_im_sub_le_of_mem_segment {a b z : ℂ} {t r : ℝ} (hz : z ∈ segment ℝ a b)
    (ha : |a.im - t| ≤ r) (hb : |b.im - t| ≤ r) : |z.im - t| ≤ r := by
  obtain ⟨s, u, hs, hu, hsu, rfl⟩ := hz
  have e : (s • a + u • b).im - t = s * (a.im - t) + u * (b.im - t) := by
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    linear_combination t * hsu
  rw [e]
  calc |s * (a.im - t) + u * (b.im - t)| ≤ |s * (a.im - t)| + |u * (b.im - t)| := abs_add_le _ _
    _ = s * |a.im - t| + u * |b.im - t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hu]
    _ ≤ s * r + u * r := by gcongr
    _ = r := by rw [← add_mul, hsu, one_mul]

/-- **Heights of a star.** When `|3 cH c v − T₀| ≤ offsBound c` (a seam vertex, `abs_three_cH_sub_le`
and `abs_three_cH_add_le`), every edge of the star of `v` in the strip coordinate lies within
`1 + √3/3` of the threshold height `thrHt c z₀ T₀`. -/
theorem abs_im_sub_thrHt_le {c : ℤ × ℤ} (hc : latPt c.1 c.2 ≠ 0) (z₀ : ℂ) {v : ℤ × ℤ} {T₀ : ℤ}
    (hw : |3 * cH c v - T₀| ≤ offsBound c) (j : Fin 6) :
    ∀ z ∈ segment ℝ (stripPt c z₀ v) (stripPt c z₀ (v + ustep j)),
      |z.im - thrHt c z₀ T₀| ≤ 1 + √3 / 3 := by
  have hn : 0 < ‖latPt c.1 c.2‖ := norm_pos_iff.2 hc
  have hob : (offsBound c : ℝ) ≤ 2 * ‖latPt c.1 c.2‖ := offsBound_le_two_ell c
  have hw' : |3 * (cH c v : ℝ) - T₀| ≤ offsBound c := by exact_mod_cast hw
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have hv : |(stripPt c z₀ v).im - thrHt c z₀ T₀| ≤ √3 / 3 := by
    rw [im_stripPt_sub_thrHt hc, abs_div, abs_mul, abs_of_pos hn,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ √3 / 6), div_le_iff₀ hn]
    calc √3 / 6 * |3 * (cH c v : ℝ) - T₀| ≤ √3 / 6 * (2 * ‖latPt c.1 c.2‖) := by
          gcongr; exact hw'.trans hob
      _ = √3 / 3 * ‖latPt c.1 c.2‖ := by ring
  have hstep : |(stripPt c z₀ (v + ustep j)).im - (stripPt c z₀ v).im| ≤ 1 := by
    rw [← Complex.sub_im, ← norm_stripPt_step hc z₀ v j]
    exact Complex.abs_im_le_norm _
  intro z hz
  refine abs_im_sub_le_of_mem_segment hz (hv.trans (by linarith)) ?_
  calc |(stripPt c z₀ (v + ustep j)).im - thrHt c z₀ T₀|
      ≤ |(stripPt c z₀ (v + ustep j)).im - (stripPt c z₀ v).im| +
          |(stripPt c z₀ v).im - thrHt c z₀ T₀| := abs_sub_le _ _ _
    _ ≤ 1 + √3 / 3 := add_le_add hstep hv

/-! ## The seam hypotheses from (U5) on a slab -/

/-- The closed slab of half-width `r` about the height `t`. -/
def slab (t r : ℝ) : Set ℂ := {z | |z.im - t| ≤ r}

theorem cylRep_mono {G Λ : ℂ → ℂ} {lam₀ : ℂ} {ℓ δ : ℝ} {ε : ℤ} {s s' : Set ℂ}
    (h : CylRep G Λ lam₀ ℓ ε δ s') (hs : s ⊆ s') : CylRep G Λ lam₀ ℓ ε δ s :=
  fun z hz => h z (hs hz)

/-- **The near seam.** If (U5)'s representation holds with `‖Λ‖ ≤ δ ≤ 1/20` on the slab of
half-width `1 + √3/3` about the threshold height of `(c, T)`, then `G` read in the strip coordinate
satisfies the hypotheses `hZccw` and `hZang` of `seam_lemma` with `θ = 13δ`. -/
theorem seam_hyps_near {G Λ : ℂ → ℂ} {lam₀ z₀ : ℂ} {mc nc ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hℓ : 32 * π ≤ ellOf mc nc) {δ : ℝ} (hδ : δ ≤ 1 / 20) {T : ℤ}
    (hG : CylRep G Λ lam₀ (ellOf mc nc) ε δ (slab (thrHt (mc, nc) z₀ T) (1 + √3 / 3))) :
    (∀ v, IsSeam (mc, nc) T v → ∀ k, ¬Deep (mc, nc) T (sector v k).1 →
      Ccw (fun u => G (stripPt (mc, nc) z₀ u)) v k) ∧
    (∀ v, IsSeam (mc, nc) T v → ∀ k, ¬Deep (mc, nc) T (sector v k).1 →
      |chordAngle (fun u => G (stripPt (mc, nc) z₀ u)) (sector v k).1 (sector v k).2 -
        chordAngle (devX (expE mc nc ε) (ω * expE mc nc ε)) (sector v k).1 (sector v k).2| ≤
        13 * δ) := by
  have hc : latPt mc nc ≠ 0 := latPt_ne_zero_of_ell (by linarith [Real.pi_pos])
  have hseg : ∀ v, IsSeam (mc, nc) T v → ∀ j : Fin 6, CylRep G Λ lam₀ (ellOf mc nc) ε δ
      (segment ℝ (stripPt (mc, nc) z₀ v) (stripPt (mc, nc) z₀ (v + ustep j))) :=
    fun v hv j => cylRep_mono hG (abs_im_sub_thrHt_le (c := (mc, nc)) hc z₀ (abs_three_cH_sub_le hv) j)
  exact ⟨fun v hv k _ => (seam_star_of_cyl hε hℓ hδ v k (fun j _ => hseg v hv j)).1,
    fun v hv k _ => (seam_star_of_cyl hε hℓ hδ v k (fun j _ => hseg v hv j)).2⟩

/-- **The far seam.** As `seam_hyps_near`, for the seam of `(−c, T)` of `seam_lemma_far`, with the
slab about the threshold height of `(c, −T)`. -/
theorem seam_hyps_far {G Λ : ℂ → ℂ} {lam₀ z₀ : ℂ} {mc nc ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hℓ : 32 * π ≤ ellOf mc nc) {δ : ℝ} (hδ : δ ≤ 1 / 20) {T : ℤ}
    (hG : CylRep G Λ lam₀ (ellOf mc nc) ε δ (slab (thrHt (mc, nc) z₀ (-T)) (1 + √3 / 3))) :
    (∀ v, IsSeam (-mc, -nc) T v → ∀ k, ¬Deep (-mc, -nc) T (sector v k).1 →
      Ccw (fun u => G (stripPt (mc, nc) z₀ u)) v k) ∧
    (∀ v, IsSeam (-mc, -nc) T v → ∀ k, ¬Deep (-mc, -nc) T (sector v k).1 →
      |chordAngle (fun u => G (stripPt (mc, nc) z₀ u)) (sector v k).1 (sector v k).2 -
        chordAngle (devX (expE mc nc ε) (ω * expE mc nc ε)) (sector v k).1 (sector v k).2| ≤
        13 * δ) := by
  have hc : latPt mc nc ≠ 0 := latPt_ne_zero_of_ell (by linarith [Real.pi_pos])
  have hseg : ∀ v, IsSeam (-mc, -nc) T v → ∀ j : Fin 6, CylRep G Λ lam₀ (ellOf mc nc) ε δ
      (segment ℝ (stripPt (mc, nc) z₀ v) (stripPt (mc, nc) z₀ (v + ustep j))) :=
    fun v hv j => cylRep_mono hG
      (abs_im_sub_thrHt_le (c := (mc, nc)) hc z₀ (abs_three_cH_add_le (c := (mc, nc)) hv) j)
  exact ⟨fun v hv k _ => (seam_star_of_cyl hε hℓ hδ v k (fun j _ => hseg v hv j)).1,
    fun v hv k _ => (seam_star_of_cyl hε hℓ hδ v k (fun j _ => hseg v hv j)).2⟩

/-- **(U5) on a slab.** From the conclusions of `long_cylinder` (and of
`strip_latChart_cylinder_band`): (U5)'s representation with `‖Λ‖ ≤ δ` on the slab of half-width
`1 + √3/3` about `t`, when the slab lies in `ℓ ≤ Im ≤ H − ℓ` and `269 η ≤ δ` on it. -/
theorem cylRep_slab {G Λ : ℂ → ℂ} {lam₀ : ℂ} {ℓ H t δ : ℝ} {ε : ℤ} (hℓ : 0 < ℓ)
    (hG : ∀ z ∈ Cyl.strip H, deriv G z = cexp (lam₀ + 2 * π * I * ε * z / ℓ + Λ z))
    (hΛ : ∀ z : ℂ, ℓ ≤ z.im → z.im ≤ H - ℓ → ‖Λ z‖ + ℓ * ‖deriv Λ z‖ ≤ 269 * Cyl.cylEta ℓ H z.im)
    (ht1 : ℓ ≤ t - (1 + √3 / 3)) (ht2 : t + (1 + √3 / 3) ≤ H - ℓ)
    (hδ : ∀ y, |y - t| ≤ 1 + √3 / 3 → 269 * Cyl.cylEta ℓ H y ≤ δ) :
    CylRep G Λ lam₀ ℓ ε δ (slab t (1 + √3 / 3)) := by
  intro z hz
  have hz' : |z.im - t| ≤ 1 + √3 / 3 := hz
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz'
  have h1 : ℓ ≤ z.im := by linarith
  have h2 : z.im ≤ H - ℓ := by linarith
  have hd := hG z ⟨by linarith, by linarith⟩
  refine ⟨differentiableAt_of_deriv_ne_zero (by rw [hd]; exact Complex.exp_ne_zero _), hd, ?_⟩
  have hb := hΛ z h1 h2
  have hn : 0 ≤ ℓ * ‖deriv Λ z‖ := by positivity
  linarith [hδ z.im hz']

/-- **The seam hypotheses from (U5) on two slabs.** If `G` has the conclusions of `long_cylinder` on
the strip of height `H`, with period `ℓ = ellOf mc nc ≥ 32π`, and the slabs of half-width `1 + √3/3`
about the threshold heights of `T` and `Tf − 1` lie in `ℓ ≤ Im ≤ H − ℓ` with `269 η ≤ δ ≤ 1/20` on
them, then `G` read in the strip coordinate satisfies `hZccw` and `hZang` of `seam_lemma` (threshold
`T`) and of `seam_lemma_far` (threshold `1 − Tf`), with `θ = 13δ`. -/
theorem seam_hyps_slabs {G Λ : ℂ → ℂ} {lam₀ z₀ : ℂ} {mc nc ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hℓ : 32 * π ≤ ellOf mc nc) {H : ℝ}
    (hG : ∀ z ∈ Cyl.strip H, deriv G z = cexp (lam₀ + 2 * π * I * ε * z / ellOf mc nc + Λ z))
    (hΛ : ∀ z : ℂ, ellOf mc nc ≤ z.im → z.im ≤ H - ellOf mc nc →
      ‖Λ z‖ + ellOf mc nc * ‖deriv Λ z‖ ≤ 269 * Cyl.cylEta (ellOf mc nc) H z.im)
    {T Tf : ℤ} {δ : ℝ}
    (hs1 : ellOf mc nc ≤ thrHt (mc, nc) z₀ T - (1 + √3 / 3))
    (hs2 : thrHt (mc, nc) z₀ T + (1 + √3 / 3) ≤ H - ellOf mc nc)
    (hf1 : ellOf mc nc ≤ thrHt (mc, nc) z₀ (Tf - 1) - (1 + √3 / 3))
    (hf2 : thrHt (mc, nc) z₀ (Tf - 1) + (1 + √3 / 3) ≤ H - ellOf mc nc)
    (hδs : ∀ y, |y - thrHt (mc, nc) z₀ T| ≤ 1 + √3 / 3 → 269 * Cyl.cylEta (ellOf mc nc) H y ≤ δ)
    (hδf : ∀ y, |y - thrHt (mc, nc) z₀ (Tf - 1)| ≤ 1 + √3 / 3 →
      269 * Cyl.cylEta (ellOf mc nc) H y ≤ δ)
    (hδ : δ ≤ 1 / 20) :
    (∀ v, IsSeam (mc, nc) T v → ∀ k, ¬Deep (mc, nc) T (sector v k).1 →
      Ccw (fun u => G (stripPt (mc, nc) z₀ u)) v k) ∧
    (∀ v, IsSeam (mc, nc) T v → ∀ k, ¬Deep (mc, nc) T (sector v k).1 →
      |chordAngle (fun u => G (stripPt (mc, nc) z₀ u)) (sector v k).1 (sector v k).2 -
        chordAngle (devX (expE mc nc ε) (ω * expE mc nc ε)) (sector v k).1 (sector v k).2| ≤
        13 * δ) ∧
    (∀ v, IsSeam (-mc, -nc) (1 - Tf) v → ∀ k, ¬Deep (-mc, -nc) (1 - Tf) (sector v k).1 →
      Ccw (fun u => G (stripPt (mc, nc) z₀ u)) v k) ∧
    (∀ v, IsSeam (-mc, -nc) (1 - Tf) v → ∀ k, ¬Deep (-mc, -nc) (1 - Tf) (sector v k).1 →
      |chordAngle (fun u => G (stripPt (mc, nc) z₀ u)) (sector v k).1 (sector v k).2 -
        chordAngle (devX (expE mc nc ε) (ω * expE mc nc ε)) (sector v k).1 (sector v k).2| ≤
        13 * δ) := by
  have hℓ0 : 0 < ellOf mc nc := by linarith [Real.pi_pos]
  have hrs := cylRep_slab hℓ0 hG hΛ hs1 hs2 hδs
  have hrf := cylRep_slab hℓ0 hG hΛ hf1 hf2 hδf
  have hrf' : CylRep G Λ lam₀ (ellOf mc nc) ε δ
      (slab (thrHt (mc, nc) z₀ (-(1 - Tf))) (1 + √3 / 3)) := by
    rw [neg_sub]; exact hrf
  have near := seam_hyps_near hε hℓ hδ hrs
  have far := seam_hyps_far (T := 1 - Tf) hε hℓ hδ hrf'
  exact ⟨near.1, near.2, far.1, far.2⟩

/-! ## The two-sided deep region -/

/-- The proof's deep faces (centroid strictly between the seams): `T ≤ fH c F < Tf`. -/
def Deep2 (c : ℤ × ℤ) (T Tf : ℤ) (F : LatFace) : Prop := T ≤ fH c F ∧ fH c F < Tf

/-- On the star of a near seam vertex the one-sided deep faces are the two-sided ones, when the
thresholds are at least `2 offsBound c` apart. -/
theorem deep_iff_deep2_near {c : ℤ × ℤ} {T Tf : ℤ} (hT : T + 2 * offsBound c ≤ Tf)
    {v : ℤ × ℤ} (hv : IsSeam c T v) (k : Fin 6) :
    Deep c T (sector v k).1 ↔ Deep2 c T Tf (sector v k).1 := by
  obtain ⟨-, h2⟩ := Seam.band hv
  have h3 := (offs_bounds c k).2
  have e := fH_sector c v k
  unfold Deep Deep2
  constructor
  · intro h
    exact ⟨h, by omega⟩
  · exact fun h => h.1

/-- On the star of a far seam vertex (threshold `1 − Tf` for `−c`, as in `seam_lemma_far`) the
one-sided deep faces are the two-sided ones. -/
theorem deep_iff_deep2_far {c : ℤ × ℤ} {T Tf : ℤ} (hT : T + 2 * offsBound c ≤ Tf)
    {v : ℤ × ℤ} (hv : IsSeam (-c.1, -c.2) (1 - Tf) v) (k : Fin 6) :
    Deep (-c.1, -c.2) (1 - Tf) (sector v k).1 ↔ Deep2 c T Tf (sector v k).1 := by
  obtain ⟨-, h2⟩ := Seam.band hv
  rw [cH_neg, offsBound_neg] at h2
  have h3 := (offs_bounds c k).1
  have e := fH_sector c v k
  unfold Deep Deep2
  rw [fH_neg]
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  · intro h
    omega

/-! ## The proof's placement of the seams, and `hsmall` -/

theorem thrHt_sub (c : ℤ × ℤ) (z₀ : ℂ) (T T' : ℤ) :
    thrHt c z₀ T' - thrHt c z₀ T = √3 / 6 * ((T' : ℝ) - T) / ‖latPt c.1 c.2‖ := by
  unfold thrHt
  ring

theorem exists_int_window {a m y : ℝ} (ha : 0 < a) :
    ∃ T : ℤ, y ≤ (√3 / 6 * T - m) / a ∧ (√3 / 6 * T - m) / a < y + √3 / 6 / a := by
  have h3 : 0 < √3 / 6 := by positivity
  refine ⟨⌈(a * y + m) / (√3 / 6)⌉, ?_, ?_⟩
  · have h := Int.le_ceil ((a * y + m) / (√3 / 6))
    rw [div_le_iff₀ h3] at h
    rw [le_div_iff₀ ha]
    linarith
  · have h := Int.ceil_lt_add_one ((a * y + m) / (√3 / 6))
    have h' : (⌈(a * y + m) / (√3 / 6)⌉ : ℝ) - 1 < (a * y + m) / (√3 / 6) := by linarith
    rw [lt_div_iff₀ h3] at h'
    have e : (y + √3 / 6 / a) * a = y * a + √3 / 6 := by
      field_simp
    rw [div_lt_iff₀ ha, e]
    linarith

/-- Every height is within one step `√3/(6ℓ)` below a threshold height. -/
theorem exists_thrHt {c : ℤ × ℤ} (hc : latPt c.1 c.2 ≠ 0) (z₀ : ℂ) (y : ℝ) :
    ∃ T : ℤ, y ≤ thrHt c z₀ T ∧ thrHt c z₀ T < y + √3 / 6 / ‖latPt c.1 c.2‖ :=
  exists_int_window (norm_pos_iff.2 hc)

/-- One step of the threshold heights: `thrHt T − thrHt (T − 1) = √3/(6ℓ)`. -/
theorem thrHt_step (c : ℤ × ℤ) (z₀ : ℂ) (T : ℤ) :
    thrHt c z₀ T - thrHt c z₀ (T - 1) = √3 / 6 / ‖latPt c.1 c.2‖ := by
  rw [thrHt_sub]
  push_cast
  ring

/-- Threshold heights increase with the threshold. -/
theorem thrHt_le_thrHt (c : ℤ × ℤ) (z₀ : ℂ) {T T' : ℤ} (h : T ≤ T') :
    thrHt c z₀ T ≤ thrHt c z₀ T' := by
  have hd := thrHt_sub c z₀ T T'
  have h' : (0 : ℝ) ≤ (T' : ℝ) - T := by
    have : (T : ℝ) ≤ T' := by exact_mod_cast h
    linarith
  have : 0 ≤ √3 / 6 * ((T' : ℝ) - T) / ‖latPt c.1 c.2‖ :=
    div_nonneg (mul_nonneg (by positivity) h') (norm_nonneg _)
  linarith

/-- Threshold heights increase strictly with the threshold. -/
theorem thrHt_lt_thrHt {c : ℤ × ℤ} (hc : latPt c.1 c.2 ≠ 0) (z₀ : ℂ) {T T' : ℤ} (h : T < T') :
    thrHt c z₀ T < thrHt c z₀ T' := by
  have hd := thrHt_sub c z₀ T T'
  have h' : (0 : ℝ) < (T' : ℝ) - T := by
    have : (T : ℝ) < T' := by exact_mod_cast h
    linarith
  have : 0 < √3 / 6 * ((T' : ℝ) - T) / ‖latPt c.1 c.2‖ :=
    div_pos (mul_pos (by positivity) h') (norm_pos_iff.2 hc)
  linarith

/-- Every height lies in a step `[thrHt (T − 1), thrHt T)` of the threshold heights, closed below:
the threshold `T` is the least one whose height is strictly above `y`. -/
theorem exists_thrHt_gt {c : ℤ × ℤ} (hc : latPt c.1 c.2 ≠ 0) (z₀ : ℂ) (y : ℝ) :
    ∃ T : ℤ, thrHt c z₀ (T - 1) ≤ y ∧ y < thrHt c z₀ T := by
  obtain ⟨T₀, h1, h2⟩ := exists_thrHt hc z₀ y
  have hpos : 0 < √3 / 6 / ‖latPt c.1 c.2‖ := div_pos (by positivity) (norm_pos_iff.2 hc)
  rcases h1.lt_or_eq with h | h
  · exact ⟨T₀, by linarith [thrHt_step c z₀ T₀], h⟩
  · refine ⟨T₀ + 1, ?_, ?_⟩
    · rw [add_sub_cancel_right]; exact h.ge
    · have := thrHt_step c z₀ (T₀ + 1)
      rw [add_sub_cancel_right] at this
      linarith

/-- The strip height of the centroid of a face: the mean of the strip heights of its corners. -/
def centroidHt (c : ℤ × ℤ) (z₀ : ℂ) (F : LatFace) : ℝ :=
  ((stripPt c z₀ F.1).im + (stripPt c z₀ F.2.1).im + (stripPt c z₀ F.2.2).im) / 3

/-- The centroid of a face has the strip height of the threshold `fH c F`. -/
theorem centroidHt_eq {c : ℤ × ℤ} (hc : latPt c.1 c.2 ≠ 0) (z₀ : ℂ) (F : LatFace) :
    centroidHt c z₀ F = thrHt c z₀ (fH c F) := by
  have h1 := im_stripPt_sub_thrHt hc z₀ F.1 (fH c F)
  have h2 := im_stripPt_sub_thrHt hc z₀ F.2.1 (fH c F)
  have h3 := im_stripPt_sub_thrHt hc z₀ F.2.2 (fH c F)
  have hsum : √3 / 6 * (3 * (cH c F.1 : ℝ) - fH c F) / ‖latPt c.1 c.2‖ +
      √3 / 6 * (3 * (cH c F.2.1 : ℝ) - fH c F) / ‖latPt c.1 c.2‖ +
      √3 / 6 * (3 * (cH c F.2.2 : ℝ) - fH c F) / ‖latPt c.1 c.2‖ = 0 := by
    simp only [fH]
    push_cast
    ring
  unfold centroidHt
  linarith

/-- **The two-sided deep region is an open band of centroid heights.** When
`thrHt (T − 1) ≤ y_s < thrHt T` and `thrHt (Tf − 1) < y_f ≤ thrHt Tf`, a face is two-sided deep
exactly when the strip height of its centroid lies in `(y_s, y_f)`. -/
theorem deep2_iff_centroidHt {c : ℤ × ℤ} (hc : latPt c.1 c.2 ≠ 0) (z₀ : ℂ) {T Tf : ℤ} {ys yf : ℝ}
    (hs1 : thrHt c z₀ (T - 1) ≤ ys) (hs2 : ys < thrHt c z₀ T)
    (hf1 : thrHt c z₀ (Tf - 1) < yf) (hf2 : yf ≤ thrHt c z₀ Tf) (F : LatFace) :
    Deep2 c T Tf F ↔ ys < centroidHt c z₀ F ∧ centroidHt c z₀ F < yf := by
  rw [centroidHt_eq hc]
  unfold Deep2
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hs2.trans_le (thrHt_le_thrHt c z₀ h1),
      (thrHt_le_thrHt c z₀ (by omega : fH c F ≤ Tf - 1)).trans_lt hf1⟩
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra h
      have := thrHt_le_thrHt c z₀ (by omega : fH c F ≤ T - 1)
      linarith
    · by_contra h
      have := thrHt_le_thrHt c z₀ (not_lt.1 h)
      linarith

/-- The proof's seam height `ℓ(2 + log ℓ)`, in the coordinate of the strip to which (U5) is applied:
the proof puts the seams at `y_s = X = ℓ(6 + log ℓ)` and `y_f = H − X` on `C*`, and applies (U5) to
`C₀ = {4ℓ < y < H − 4ℓ}`. -/
def seamHt (ℓ : ℝ) : ℝ := ℓ * (2 + Real.log ℓ)

theorem exp_seamHt {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Real.exp (-2 * π * seamHt ℓ / ℓ) = Real.exp (-4 * π) * ℓ ^ (-2 * π) := by
  rw [Real.rpow_def_of_pos hℓ, ← Real.exp_add, seamHt]
  congr 1
  field_simp
  ring

theorem exp_pair_le {ℓ a u w : ℝ} (hℓ : 32 ≤ ℓ) (hu : a - 3 ≤ u) (hw : a + ℓ - 3 ≤ w) :
    Real.exp (-2 * π * u / ℓ) + Real.exp (-2 * π * w / ℓ) ≤ 3 * Real.exp (-2 * π * a / ℓ) := by
  have hπ := Real.pi_pos
  have hπ2 := Real.pi_lt_d2
  have hℓ0 : 0 < ℓ := by linarith
  have h1 : Real.exp (-2 * π * u / ℓ) ≤ Real.exp (-2 * π * a / ℓ) * Real.exp (6 * π / ℓ) := by
    rw [← Real.exp_add, ← add_div]
    apply Real.exp_le_exp.2
    rw [div_le_div_iff_of_pos_right hℓ0]
    nlinarith
  have h2 : Real.exp (-2 * π * w / ℓ) ≤
      Real.exp (-2 * π * a / ℓ) * Real.exp (6 * π / ℓ) * Real.exp (-2 * π) := by
    rw [← Real.exp_add, ← Real.exp_add, ← add_div]
    apply Real.exp_le_exp.2
    have e : (-2 * π * a + 6 * π) / ℓ + -2 * π = (-2 * π * a + 6 * π - 2 * π * ℓ) / ℓ := by
      field_simp
      ring
    rw [e, div_le_div_iff_of_pos_right hℓ0]
    nlinarith
  have h6 : Real.exp (6 * π / ℓ) ≤ 2 := by
    calc Real.exp (6 * π / ℓ) ≤ Real.exp (Real.log 2) := by
          apply Real.exp_le_exp.2
          rw [div_le_iff₀ hℓ0]
          nlinarith [Real.log_two_gt_d9]
      _ = 2 := Real.exp_log (by norm_num)
  have h7 : Real.exp (-2 * π) ≤ 1 / 2 := by
    calc Real.exp (-2 * π) ≤ Real.exp (-Real.log 2) := by
          apply Real.exp_le_exp.2
          linarith [Real.log_two_lt_d9, Real.pi_gt_three]
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hA := Real.exp_pos (-2 * π * a / ℓ)
  have hB := Real.exp_pos (6 * π / ℓ)
  have hC := Real.exp_pos (-2 * π)
  calc Real.exp (-2 * π * u / ℓ) + Real.exp (-2 * π * w / ℓ)
      ≤ Real.exp (-2 * π * a / ℓ) * Real.exp (6 * π / ℓ) +
          Real.exp (-2 * π * a / ℓ) * Real.exp (6 * π / ℓ) * Real.exp (-2 * π) := add_le_add h1 h2
    _ = Real.exp (-2 * π * a / ℓ) * (Real.exp (6 * π / ℓ) * (1 + Real.exp (-2 * π))) := by ring
    _ ≤ Real.exp (-2 * π * a / ℓ) * (2 * (1 + 1 / 2)) := by gcongr
    _ = 3 * Real.exp (-2 * π * a / ℓ) := by ring

/-- **The proof's seam bound** (§4 of the proof): at heights within `3` of `ℓ(2 + log ℓ)` or of
`H − ℓ(2 + log ℓ)`, when the part between them has height at least `ℓ`, `η ≤ 3e^{−4π}ℓ^{−2π}` once
`ℓ ≥ 32`. -/
theorem cylEta_seam {ℓ H y : ℝ} (hℓ : 32 ≤ ℓ) (hH : 2 * seamHt ℓ + ℓ ≤ H)
    (hy : |y - seamHt ℓ| ≤ 3 ∨ |y - (H - seamHt ℓ)| ≤ 3) :
    Cyl.cylEta ℓ H y ≤ 3 * Real.exp (-4 * π) * ℓ ^ (-2 * π) := by
  have hℓ0 : 0 < ℓ := by linarith
  rw [mul_assoc, ← exp_seamHt hℓ0]
  unfold Cyl.cylEta
  rcases hy with h | h
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    exact exp_pair_le hℓ (by linarith) (by linarith)
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    rw [add_comm]
    exact exp_pair_le hℓ (by linarith) (by linarith)

/-- (U5)'s bound `269 η` at the seams, `δ = 269 · 3e^{−4π}ℓ^{−2π}`; the seam lemmas get
`θ = 13δ`. -/
def seamDelta (ℓ : ℝ) : ℝ := 269 * (3 * Real.exp (-4 * π) * ℓ ^ (-2 * π))

theorem seamDelta_le {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : seamDelta ℓ ≤ 807 / ℓ ^ 6 := by
  have hℓ0 : 0 < ℓ := by linarith
  have h1 : Real.exp (-4 * π) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [Real.pi_pos])
  have h2 : ℓ ^ (-2 * π) ≤ ℓ ^ (-6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hℓ (by linarith [Real.pi_gt_three])
  have h3 : ℓ ^ (-6 : ℝ) = 1 / ℓ ^ 6 := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hℓ0.le, Real.rpow_natCast,
      one_div]
  have h2' : ℓ ^ (-2 * π) ≤ 1 / ℓ ^ 6 := h3 ▸ h2
  unfold seamDelta
  calc 269 * (3 * Real.exp (-4 * π) * ℓ ^ (-2 * π)) ≤ 269 * (3 * 1 * (1 / ℓ ^ 6)) := by gcongr
    _ = 807 / ℓ ^ 6 := by ring

/-- **`hsmall` for the seam lemmas** at `θ = 13 seamDelta ℓ`, once `ℓ ≥ 4644`. -/
theorem hsmall_seam {mc nc : ℤ} (hℓ : 4644 ≤ ellOf mc nc) :
    24 * ellOf mc nc * (13 * seamDelta (ellOf mc nc) + 160 / (3 * √3) * kappaOf mc nc ^ 2) <
      2 * π := by
  set ℓ := ellOf mc nc with hℓdef
  have hℓ0 : 0 < ℓ := by linarith
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_d4
  have hπ3 := Real.pi_gt_three
  have hs3 : (1732 / 1000 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs0 : 0 < √3 := by positivity
  have hθ : 24 * ℓ * (13 * seamDelta ℓ) ≤ 1 / 10000 := by
    have h1 := seamDelta_le (by linarith : (1 : ℝ) ≤ ℓ)
    have h5 : (4644 : ℝ) ^ 5 ≤ ℓ ^ 5 := by gcongr
    calc 24 * ℓ * (13 * seamDelta ℓ) ≤ 24 * ℓ * (13 * (807 / ℓ ^ 6)) := by gcongr
      _ = 251784 / ℓ ^ 5 := by field_simp; ring
      _ ≤ 251784 / 4644 ^ 5 := by gcongr
      _ ≤ 1 / 10000 := by norm_num
  have hκ : 24 * ℓ * (160 / (3 * √3) * kappaOf mc nc ^ 2) ≤ 2 * π - 1 / 2000 := by
    rw [kappaOf, ← hℓdef]
    have e : 24 * ℓ * (160 / (3 * √3) * (2 * π / ℓ) ^ 2) = 5120 * π ^ 2 / (√3 * ℓ) := by
      field_simp
      ring
    rw [e, div_le_iff₀ (by positivity)]
    have h1 : 5120 * π ^ 2 ≤ 5120 * 3.1416 * π := by nlinarith
    have h2 : (2 * π - 1 / 2000) * (1732 / 1000 * 4644) ≤ (2 * π - 1 / 2000) * (√3 * ℓ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hs3.le hℓ (by norm_num) hs0.le) (by linarith)
    linarith
  have e2 : 24 * ℓ * (13 * seamDelta ℓ + 160 / (3 * √3) * kappaOf mc nc ^ 2) =
      24 * ℓ * (13 * seamDelta ℓ) + 24 * ℓ * (160 / (3 * √3) * kappaOf mc nc ^ 2) := by ring
  rw [e2]
  linarith

/-- **The seams placed.** On a strip of height `H ≥ 2ℓ(2 + log ℓ) + ℓ` with `ℓ ≥ 32`, there are
thresholds `T` and `Tf`, more than `2 offsBound c` apart, with `thrHt (T − 1) ≤ y_s < thrHt T` and
`thrHt (Tf − 1) < y_f ≤ thrHt Tf` at the proof's seam heights `y_s = ℓ(2 + log ℓ)` and
`y_f = H − ℓ(2 + log ℓ)`: the height of `T` lies within one step above `y_s`, that of `Tf − 1` within
one step below `y_f`, and the two-sided deep faces are those whose centroid has strip height in
`(y_s, y_f)`. -/
theorem seam_placement {c : ℤ × ℤ} (hc : latPt c.1 c.2 ≠ 0) (hℓ : 32 ≤ ‖latPt c.1 c.2‖) (z₀ : ℂ)
    {H : ℝ} (hH : 2 * seamHt ‖latPt c.1 c.2‖ + ‖latPt c.1 c.2‖ ≤ H) :
    ∃ T Tf : ℤ, T + 2 * offsBound c < Tf ∧
      thrHt c z₀ (T - 1) ≤ seamHt ‖latPt c.1 c.2‖ ∧ seamHt ‖latPt c.1 c.2‖ < thrHt c z₀ T ∧
      thrHt c z₀ T < seamHt ‖latPt c.1 c.2‖ + 1 ∧
      H - seamHt ‖latPt c.1 c.2‖ - 1 ≤ thrHt c z₀ (Tf - 1) ∧
      thrHt c z₀ (Tf - 1) < H - seamHt ‖latPt c.1 c.2‖ ∧
      H - seamHt ‖latPt c.1 c.2‖ ≤ thrHt c z₀ Tf ∧
      ∀ F : LatFace, Deep2 c T Tf F ↔ seamHt ‖latPt c.1 c.2‖ < centroidHt c z₀ F ∧
        centroidHt c z₀ F < H - seamHt ‖latPt c.1 c.2‖ := by
  have hℓ0 : 0 < ‖latPt c.1 c.2‖ := by linarith
  have hs3 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hstep : √3 / 6 / ‖latPt c.1 c.2‖ < 1 := by
    rw [div_lt_one hℓ0]; linarith
  obtain ⟨T, hT1, hT2⟩ := exists_thrHt_gt hc z₀ (seamHt ‖latPt c.1 c.2‖)
  obtain ⟨Tf, hTf1, hTf2⟩ := exists_thrHt hc z₀ (H - seamHt ‖latPt c.1 c.2‖)
  have hsT := thrHt_step c z₀ T
  have hsTf := thrHt_step c z₀ Tf
  have hT3 : thrHt c z₀ T < seamHt ‖latPt c.1 c.2‖ + 1 := by linarith
  have hf1 : H - seamHt ‖latPt c.1 c.2‖ - 1 ≤ thrHt c z₀ (Tf - 1) := by linarith
  have hf2 : thrHt c z₀ (Tf - 1) < H - seamHt ‖latPt c.1 c.2‖ := by linarith
  refine ⟨T, Tf, ?_, hT1, hT2, hT3, hf1, hf2, hTf1, deep2_iff_centroidHt hc z₀ hT1 hT2 hf2 hTf1⟩
  have hd := thrHt_sub c z₀ T Tf
  have hob : (offsBound c : ℝ) ≤ 2 * ‖latPt c.1 c.2‖ := offsBound_le_two_ell c
  have h1 : ‖latPt c.1 c.2‖ - 1 ≤ √3 / 6 * ((Tf : ℝ) - T) / ‖latPt c.1 c.2‖ := by
    rw [← hd]; linarith
  rw [le_div_iff₀ hℓ0] at h1
  have hD : 0 ≤ (Tf : ℝ) - T := by
    rcases le_or_gt 0 ((Tf : ℝ) - T) with h | hneg
    · exact h
    · have : √3 / 6 * ((Tf : ℝ) - T) < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
      nlinarith
  have h5 : √3 / 6 * ((Tf : ℝ) - T) ≤ 1 / 3 * ((Tf : ℝ) - T) :=
    mul_le_mul_of_nonneg_right (by linarith) hD
  have h6 : 32 * ‖latPt c.1 c.2‖ ≤ ‖latPt c.1 c.2‖ * ‖latPt c.1 c.2‖ := by nlinarith
  have h7 : (T : ℝ) + 2 * offsBound c < Tf := by nlinarith
  exact_mod_cast h7

/-- **The seam hypotheses on a strip carrying (U5), placed as in the proof.** If `G` has the
conclusions of `long_cylinder` on the strip of height `H ≥ 2ℓ(2 + log ℓ) + ℓ`, with period
`ℓ = ellOf mc nc ≥ 4644`, then for thresholds `T`, `Tf` placed by `seam_placement`, `G` read in the strip
coordinate satisfies `hZccw` and `hZang` of `seam_lemma` (threshold `T`) and of `seam_lemma_far`
(threshold `1 − Tf`) with `θ = 13 · seamDelta ℓ`; the two-sided deep faces are those whose centroid has
strip height in `(y_s, y_f)`, and on both seams' stars they are the one-sided deep faces; and `hsmall`
holds. -/
theorem seam_hyps_strip {G Λ : ℂ → ℂ} {lam₀ z₀ : ℂ} {mc nc ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hℓ : 4644 ≤ ellOf mc nc) {H : ℝ}
    (hG : ∀ z ∈ Cyl.strip H, deriv G z = cexp (lam₀ + 2 * π * I * ε * z / ellOf mc nc + Λ z))
    (hΛ : ∀ z : ℂ, ellOf mc nc ≤ z.im → z.im ≤ H - ellOf mc nc →
      ‖Λ z‖ + ellOf mc nc * ‖deriv Λ z‖ ≤ 269 * Cyl.cylEta (ellOf mc nc) H z.im)
    (hH : 2 * seamHt (ellOf mc nc) + ellOf mc nc ≤ H) :
    ∃ T Tf : ℤ, T + 2 * offsBound (mc, nc) < Tf ∧
      thrHt (mc, nc) z₀ (T - 1) ≤ seamHt (ellOf mc nc) ∧ seamHt (ellOf mc nc) < thrHt (mc, nc) z₀ T ∧
      thrHt (mc, nc) z₀ T < seamHt (ellOf mc nc) + 1 ∧
      H - seamHt (ellOf mc nc) - 1 ≤ thrHt (mc, nc) z₀ (Tf - 1) ∧
      thrHt (mc, nc) z₀ (Tf - 1) < H - seamHt (ellOf mc nc) ∧
      H - seamHt (ellOf mc nc) ≤ thrHt (mc, nc) z₀ Tf ∧
      (∀ F : LatFace, Deep2 (mc, nc) T Tf F ↔ seamHt (ellOf mc nc) < centroidHt (mc, nc) z₀ F ∧
        centroidHt (mc, nc) z₀ F < H - seamHt (ellOf mc nc)) ∧
      (∀ v, IsSeam (mc, nc) T v → ∀ k, ¬Deep (mc, nc) T (sector v k).1 →
        Ccw (fun u => G (stripPt (mc, nc) z₀ u)) v k) ∧
      (∀ v, IsSeam (mc, nc) T v → ∀ k, ¬Deep (mc, nc) T (sector v k).1 →
        |chordAngle (fun u => G (stripPt (mc, nc) z₀ u)) (sector v k).1 (sector v k).2 -
          chordAngle (devX (expE mc nc ε) (ω * expE mc nc ε)) (sector v k).1 (sector v k).2| ≤
          13 * seamDelta (ellOf mc nc)) ∧
      (∀ v, IsSeam (-mc, -nc) (1 - Tf) v → ∀ k, ¬Deep (-mc, -nc) (1 - Tf) (sector v k).1 →
        Ccw (fun u => G (stripPt (mc, nc) z₀ u)) v k) ∧
      (∀ v, IsSeam (-mc, -nc) (1 - Tf) v → ∀ k, ¬Deep (-mc, -nc) (1 - Tf) (sector v k).1 →
        |chordAngle (fun u => G (stripPt (mc, nc) z₀ u)) (sector v k).1 (sector v k).2 -
          chordAngle (devX (expE mc nc ε) (ω * expE mc nc ε)) (sector v k).1 (sector v k).2| ≤
          13 * seamDelta (ellOf mc nc)) ∧
      (∀ v, IsSeam (mc, nc) T v → ∀ k,
        (Deep (mc, nc) T (sector v k).1 ↔ Deep2 (mc, nc) T Tf (sector v k).1)) ∧
      (∀ v, IsSeam (-mc, -nc) (1 - Tf) v → ∀ k,
        (Deep (-mc, -nc) (1 - Tf) (sector v k).1 ↔ Deep2 (mc, nc) T Tf (sector v k).1)) ∧
      24 * ellOf mc nc * (13 * seamDelta (ellOf mc nc) + 160 / (3 * √3) * kappaOf mc nc ^ 2) <
        2 * π := by
  have hπ := Real.pi_pos
  have hℓ32 : 32 * π ≤ ellOf mc nc := by linarith [Real.pi_lt_d2]
  have hℓ0 : 0 < ellOf mc nc := by linarith
  have hc : latPt mc nc ≠ 0 := latPt_ne_zero_of_ell hℓ0
  have hlog : 0 ≤ Real.log (ellOf mc nc) := Real.log_nonneg (by linarith)
  have ha : 2 * ellOf mc nc ≤ seamHt (ellOf mc nc) := by unfold seamHt; nlinarith
  have hs3 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  obtain ⟨T, Tf, hTT, h0, h1, h2, h3, h4, h5, hD⟩ :=
    seam_placement (c := (mc, nc)) hc (show (32 : ℝ) ≤ ellOf mc nc by linarith) z₀ hH
  replace h0 : thrHt (mc, nc) z₀ (T - 1) ≤ seamHt (ellOf mc nc) := h0
  replace h1 : seamHt (ellOf mc nc) < thrHt (mc, nc) z₀ T := h1
  replace h2 : thrHt (mc, nc) z₀ T < seamHt (ellOf mc nc) + 1 := h2
  replace h3 : H - seamHt (ellOf mc nc) - 1 ≤ thrHt (mc, nc) z₀ (Tf - 1) := h3
  replace h4 : thrHt (mc, nc) z₀ (Tf - 1) < H - seamHt (ellOf mc nc) := h4
  replace h5 : H - seamHt (ellOf mc nc) ≤ thrHt (mc, nc) z₀ Tf := h5
  replace hD : ∀ F : LatFace, Deep2 (mc, nc) T Tf F ↔ seamHt (ellOf mc nc) < centroidHt (mc, nc) z₀ F ∧
      centroidHt (mc, nc) z₀ F < H - seamHt (ellOf mc nc) := hD
  have hδs : ∀ y, |y - thrHt (mc, nc) z₀ T| ≤ 1 + √3 / 3 →
      269 * Cyl.cylEta (ellOf mc nc) H y ≤ seamDelta (ellOf mc nc) := by
    intro y hy
    have hy' : |y - seamHt (ellOf mc nc)| ≤ 3 := by
      obtain ⟨hy1, hy2⟩ := abs_le.1 hy
      rw [abs_le]; constructor <;> linarith
    have := cylEta_seam (show (32 : ℝ) ≤ ellOf mc nc by linarith) hH (Or.inl hy')
    unfold seamDelta; linarith
  have hδf : ∀ y, |y - thrHt (mc, nc) z₀ (Tf - 1)| ≤ 1 + √3 / 3 →
      269 * Cyl.cylEta (ellOf mc nc) H y ≤ seamDelta (ellOf mc nc) := by
    intro y hy
    have hy' : |y - (H - seamHt (ellOf mc nc))| ≤ 3 := by
      obtain ⟨hy1, hy2⟩ := abs_le.1 hy
      rw [abs_le]; constructor <;> linarith
    have := cylEta_seam (show (32 : ℝ) ≤ ellOf mc nc by linarith) hH (Or.inr hy')
    unfold seamDelta; linarith
  have hδ : seamDelta (ellOf mc nc) ≤ 1 / 20 := by
    have h5 : (32 : ℝ) ^ 6 ≤ ellOf mc nc ^ 6 := by gcongr; linarith
    calc seamDelta (ellOf mc nc) ≤ 807 / ellOf mc nc ^ 6 := seamDelta_le (by linarith)
      _ ≤ 807 / 32 ^ 6 := by gcongr
      _ ≤ 1 / 20 := by norm_num
  obtain ⟨hn1, hn2, hf1, hf2⟩ := seam_hyps_slabs (T := T) (Tf := Tf) hε hℓ32 hG hΛ
    (by linarith) (by linarith) (by linarith) (by linarith) hδs hδf hδ
  exact ⟨T, Tf, hTT, h0, h1, h2, h3, h4, h5, hD, hn1, hn2, hf1, hf2,
    fun v hv k => deep_iff_deep2_near hTT.le hv k, fun v hv k => deep_iff_deep2_far hTT.le hv k,
    hsmall_seam hℓ⟩

/-! ## The band of a long cylinder -/

variable {N : Net} {x₀ : Fin N.V} {k₀ : ℕ}

/-- The lattice model of the band: the uniformizer at the point of the band chart over `latZ v`. -/
def latModel (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (x₀ : Fin N.V) (k₀ : ℕ) (c v : ℤ × ℤ) :
    ℂ :=
  f (latChart hN (bandLabel N x₀ k₀ c) (latZ v))

theorem latModel_eq_stripPt (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) {c : ℤ × ℤ}
    (hc : latPt c.1 c.2 ≠ 0) (z₀ : ℂ) (v : ℤ × ℤ) :
    latModel hN f x₀ k₀ c v =
      f (latChart hN (bandLabel N x₀ k₀ c) (z₀ + latZ c / ‖latZ c‖ * stripPt c z₀ v)) := by
  unfold latModel
  rw [show z₀ + latZ c / ‖latZ c‖ * stripPt c z₀ v = latZ v from stripPt_spec hc z₀ v]

theorem latModel_add (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) {c : ℤ × ℤ} (hc : 0 < ‖latZ c‖)
    (v : ℤ × ℤ) : latModel hN f x₀ k₀ c (v + c) = latModel hN f x₀ k₀ c v := by
  unfold latModel
  rw [latZ_add, latChart_add_latZ hN (bandLabel_add hc)]

/-- **The seam hypotheses of both seam lemmas on the band of a long cylinder.** Under the hypotheses
of `strip_latChart_cylinder_band` with `ℓ = |c| ≥ 4644` and strip height `H ≥ 2ℓ(2 + log ℓ) + ℓ` (the
proof's long `C*`, `m > 13 + 2 log ℓ`, gives `C₀` the height `H − 8ℓ > (5 + 2 log ℓ)ℓ`): for the winding
`ε` of (U5) the lattice model is `c`-periodic, and for thresholds `T`, `Tf` placed as in the proof it
satisfies `hZccw` and `hZang` of `seam_lemma` (threshold `T`) and of `seam_lemma_far` (threshold
`1 − Tf`) with `θ = 13 · seamDelta ℓ`; the two-sided deep faces are those whose centroid has strip
height in `(y_s, y_f)`, and on both seams' stars they are the one-sided deep faces; and `hsmall`
holds. -/
theorem seam_hyps_placed {hP : N.IsPrimeSixNet} {h₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6) {c : ℤ × ℤ} (hℓ : 4644 ≤ ‖latZ c‖) (hcR : ‖latZ c‖ + 1 ≤ R)
    (hclose : devLabel N x₀ k₀ c = x₀ ∧ devLabel N x₀ k₀ (c + ustep 0) = N.lv x₀ k₀) {Y : ℝ}
    (hband : (‖latZ c‖ / 2 + 1) ^ 2 + Y ^ 2 ≤ (R - 1) ^ 2)
    (hembc : ∀ u₁ u₂ : ℤ × ℤ, ‖latZ u₁‖ < R → ‖latZ u₂‖ < R →
      devLabel N x₀ k₀ u₁ = devLabel N x₀ k₀ u₂ → ∃ n : ℤ, u₁ - u₂ = n • c)
    (hpole : ∀ u : ℤ × ℤ, ‖latZ u‖ < R → |bandY c (latZ u)| < Y → devLabel N x₀ k₀ u ≠ h₀)
    {z₀ : ℂ} {H : ℝ} (hz₀ : -Y + 1 + √3 / 3 ≤ bandY c z₀)
    (hz₀H : bandY c z₀ + H + 1 + √3 / 3 ≤ Y) (hH : 2 * seamHt ‖latZ c‖ + ‖latZ c‖ ≤ H) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∀ v, latModel hP.1 f x₀ k₀ c (v + c) = latModel hP.1 f x₀ k₀ c v) ∧
      ∃ T Tf : ℤ, T + 2 * offsBound c < Tf ∧
      thrHt c z₀ (T - 1) ≤ seamHt ‖latZ c‖ ∧ seamHt ‖latZ c‖ < thrHt c z₀ T ∧
      thrHt c z₀ T < seamHt ‖latZ c‖ + 1 ∧
      H - seamHt ‖latZ c‖ - 1 ≤ thrHt c z₀ (Tf - 1) ∧ thrHt c z₀ (Tf - 1) < H - seamHt ‖latZ c‖ ∧
      H - seamHt ‖latZ c‖ ≤ thrHt c z₀ Tf ∧
      (∀ F : LatFace, Deep2 c T Tf F ↔ seamHt ‖latZ c‖ < centroidHt c z₀ F ∧
        centroidHt c z₀ F < H - seamHt ‖latZ c‖) ∧
      (∀ v, IsSeam c T v → ∀ k, ¬Deep c T (sector v k).1 → Ccw (latModel hP.1 f x₀ k₀ c) v k) ∧
      (∀ v, IsSeam c T v → ∀ k, ¬Deep c T (sector v k).1 →
        |chordAngle (latModel hP.1 f x₀ k₀ c) (sector v k).1 (sector v k).2 -
          chordAngle (devX (expE c.1 c.2 ε) (ω * expE c.1 c.2 ε)) (sector v k).1 (sector v k).2| ≤
          13 * seamDelta ‖latZ c‖) ∧
      (∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → ∀ k, ¬Deep (-c.1, -c.2) (1 - Tf) (sector v k).1 →
        Ccw (latModel hP.1 f x₀ k₀ c) v k) ∧
      (∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → ∀ k, ¬Deep (-c.1, -c.2) (1 - Tf) (sector v k).1 →
        |chordAngle (latModel hP.1 f x₀ k₀ c) (sector v k).1 (sector v k).2 -
          chordAngle (devX (expE c.1 c.2 ε) (ω * expE c.1 c.2 ε)) (sector v k).1 (sector v k).2| ≤
          13 * seamDelta ‖latZ c‖) ∧
      (∀ v, IsSeam c T v → ∀ k, (Deep c T (sector v k).1 ↔ Deep2 c T Tf (sector v k).1)) ∧
      (∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → ∀ k,
        (Deep (-c.1, -c.2) (1 - Tf) (sector v k).1 ↔ Deep2 c T Tf (sector v k).1)) ∧
      24 * ellOf c.1 c.2 * (13 * seamDelta ‖latZ c‖ + 160 / (3 * √3) * kappaOf c.1 c.2 ^ 2) <
        2 * π := by
  have hπ := Real.pi_pos
  have hc2 : 2 < ‖latZ c‖ := by linarith
  have hℓ0 : 0 < ‖latZ c‖ := by linarith
  have hc : latPt c.1 c.2 ≠ 0 := norm_pos_iff.1 hℓ0
  have hlog : 0 ≤ Real.log ‖latZ c‖ := Real.log_nonneg (by linarith)
  have ha : 2 * ‖latZ c‖ ≤ seamHt ‖latZ c‖ := by unfold seamHt; nlinarith
  obtain ⟨ε, hε, lam₀, Λ, -, hd, hb⟩ :=
    strip_latChart_cylinder_band hU h6 hcone hc2 hcR hclose hband hembc hpole hz₀ hz₀H
      (by linarith)
  have hmod : latModel hP.1 f x₀ k₀ c = fun u =>
      (fun z => f (latChart hP.1 (bandLabel N x₀ k₀ c) (z₀ + latZ c / ‖latZ c‖ * z)))
        (stripPt c z₀ u) :=
    funext fun v => latModel_eq_stripPt hP.1 f hc z₀ v
  refine ⟨ε, hε, latModel_add hP.1 f hℓ0, ?_⟩
  rw [hmod]
  exact seam_hyps_strip (mc := c.1) (nc := c.2) (z₀ := z₀) hε hℓ hd hb hH

end

end FixedSep.SeamBand
