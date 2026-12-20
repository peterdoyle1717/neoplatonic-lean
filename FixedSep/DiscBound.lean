import FixedSep.LatDev

/-!
# The Möbius multiplier and the disc bounds through lattice charts (C4c part 3c)

**The multiplier.** In the regular coordinate `u₀ = z^p/p` at a cone point (`p = 6/d ≥ 1`), a flat
distance `r` is `‖u₀‖ = r^p/p`, and a cone chart of flat radius `ρ` is the disc `‖u₀‖ < ρ^p/p`. When
`40 r ≤ ρ`, the pole of the osculating Möbius germ is excluded at flat distance `r`
(`‖βu₀‖ ≤ 2(r/ρ)^p ≤ 1/20`) and the comparisons of (U3) hold with `(‖u₀‖/r_u)²` replaced by
`((r/ρ)^p)²` (`mobius_collar`). The fixed-base's matching annulus is taken to be `R ≤ r ≤ 4R`, so the
multiplier of germcyl fix 1 is `c = 4`; for `s ≥ 328050` (`R = √(s/50) ≥ 81`) and a cone chart of
flat radius at least `2K − 162`, the collar holds at every flat distance `r ≤ 4R`
(`mobius_matching`). `disc_thresholds` and `cyl_thresholds` collect the other thresholds at this `s`.

**The disc bounds** of (U1), (U2) and (U4), recomputed for the losses of the lattice chart of an
embedded cone-free flat disc of radius `R` (part 2a: chart radius `ρ` with `ρ + 1 + √3/3 ≤ R`).
(U1) holds through the pole (`abs_chordQ_latChart_le`): followed by `z ↦ 1/(z − f(o))` for a cone
point `o`, which the disc omits, the uniformizer is holomorphic and injective on the whole chart disc
(`differentiableOn_invSub`, `injOn_invSub`), and the chord discrepancy is unchanged
(`chordQ_inv_sub`). On edges, `abs_surfQ_le` and `abs_qOut_sub_le` state (U1) and (U2) for the
intrinsic `surfQ` and `qOut`; `hub_bounds_of_disc` is (U4) on the disc about the pole.
-/

set_option autoImplicit false

namespace FixedSep.DiscBound

noncomputable section

open FixedSep Net Complex Metric Set Filter Topology Seam LatChart LatDev
open scoped Real

/-! ## The Möbius collar and the multiplier `c = 4` -/

/-- **The Möbius collar.** Let `Z` be differentiable and injective on the disc `‖u‖ < ρ^p/p` of a
cone chart of flat radius `ρ`, in a regular coordinate in which flat distance `r` is `‖u‖ = r^p/p`,
`p ≥ 1`. If `40 r ≤ ρ` and `‖u‖ ≤ r^p/p`, the pole of the osculating Möbius germ is excluded
(`‖βu‖ ≤ 2(r/ρ)^p` and `(r/ρ)^p ≤ 1/40`), and the Möbius comparison and the remainders of (U3) hold
with `(‖u‖/r_u)²` replaced by `((r/ρ)^p)²`. -/
theorem mobius_collar {Z : ℂ → ℂ} {x u : ℂ} {p ρ r : ℝ} (hp : 1 ≤ p) (hρ : 0 < ρ)
    (hZ : DifferentiableOn ℂ Z (ball x (ρ ^ p / p))) (hinj : InjOn Z (ball x (ρ ^ p / p)))
    (hr : 0 ≤ r) (hrρ : 40 * r ≤ ρ) (hu : ‖u‖ ≤ r ^ p / p) :
    ‖Germ.germCoeff Z x * u‖ ≤ 2 * (r / ρ) ^ p ∧ (r / ρ) ^ p ≤ 1 / 40 ∧
      |Real.log ‖deriv Z (x + u)‖ - Real.log ‖deriv Z x / (1 - Germ.germCoeff Z x * u) ^ 2‖| ≤
        536 * ((r / ρ) ^ p) ^ 2 ∧
      ‖Z (x + u) - Z x - deriv Z x * u * (1 + Germ.germCoeff Z x * u)‖ ≤
        227 * ‖deriv Z x‖ * ‖u‖ * ((r / ρ) ^ p) ^ 2 ∧
      ‖deriv Z (x + u) - deriv Z x * (1 + 2 * Germ.germCoeff Z x * u)‖ ≤
        231 * ‖deriv Z x‖ * ((r / ρ) ^ p) ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hρp : 0 < ρ ^ p := Real.rpow_pos_of_pos hρ p
  have hru : 0 < ρ ^ p / p := div_pos hρp hp0
  have hq : ‖u‖ / (ρ ^ p / p) ≤ (r / ρ) ^ p := by
    rw [Real.div_rpow hr hρ.le, div_le_div_iff₀ hru hρp]
    calc ‖u‖ * ρ ^ p ≤ r ^ p / p * ρ ^ p := mul_le_mul_of_nonneg_right hu hρp.le
      _ = r ^ p * (ρ ^ p / p) := by ring
  have hrρ1 : r / ρ ≤ 1 / 40 := by
    rw [div_le_div_iff₀ hρ (by norm_num)]
    linarith
  have hs0 : 0 ≤ r / ρ := div_nonneg hr hρ.le
  have hs1 : (r / ρ) ^ p ≤ 1 / 40 :=
    (Real.rpow_le_self_of_le_one hs0 (by linarith) hp).trans hrρ1
  have hq0 : 0 ≤ ‖u‖ / (ρ ^ p / p) := div_nonneg (norm_nonneg _) hru.le
  have hu40 : ‖u‖ ≤ ρ ^ p / p / 40 := by
    have h := hq.trans hs1
    rw [div_le_iff₀ hru] at h
    linarith
  have hu2 : ‖u‖ ≤ ρ ^ p / p / 2 := by linarith
  have hsq : (‖u‖ / (ρ ^ p / p)) ^ 2 ≤ ((r / ρ) ^ p) ^ 2 := pow_le_pow_left₀ hq0 hq 2
  have hβ := Germ.norm_germCoeff_le hru hZ hinj
  refine ⟨?_, hs1, ?_, ?_, ?_⟩
  · rw [norm_mul]
    calc ‖Germ.germCoeff Z x‖ * ‖u‖ ≤ 2 / (ρ ^ p / p) * ‖u‖ :=
          mul_le_mul_of_nonneg_right hβ (norm_nonneg _)
      _ = 2 * (‖u‖ / (ρ ^ p / p)) := by ring
      _ ≤ 2 * (r / ρ) ^ p := by linarith
  · exact (Germ.abs_log_norm_deriv_sub_mobius_le hru hZ hinj hu40).trans (by linarith)
  · exact (Germ.germ_rem_le hru hZ hinj hu2).trans
      (mul_le_mul_of_nonneg_left hsq (by positivity))
  · exact (Germ.germ_deriv_rem_le hru hZ hinj hu2).trans
      (mul_le_mul_of_nonneg_left hsq (by positivity))

theorem sqrt_three_lt_two : √3 < 2 := by
  rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **The thresholds at `s ≥ 328050`**, with `K = s/50` and `R = √K` (the proof's §3): `R ≥ 81`;
`160R + 162 ≤ 2K`, so that `40 · 4R ≤ 2K − 162` (the Möbius collar at `r ≤ 4R` in a cone chart of
flat radius at least `2K − 162`); `R ≥ 12` (the proof's §5); `17 + √3/3 ≤ 2R/3` (chart radius `16`
for (U1) from a flat disc of radius `2R/3`); and `K ≤ 2K − 1 − √3/3` (the hub chart radius from the
flat disc of radius `2K`). -/
theorem disc_thresholds {s : ℝ} (hs : 328050 ≤ s) :
    81 ≤ √(s / 50) ∧ 160 * √(s / 50) + 162 ≤ 2 * (s / 50) ∧ 12 ≤ √(s / 50) ∧
      17 + √3 / 3 ≤ 2 * √(s / 50) / 3 ∧ s / 50 ≤ 2 * (s / 50) - 1 - √3 / 3 := by
  have hR : 81 ≤ √(s / 50) := by
    rw [show (81 : ℝ) = √(81 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hRR : √(s / 50) ^ 2 = s / 50 := Real.sq_sqrt (by linarith)
  have h3 := sqrt_three_lt_two
  refine ⟨hR, ?_, by linarith, by linarith, by linarith⟩
  nlinarith [mul_nonneg (sub_nonneg.2 hR) (by linarith : (0 : ℝ) ≤ √(s / 50) + 1)]

/-- **The cylinder thresholds**: with `ℓ ≥ s/12.5` (Lemma A of the `√V` note, the proof's §2) and
`s ≥ 328050`, `ℓ ≥ 4644` (the seams' `hsmall`, part 3b) and `17 + √3/3 ≤ ℓ/2` (chart radius `16` for
(U1) from a flat disc of radius `ℓ/2`). -/
theorem cyl_thresholds {s ℓ : ℝ} (hs : 328050 ≤ s) (hℓ : 2 * s / 25 ≤ ℓ) :
    4644 ≤ ℓ ∧ 17 + √3 / 3 ≤ ℓ / 2 := by
  have h3 := sqrt_three_lt_two
  constructor <;> linarith

/-- **The multiplier `c = 4`** (germcyl fix 1): for `s ≥ 328050`, `K = s/50` and `R = √K`, in a cone
chart of flat radius `ρ ≥ 2K − 162`, the Möbius collar holds at every flat distance `r ≤ 4R`. -/
theorem mobius_matching {Z : ℂ → ℂ} {x u : ℂ} {p ρ r s : ℝ} (hp : 1 ≤ p) (hs : 328050 ≤ s)
    (hρ : 2 * (s / 50) - 162 ≤ ρ)
    (hZ : DifferentiableOn ℂ Z (ball x (ρ ^ p / p))) (hinj : InjOn Z (ball x (ρ ^ p / p)))
    (hr : 0 ≤ r) (hr4 : r ≤ 4 * √(s / 50)) (hu : ‖u‖ ≤ r ^ p / p) :
    ‖Germ.germCoeff Z x * u‖ ≤ 2 * (r / ρ) ^ p ∧ (r / ρ) ^ p ≤ 1 / 40 ∧
      |Real.log ‖deriv Z (x + u)‖ - Real.log ‖deriv Z x / (1 - Germ.germCoeff Z x * u) ^ 2‖| ≤
        536 * ((r / ρ) ^ p) ^ 2 ∧
      ‖Z (x + u) - Z x - deriv Z x * u * (1 + Germ.germCoeff Z x * u)‖ ≤
        227 * ‖deriv Z x‖ * ‖u‖ * ((r / ρ) ^ p) ^ 2 ∧
      ‖deriv Z (x + u) - deriv Z x * (1 + 2 * Germ.germCoeff Z x * u)‖ ≤
        231 * ‖deriv Z x‖ * ((r / ρ) ^ p) ^ 2 := by
  obtain ⟨hR, h160, -⟩ := disc_thresholds hs
  exact mobius_collar hp (by linarith) hZ hinj hr (by linarith) hu

/-! ## The chord discrepancy and its Möbius invariance -/

/-- The chord discrepancy of `Z` from `x` to `y`, the quantity of `abs_chord_le`:
`log ‖Z y − Z x‖ − log ‖y − x‖ − (log ‖Z′ x‖ + log ‖Z′ y‖)/2`. -/
def chordQ (Z : ℂ → ℂ) (x y : ℂ) : ℝ :=
  Real.log ‖Z y - Z x‖ - Real.log ‖y - x‖ - (Real.log ‖deriv Z x‖ + Real.log ‖deriv Z y‖) / 2

/-- `log ‖W′‖ = log ‖F′‖ − 2 log ‖F − c‖` where `W = (F − c)⁻¹` near the point. -/
theorem log_norm_deriv_inv_sub {F W : ℂ → ℂ} {a c : ℂ}
    (hW : W =ᶠ[𝓝 a] fun w => (F w - c)⁻¹) (hF : DifferentiableAt ℂ F a) (hc : F a ≠ c)
    (hd : deriv W a ≠ 0) :
    deriv F a ≠ 0 ∧
      Real.log ‖deriv W a‖ = Real.log ‖deriv F a‖ - 2 * Real.log ‖F a - c‖ := by
  have hc' : F a - c ≠ 0 := sub_ne_zero.2 hc
  have hD : HasDerivAt (fun w => (F w - c)⁻¹) (-deriv F a / (F a - c) ^ 2) a :=
    (hF.hasDerivAt.sub_const c).inv hc'
  have e : deriv W a = -deriv F a / (F a - c) ^ 2 := by rw [hW.deriv_eq, hD.deriv]
  have hFd : deriv F a ≠ 0 := by
    intro h0
    apply hd
    rw [e, h0, neg_zero, zero_div]
  refine ⟨hFd, ?_⟩
  rw [e, norm_div, norm_neg, norm_pow, Real.log_div (norm_ne_zero_iff.2 hFd)
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hc')), Real.log_pow]
  push_cast
  ring

/-- **Möbius invariance**: where `W = (F − c)⁻¹` near both ends of a chord whose ends `F` separates
and does not send to `c`, the chord discrepancies of `W` and `F` agree. -/
theorem chordQ_inv_sub {F W : ℂ → ℂ} {a b c : ℂ}
    (hWa : W =ᶠ[𝓝 a] fun w => (F w - c)⁻¹) (hWb : W =ᶠ[𝓝 b] fun w => (F w - c)⁻¹)
    (hFa : DifferentiableAt ℂ F a) (hFb : DifferentiableAt ℂ F b) (hca : F a ≠ c) (hcb : F b ≠ c)
    (hab : F a ≠ F b) (hda : deriv W a ≠ 0) (hdb : deriv W b ≠ 0) :
    chordQ W a b = chordQ F a b := by
  obtain ⟨-, ea⟩ := log_norm_deriv_inv_sub hWa hFa hca hda
  obtain ⟨-, eb⟩ := log_norm_deriv_inv_sub hWb hFb hcb hdb
  have ha' : F a - c ≠ 0 := sub_ne_zero.2 hca
  have hb' : F b - c ≠ 0 := sub_ne_zero.2 hcb
  have hab' : F a - F b ≠ 0 := sub_ne_zero.2 hab
  have eW : W b - W a = (F a - F b) / ((F b - c) * (F a - c)) := by
    rw [hWa.eq_of_nhds, hWb.eq_of_nhds, inv_sub_inv hb' ha']
    congr 1
    ring
  have el : Real.log ‖W b - W a‖ =
      Real.log ‖F a - F b‖ - Real.log ‖F b - c‖ - Real.log ‖F a - c‖ := by
    rw [eW, norm_div, norm_mul, Real.log_div (norm_ne_zero_iff.2 hab')
      (mul_ne_zero (norm_ne_zero_iff.2 hb') (norm_ne_zero_iff.2 ha')),
      Real.log_mul (norm_ne_zero_iff.2 hb') (norm_ne_zero_iff.2 ha')]
    ring
  unfold chordQ
  rw [el, ea, eb, norm_sub_rev (F a) (F b)]
  ring

/-! ## Lattice discs: the first ring, a cone point, the pole -/

variable {N : Net} {x₀ : Fin N.V} {k₀ : ℕ}

/-- A lattice point `v` with `‖v‖ + 1 < R` is interior to the faces of the disc of radius `R`. -/
theorem mem_latInt_discFaces {R : ℝ} {v : ℤ × ℤ} (hv : ‖latZ v‖ + 1 < R) :
    v ∈ latInt (discFaces R) :=
  fun j => ⟨isLatFace_sector v j, fun i => by linarith [norm_corner_sector_le v j i]⟩

theorem vtxPt_injective (hN : N.ClosedOriented) : Function.Injective (N.vtxPt hN) := by
  intro a b e
  by_contra hab
  have e' := congrArg (fun p : N.FlatPt => p.pt a) e
  have h1 : (N.vtxPt hN a).pt a = (√2)⁻¹ := by
    change N.vtx a a = (√2)⁻¹
    simp [vtx]
  have h2 : (N.vtxPt hN b).pt a = 0 := by
    change N.vtx b a = 0
    simp [vtx, hab]
  dsimp only at e'
  rw [h1, h2] at e'
  exact (inv_ne_zero (by positivity : (√2 : ℝ) ≠ 0)) e'

/-- The unit steps are labelled by the link of the centre: `devLabel (ustep j)` is its link vertex
`k₀ + j`. -/
theorem devLabel_ustep (j : Fin 6) : devLabel N x₀ k₀ (ustep j) = N.lv x₀ (k₀ + j) := by
  have e : ustep j = secPt j 1 0 := by simp [secPt]
  rw [e, devLabel_secPt_pos j le_rfl 0, devQuad_zero_right]
  rfl

theorem lv_mod_six (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) (n : ℕ) :
    N.lv x₀ n = N.lv x₀ (n % 6) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 6 with hn | hn
    · rw [Nat.mod_eq_of_lt hn]
    · have e := lv_deg_add h.1 (h.2.1 x₀) (n - 6)
      rw [h6, show 6 + (n - 6) = n by omega] at e
      rw [e, ih (n - 6) (by omega), ← Nat.mod_eq_sub_mod hn]

/-- **Every edge at a degree-six centre is a unit lattice step** of its developed labelling. -/
theorem exists_ustep_of_mem (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {y z : Fin N.V}
    (hyz : (y, z) ∈ N.linkArcs x₀) : ∃ j : Fin 6, devLabel N x₀ k₀ (ustep j) = y := by
  obtain ⟨k, -, hk, -⟩ := exists_lv_of_mem h.1 (h.2.1 x₀) hyz
  refine ⟨⟨(k + 6 - k₀ % 6) % 6, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
  rw [devLabel_ustep, lv_mod_six h h6, ← hk, lv_mod_six h h6 k]
  congr 1
  dsimp only
  omega

/-- A prime 6-net has a cone point: `∑ (6 − deg) = 12`. -/
theorem exists_cone_vertex (hP : N.IsPrimeSixNet) : ∃ o : Fin N.V, N.deg o ≠ 6 := by
  have hE : N.eulerB = true := by
    have h := hP.2.1
    simp only [Net.SphereLike, Net.sphereLikeB, Bool.and_eq_true] at h
    exact h.2
  by_contra hno
  push Not at hno
  have hs := sum_six_sub_deg hP.1 hE
  simp [hno] at hs

/-- Off a point over `p`, a map injective on a ball stays off `p` nearby. -/
theorem eventually_ne_pole {α : Type*} {L : ℂ → α} {p : α} {R : ℝ}
    (hemb : InjOn L (ball 0 R)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) (hwh : L w ≠ p) :
    ∀ᶠ w' in 𝓝 w, L w' ≠ p := by
  by_cases hex : ∃ w₁ ∈ ball (0 : ℂ) R, L w₁ = p
  · obtain ⟨w₁, hw₁, hL₁⟩ := hex
    have hne : w ≠ w₁ := fun e => hwh (by rw [e]; exact hL₁)
    filter_upwards [isOpen_ball.mem_nhds hw, eventually_ne_nhds hne] with w' hw'R hw'ne
    exact fun e => hw'ne (hemb hw'R hw₁ (e.trans hL₁.symm))
  · push Not at hex
    filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'R
    exact hex w' hw'R

/-- **A point of the chart disc over the pole** is a lattice point labelled by the pole, interior to
the faces of the disc. -/
theorem exists_latZ_of_eq_pole (h : N.IsTriSurface) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : InjOn (latChart h.1 (devLabel N x₀ k₀)) (ball 0 R)) {ρ : ℝ}
    (hρ : ρ + 1 + √3 / 3 ≤ R) {h₀ : Fin N.V} {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ)
    (hwh : latChart h.1 (devLabel N x₀ k₀) w = N.vtxPt h.1 h₀) :
    ∃ a : ℤ × ℤ, latZ a = w ∧ a ∈ latInt (discFaces R) ∧ devLabel N x₀ k₀ a = h₀ := by
  obtain ⟨hφ, -, -, -, hdom, -⟩ := latChart_disc h h6 hcone hemb
  have h3 : (0 : ℝ) < √3 := by positivity
  have hwρ : ‖w‖ < ρ := mem_ball_zero_iff.1 hw
  obtain ⟨F, hF, hwF⟩ := latDom_subset_latReg _ (hdom ρ hρ hw)
  have hex : ∃ a ∈ latVerts {F}, devLabel N x₀ k₀ a = h₀ := by
    by_contra hno
    push Not at hno
    exact latChart_ne_vtxPt h.1 (isLatChart_mono hφ (singleton_subset_iff.2 hF)) hno
      ⟨F, mem_singleton F, hwF⟩ hwh
  obtain ⟨a, ⟨F', hF', i, hai⟩, ha⟩ := hex
  have hFF : F' = F := hF'
  rw [hFF] at hai
  have haR : ‖latZ a‖ < R := by rw [← hai]; exact hF.2 i
  have e : latZ a = w := hemb (mem_ball_zero_iff.2 haR) (mem_ball_zero_iff.2 (by linarith))
    (by rw [latChart_latZ_vtxPt, ha, hwh])
  exact ⟨a, e, mem_latInt_discFaces (by rw [e]; linarith), ha⟩

/-! ## (U1) through the pole -/

section U1

variable {hP : N.IsPrimeSixNet} {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ}

open Classical in
/-- `z ↦ 1/(z − c)` after the uniformizer through `L`, and `0` over the pole. -/
def invSub (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (L : ℂ → N.FlatPt) (h₀ : Fin N.V) (c : ℂ)
    (w : ℂ) : ℂ :=
  if L w = N.vtxPt hN h₀ then 0 else (f (L w) - c)⁻¹

/-- **`invSub` is one-to-one** on a disc where `L` is, if the uniformizer misses `c` there. -/
theorem injOn_invSub (hU : IsUniformizer hP h₀ Z f) {L : ℂ → N.FlatPt} {R ρ : ℝ}
    (hemb : InjOn L (ball 0 R)) (hρR : ρ ≤ R) {c : ℂ}
    (hc : ∀ w ∈ ball (0 : ℂ) ρ, L w ≠ N.vtxPt hP.1 h₀ → f (L w) ≠ c) :
    InjOn (invSub hP.1 f L h₀ c) (ball 0 ρ) := by
  intro w₁ hw₁ w₂ hw₂ e
  have hw₁R := ball_subset_ball hρR hw₁
  have hw₂R := ball_subset_ball hρR hw₂
  unfold invSub at e
  by_cases h1 : L w₁ = N.vtxPt hP.1 h₀ <;> by_cases h2 : L w₂ = N.vtxPt hP.1 h₀
  · exact hemb hw₁R hw₂R (h1.trans h2.symm)
  · rw [if_pos h1, if_neg h2] at e
    exact absurd (sub_eq_zero.1 (inv_eq_zero.1 e.symm)) (hc w₂ hw₂ h2)
  · rw [if_neg h1, if_pos h2] at e
    exact absurd (sub_eq_zero.1 (inv_eq_zero.1 e)) (hc w₁ hw₁ h1)
  · rw [if_neg h1, if_neg h2] at e
    exact hemb hw₁R hw₂R (eq_of_uniformizer_eq hU h1 h2 (sub_left_inj.1 (inv_injective e)))

/-- **`invSub` is holomorphic on the chart disc of an embedded cone-free flat disc, through the
pole**: over the pole it is `σ/(1 + σ(g σ − c))` in the hub coordinate of `hub_latChart`. -/
theorem differentiableOn_invSub (hU : IsUniformizer hP h₀ Z f) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : InjOn (latChart hP.1 (devLabel N x₀ k₀)) (ball 0 R)) {ρ : ℝ}
    (hρ : ρ + 1 + √3 / 3 ≤ R) {c : ℂ}
    (hc : ∀ w ∈ ball (0 : ℂ) ρ, latChart hP.1 (devLabel N x₀ k₀) w ≠ N.vtxPt hP.1 h₀ →
      f (latChart hP.1 (devLabel N x₀ k₀) w) ≠ c) :
    DifferentiableOn ℂ (invSub hP.1 f (latChart hP.1 (devLabel N x₀ k₀)) h₀ c) (ball 0 ρ) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨hφ, hop, hinjφ, -, hdom, -⟩ := latChart_disc h h6 hcone hemb
  have h3 : (0 : ℝ) < √3 := by positivity
  have hρR : ρ < R := by linarith
  intro w hw
  have hwρ : ‖w‖ < ρ := mem_ball_zero_iff.1 hw
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hwh : latChart hP.1 (devLabel N x₀ k₀) w = N.vtxPt hP.1 h₀
  · obtain ⟨a, ha, haI, haφ⟩ := exists_latZ_of_eq_pole h h6 hcone hemb hρ hw hwh
    have hρ' : 0 < ρ - ‖w‖ := by linarith
    have hsub : ball (latZ a) (ρ - ‖w‖) ⊆ ball 0 ρ :=
      ball_subset_ball' (by rw [ha, dist_zero_right]; linarith)
    obtain ⟨k₁, g, hg, -, hge⟩ := hub_latChart hU hφ hop hinjφ haI haφ hρ'
      (hsub.trans (hdom ρ hρ))
    have hω : ω ^ k₁ ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [norm_ω]; norm_num))
    have hg0 : DifferentiableAt ℂ g 0 := hg.differentiableAt (ball_mem_nhds 0 hρ')
    have hH : DifferentiableAt ℂ (fun σ : ℂ => σ / (1 + σ * (g σ - c))) 0 := by
      refine differentiableAt_id.div ((differentiableAt_const _).add
        (differentiableAt_id.mul (hg0.sub_const c))) ?_
      simp
    have hin : DifferentiableAt ℂ (fun w' : ℂ => ω ^ k₁ * (w' - w)) w :=
      (differentiableAt_id.sub_const w).const_mul _
    have hcomp : DifferentiableAt ℂ
        (fun w' : ℂ => (ω ^ k₁ * (w' - w)) / (1 + ω ^ k₁ * (w' - w) * (g (ω ^ k₁ * (w' - w)) - c)))
        w := by
      have hH' : DifferentiableAt ℂ (fun σ : ℂ => σ / (1 + σ * (g σ - c))) (ω ^ k₁ * (w - w)) := by
        rwa [sub_self, mul_zero]
      exact hH'.comp w hin
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds w hρ'] with w' hw'
    rw [mem_ball, dist_eq_norm] at hw'
    by_cases hww : w' = w
    · subst hww
      simp [invSub, hwh]
    · have hσ0 : ω ^ k₁ * (w' - w) ≠ 0 := mul_ne_zero hω (sub_ne_zero.2 hww)
      have hσ : ω ^ k₁ * (w' - w) ∈ ball (0 : ℂ) (ρ - ‖w‖) := by
        rw [mem_ball_zero_iff, norm_mul, norm_ω_pow, one_mul]
        exact hw'
      have e := hge _ hσ hσ0
      rw [show latZ a + ω ^ k₁ * (w' - w) / ω ^ k₁ = w' by
        rw [mul_div_cancel_left₀ _ hω, ha]; ring] at e
      have hw'R : w' ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' w' w
        linarith
      have hw'h : latChart hP.1 (devLabel N x₀ k₀) w' ≠ N.vtxPt hP.1 h₀ := fun e' =>
        hww (hemb hw'R (ball_subset_ball hρR.le hw) (e'.trans hwh.symm))
      simp only [invSub, if_neg hw'h]
      rw [← e]
      generalize ω ^ k₁ * (w' - w) = σ at hσ0 ⊢
      rw [show σ⁻¹ + g σ - c = (1 + σ * (g σ - c)) / σ by field_simp; ring, inv_div]
  · have hF : DifferentiableAt ℂ (f ∘ latChart hP.1 (devLabel N x₀ k₀)) w :=
      differentiableAt_latChart hU hφ hop (hdom ρ hρ hw) hwh
    have hD : DifferentiableAt ℂ
        (fun w' => ((f ∘ latChart hP.1 (devLabel N x₀ k₀)) w' - c)⁻¹) w :=
      (hF.sub_const c).inv (sub_ne_zero.2 (hc w hw hwh))
    refine hD.congr_of_eventuallyEq ?_
    exact (eventually_ne_pole hemb (ball_subset_ball hρR.le hw) hwh).mono fun w' h' => if_neg h'

/-- **(U1) on the lattice chart of an embedded cone-free flat disc, through the pole.** About a
degree-six vertex `x₀` other than the pole (of degree six), for `0 < ‖b‖ ≤ ρ/16` with
`ρ + 1 + √3/3 ≤ R` and `b` not over the pole, `|chordQ (f ∘ latChart) 0 b| ≤ 288 (‖b‖/ρ)²`, whether
or not the pole lies in the disc. -/
theorem abs_chordQ_latChart_le (hU : IsUniformizer hP h₀ Z f) (h6 : N.deg x₀ = 6)
    (h6h : N.deg h₀ = 6) (hx₀ : x₀ ≠ h₀) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : InjOn (latChart hP.1 (devLabel N x₀ k₀)) (ball 0 R)) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ + 1 + √3 / 3 ≤ R) {b : ℂ} (hb0 : b ≠ 0) (hb : ‖b‖ ≤ ρ / 16)
    (hbh : latChart hP.1 (devLabel N x₀ k₀) b ≠ N.vtxPt hP.1 h₀) :
    |chordQ (f ∘ latChart hP.1 (devLabel N x₀ k₀)) 0 b| ≤ 288 * (‖b‖ / ρ) ^ 2 := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨hφ, hop, -, -, hdom, -⟩ := latChart_disc h h6 hcone hemb
  have h3 : (0 : ℝ) < √3 := by positivity
  have hρR : ρ < R := by linarith
  obtain ⟨o, ho⟩ := exists_cone_vertex hP
  have hoh : N.vtxPt hP.1 o ≠ N.vtxPt hP.1 h₀ := fun e =>
    ho (by rw [vtxPt_injective hP.1 e]; exact h6h)
  have hLo : ∀ w ∈ ball (0 : ℂ) R, latChart hP.1 (devLabel N x₀ k₀) w ≠ N.vtxPt hP.1 o := by
    intro w hw e
    have hw' : ‖w‖ < R := mem_ball_zero_iff.1 hw
    have h1 := edist_vtxPt_latChart_le h h6 hcone (k₀ := k₀) hw'
    rw [e] at h1
    exact ho (hcone o (lt_of_le_of_lt h1
      ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (norm_nonneg _) hw')).2 hw')))
  have hc : ∀ w ∈ ball (0 : ℂ) ρ, latChart hP.1 (devLabel N x₀ k₀) w ≠ N.vtxPt hP.1 h₀ →
      f (latChart hP.1 (devLabel N x₀ k₀) w) ≠ f (N.vtxPt hP.1 o) := fun w hw hwh e =>
    hLo w (ball_subset_ball hρR.le hw) (eq_of_uniformizer_eq hU hwh hoh e)
  have hWd := differentiableOn_invSub hU h6 hcone hemb hρ hc
  have hWi := injOn_invSub hU hemb hρR.le hc
  have hbρ : b ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 (by linarith [norm_pos_iff.2 hb0])
  have h0ρ : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ0
  have h0h : latChart hP.1 (devLabel N x₀ k₀) 0 ≠ N.vtxPt hP.1 h₀ := by
    rw [latChart_devLabel_zero]
    exact fun e => hx₀ (vtxPt_injective hP.1 e)
  have hchord := Bieber.abs_chord_le hρ0 hWd hWi hb0 (by rwa [sub_zero])
  have hWeq : ∀ w ∈ ball (0 : ℂ) ρ, latChart hP.1 (devLabel N x₀ k₀) w ≠ N.vtxPt hP.1 h₀ →
      invSub hP.1 f (latChart hP.1 (devLabel N x₀ k₀)) h₀ (f (N.vtxPt hP.1 o)) =ᶠ[𝓝 w]
        fun w' => ((f ∘ latChart hP.1 (devLabel N x₀ k₀)) w' - f (N.vtxPt hP.1 o))⁻¹ :=
    fun w hw hwh => (eventually_ne_pole hemb (ball_subset_ball hρR.le hw) hwh).mono
      fun w' h' => if_neg h'
  have hFd : ∀ w ∈ ball (0 : ℂ) ρ, latChart hP.1 (devLabel N x₀ k₀) w ≠ N.vtxPt hP.1 h₀ →
      DifferentiableAt ℂ (f ∘ latChart hP.1 (devLabel N x₀ k₀)) w :=
    fun w hw hwh => differentiableAt_latChart hU hφ hop (hdom ρ hρ hw) hwh
  have hab : (f ∘ latChart hP.1 (devLabel N x₀ k₀)) 0 ≠
      (f ∘ latChart hP.1 (devLabel N x₀ k₀)) b := fun e =>
    hb0 (hemb (ball_subset_ball hρR.le hbρ) (ball_subset_ball hρR.le h0ρ)
      (eq_of_uniformizer_eq hU hbh h0h e.symm))
  have e := chordQ_inv_sub (F := f ∘ latChart hP.1 (devLabel N x₀ k₀))
    (W := invSub hP.1 f (latChart hP.1 (devLabel N x₀ k₀)) h₀ (f (N.vtxPt hP.1 o)))
    (hWeq 0 h0ρ h0h) (hWeq b hbρ hbh) (hFd 0 h0ρ h0h) (hFd b hbρ hbh)
    (hc 0 h0ρ h0h) (hc b hbρ hbh) hab
    (Bieber.deriv_ne_zero_of_injOn isOpen_ball hWd hWi h0ρ)
    (Bieber.deriv_ne_zero_of_injOn isOpen_ball hWd hWi hbρ)
  rw [← e]
  unfold chordQ
  simpa only [sub_zero] using hchord

end U1

/-! ## The intrinsic forms on edges -/

/-- `q_out = ½ log ‖Z′‖` at a vertex, in its vertex chart; through a lattice chart it is read at the
lattice point (`norm_deriv_latChart`). -/
def qOut (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (x : Fin N.V) : ℝ :=
  Real.log ‖deriv (f ∘ N.chartInv hN x) 0‖ / 2

/-- The proof's chord discrepancy `Q(x, y) = log (‖Z x − Z y‖/√‖Z′ x Z′ y‖)` of the edge `xy`. -/
def surfQ (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (x y : Fin N.V) : ℝ :=
  Real.log ‖f (N.vtxPt hN y) - f (N.vtxPt hN x)‖ - (qOut hN f x + qOut hN f y)

section Edges

variable {hP : N.IsPrimeSixNet} {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ}

/-- The derivative of the uniformizer through the disc chart at the centre and at a unit step. -/
theorem norm_deriv_latChart_ustep (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : InjOn (latChart hP.1 (devLabel N x₀ k₀)) (ball 0 R)) (hR : 2 < R) (j : Fin 6) :
    ‖deriv (f ∘ latChart hP.1 (devLabel N x₀ k₀)) 0‖ = ‖deriv (f ∘ N.chartInv hP.1 x₀) 0‖ ∧
      ‖deriv (f ∘ latChart hP.1 (devLabel N x₀ k₀)) (latZ (ustep j))‖ =
        ‖deriv (f ∘ N.chartInv hP.1 (devLabel N x₀ k₀ (ustep j))) 0‖ := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨hφ, hop, -, -, -, -⟩ := latChart_disc h h6 hcone hemb
  have hb1 : ‖latZ (ustep j)‖ = 1 := by rw [latZ_ustep, norm_ω_pow]
  have hint0 : (0 : ℤ × ℤ) ∈ latInt (discFaces R) :=
    mem_latInt_discFaces (by rw [latZ_zero, norm_zero]; linarith)
  have hintj : ustep j ∈ latInt (discFaces R) := mem_latInt_discFaces (by rw [hb1]; linarith)
  have d0 := norm_deriv_latChart h hφ hint0 (hop 0 hint0) f
  rw [latZ_zero, devLabel_zero] at d0
  exact ⟨d0, norm_deriv_latChart h hφ hintj (hop _ hintj) f⟩

/-- **(U1) on an edge**: for an edge `x₀y` with neither end the pole, from the lattice chart of an
embedded cone-free flat disc about `x₀` with chart radius `ρ ≥ 16`, `|Q(x₀, y)| ≤ 288/ρ²`. -/
theorem abs_surfQ_le (hU : IsUniformizer hP h₀ Z f) (h6 : N.deg x₀ = 6) (h6h : N.deg h₀ = 6)
    (hx₀ : x₀ ≠ h₀) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : InjOn (latChart hP.1 (devLabel N x₀ k₀)) (ball 0 R)) {ρ : ℝ} (hρ16 : 16 ≤ ρ)
    (hρ : ρ + 1 + √3 / 3 ≤ R) {y z : Fin N.V} (hyz : (y, z) ∈ N.linkArcs x₀) (hy : y ≠ h₀) :
    |surfQ hP.1 f x₀ y| ≤ 288 / ρ ^ 2 := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨j, hj⟩ := exists_ustep_of_mem (k₀ := k₀) h h6 hyz
  have h3 : (0 : ℝ) < √3 := by positivity
  have hb1 : ‖latZ (ustep j)‖ = 1 := by rw [latZ_ustep, norm_ω_pow]
  have hb0 : latZ (ustep j) ≠ 0 := norm_ne_zero_iff.1 (by rw [hb1]; norm_num)
  have hbh : latChart hP.1 (devLabel N x₀ k₀) (latZ (ustep j)) ≠ N.vtxPt hP.1 h₀ := by
    rw [latChart_latZ_vtxPt, hj]
    exact fun e => hy (vtxPt_injective hP.1 e)
  have key := abs_chordQ_latChart_le hU h6 h6h hx₀ hcone hemb (by linarith) hρ hb0
    (by rw [hb1]; linarith) hbh
  obtain ⟨d0, dj⟩ := norm_deriv_latChart_ustep (hP := hP) (f := f) h6 hcone hemb (by linarith) j
  rw [hj] at dj
  have e : chordQ (f ∘ latChart hP.1 (devLabel N x₀ k₀)) 0 (latZ (ustep j)) =
      surfQ hP.1 f x₀ y := by
    unfold chordQ surfQ qOut
    rw [d0, dj, sub_zero, hb1, Real.log_one, Function.comp_apply, Function.comp_apply,
      latChart_latZ_vtxPt, hj, latChart_devLabel_zero]
    ring
  rw [e, hb1] at key
  calc |surfQ hP.1 f x₀ y| ≤ 288 * (1 / ρ) ^ 2 := key
    _ = 288 / ρ ^ 2 := by ring

/-- **(U2) on an edge**: with the pole at flat distance at least `R` from the centre `x₀`, `q_out`
changes by at most `2/(ρ − 1)` along an edge from `x₀`. -/
theorem abs_qOut_sub_le (hU : IsUniformizer hP h₀ Z f) (h6 : N.deg x₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : InjOn (latChart hP.1 (devLabel N x₀ k₀)) (ball 0 R))
    (hR : ENNReal.ofReal R ≤ edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 h₀)) {ρ : ℝ} (hρ1 : 1 < ρ)
    (hρ : ρ + 1 + √3 / 3 ≤ R) {y z : Fin N.V} (hyz : (y, z) ∈ N.linkArcs x₀) :
    |qOut hP.1 f y - qOut hP.1 f x₀| ≤ 2 / (ρ - 1) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨hd, hi⟩ := disc_latChart_of_disc hU h6 hcone hemb hR hρ
  obtain ⟨j, hj⟩ := exists_ustep_of_mem (k₀ := k₀) h h6 hyz
  have h3 : (0 : ℝ) < √3 := by positivity
  have hb1 : ‖latZ (ustep j)‖ = 1 := by rw [latZ_ustep, norm_ω_pow]
  have key := Bieber.abs_log_norm_deriv_sub_le hd hi (x := 0) (y := latZ (ustep j))
    (by rw [sub_zero, hb1]; exact hρ1)
  obtain ⟨d0, dj⟩ := norm_deriv_latChart_ustep (hP := hP) (f := f) h6 hcone hemb (by linarith) j
  rw [hj] at dj
  rw [sub_zero, hb1, d0, dj] at key
  unfold qOut
  rw [← sub_div, abs_div, abs_two]
  calc _ ≤ 4 * 1 / (ρ - 1) / 2 := by gcongr
    _ = 2 / (ρ - 1) := by ring

/-- **(U4) on the disc about the pole**: the hub bounds at radius `ρ` from an embedded cone-free flat
disc of radius `R ≥ ρ + 1 + √3/3` about the pole (from `2K`, `ρ = 2K − 1 − √3/3 ≥ K`). -/
theorem hub_bounds_of_disc (hU : IsUniformizer hP h₀ Z f) (h6 : N.deg h₀ = 6) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : InjOn (latChart hP.1 (devLabel N h₀ k₀)) (ball 0 R)) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ + 1 + √3 / 3 ≤ R) :
    ∃ (k₁ : ℕ) (g : ℂ → ℂ), (∀ σ ∈ ball (0 : ℂ) ρ, σ ≠ 0 →
        σ⁻¹ + g σ = f (latChart hP.1 (devLabel N h₀ k₀) (σ / ω ^ k₁))) ∧
      (∀ n : ℕ, 1 ≤ n → ‖iteratedDeriv n g 0 / n.factorial‖ ≤ 1 / (ρ ^ (n + 1) * Real.sqrt n)) ∧
      ∀ σ : ℂ, ‖σ‖ ≤ ρ / 2 →
        ‖g σ - g 0‖ ≤ 2 * ‖σ‖ / ρ ^ 2 ∧ ‖deriv g σ - deriv g 0‖ ≤ 8 * ‖σ‖ / ρ ^ 3 := by
  obtain ⟨hφ, hop, hinj, h0, hdom, -⟩ :=
    latChart_disc (isTriSurface_of_isPrimeSixNet hP) h6 hcone hemb
  have hR1 : 1 < R := by
    have : (0 : ℝ) < √3 := by positivity
    linarith
  obtain ⟨k₁, g, hval, hcoef, hsub⟩ := hub_latChart_bounds hU hφ hop hinj
    (zero_mem_latInt_discFaces hR1) h0 hρ0 (by rw [latZ_zero]; exact hdom ρ hρ)
  refine ⟨k₁, g, fun σ hσ hσ0 => ?_, hcoef, hsub⟩
  rw [hval σ hσ hσ0, latZ_zero, zero_add]

end Edges

end

end FixedSep.DiscBound
