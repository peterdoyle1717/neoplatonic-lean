import FixedSep.SeamBand

/-!
# The seam lemmas assembled for the lattice model of a long cylinder (C4c, the seam assembly)

The proof's reference angles on the tube (proof §4): the chord angles of Lemma P's exponential
`P = devX A B` on the deep faces, those whose centroid lies strictly between the two seams, and the
chord angles of the uniformizer's lattice model `Z` on the others. On the lattice this is the
two-sided reference defect `refDefect2 Z P c T Tf`, with the two-sided deep faces `Deep2 c T Tf` of
part 3b. Two-sided deep is deep for the near seam (threshold `T` for `c`) and for the far seam
(threshold `1 − Tf` for `−c`) (`deep2_iff`); when `T + 2 offsBound c ≤ Tf` the two seams share no
vertex (`not_isSeam_far_of_isSeam_near`), at their vertices the two-sided defect is the one-sided
defect of `seam_lemma` and `seam_lemma_far` (`refDefect2_eq_near`, `refDefect2_eq_far`), and at
every other vertex all six faces of the star are deep or none is, so the defect is `P`'s chord excess
or `Z`'s (`refDefect2_off_seams`). With Lemma P's exponential this gives both seam lemmas for the
two-sided defect (`seam_lemmas_two_sided`), and with part 3b's `seam_hyps_placed` and Lemma P's
`(A, B)` for the winding `ε` of (U5) it gives them for the lattice model of the band of a long
cylinder, with the seam bound `7300/ℓ²` and the placement of the seams (`seam_bound_le`,
`seam_lemmas_placed`).
-/

set_option autoImplicit false

namespace FixedSep.SeamAssembly

noncomputable section

open FixedSep Net Complex Seam LatChart LatDev LatBand FixedSep.SeamBand
open scoped Real

/-! ## The two-sided reference defect -/

instance (c : ℤ × ℤ) (T Tf : ℤ) (F : LatFace) : Decidable (Deep2 c T Tf F) :=
  inferInstanceAs (Decidable (T ≤ fH c F ∧ fH c F < Tf))

/-- The proof's reference defect at `v` on the lattice model of the tube: the chord angles of `P`
on the two-sided deep faces (`Deep2 c T Tf`: centroid strictly between the seams) and of `Z` on
the others, summed over the star of `v`, minus `2π`. -/
def refDefect2 (Z P : ℤ × ℤ → ℂ) (c : ℤ × ℤ) (T Tf : ℤ) (v : ℤ × ℤ) : ℝ :=
  (∑ k : Fin 6, if Deep2 c T Tf (sector v k).1 then chordAngle P (sector v k).1 (sector v k).2
    else chordAngle Z (sector v k).1 (sector v k).2) - 2 * π

/-- Two-sided deep is deep for the near seam (threshold `T` for `c`) and for the far seam
(threshold `1 − Tf` for `−c`). -/
theorem deep2_iff (c : ℤ × ℤ) (T Tf : ℤ) (F : LatFace) :
    Deep2 c T Tf F ↔ Deep c T F ∧ Deep (-c.1, -c.2) (1 - Tf) F := by
  rw [deep_neg_iff]
  unfold Deep2 Deep
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩

/-- When the thresholds are at least `2 offsBound c` apart, no vertex is on both seams. -/
theorem not_isSeam_far_of_isSeam_near {c : ℤ × ℤ} {T Tf : ℤ} (hT : T + 2 * offsBound c ≤ Tf)
    {v : ℤ × ℤ} (hv : IsSeam c T v) : ¬IsSeam (-c.1, -c.2) (1 - Tf) v := by
  intro hf
  obtain ⟨-, h1⟩ := Seam.band hv
  obtain ⟨-, h2⟩ := Seam.band hf
  rw [cH_neg, offsBound_neg] at h2
  omega

theorem refDefect2_eq_of_iff {Z P : ℤ × ℤ → ℂ} {c c' : ℤ × ℤ} {T Tf T' : ℤ} {v : ℤ × ℤ}
    (h : ∀ k, Deep c' T' (sector v k).1 ↔ Deep2 c T Tf (sector v k).1) :
    refDefect2 Z P c T Tf v = refDefect Z P c' T' v := by
  unfold refDefect2 refDefect
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : Deep2 c T Tf (sector v k).1
  · rw [if_pos hk, if_pos ((h k).2 hk)]
  · rw [if_neg hk, if_neg (fun h' => hk ((h k).1 h'))]

/-- At a near seam vertex the two-sided reference defect is `seam_lemma`'s. -/
theorem refDefect2_eq_near {Z P : ℤ × ℤ → ℂ} {c : ℤ × ℤ} {T Tf : ℤ}
    (hT : T + 2 * offsBound c ≤ Tf) {v : ℤ × ℤ} (hv : IsSeam c T v) :
    refDefect2 Z P c T Tf v = refDefect Z P c T v :=
  refDefect2_eq_of_iff fun k => deep_iff_deep2_near hT hv k

/-- At a far seam vertex the two-sided reference defect is `seam_lemma_far`'s. -/
theorem refDefect2_eq_far {Z P : ℤ × ℤ → ℂ} {c : ℤ × ℤ} {T Tf : ℤ}
    (hT : T + 2 * offsBound c ≤ Tf) {v : ℤ × ℤ} (hv : IsSeam (-c.1, -c.2) (1 - Tf) v) :
    refDefect2 Z P c T Tf v = refDefect Z P (-c.1, -c.2) (1 - Tf) v :=
  refDefect2_eq_of_iff fun k => deep_iff_deep2_far hT hv k

/-- Off both seams the star of `v` is all two-sided deep or all not, so the two-sided reference
defect is the chord excess of `P` or of `Z`. -/
theorem refDefect2_off_seams {Z P : ℤ × ℤ → ℂ} {c : ℤ × ℤ} {T Tf : ℤ} {v : ℤ × ℤ}
    (hn : ¬IsSeam c T v) (hf : ¬IsSeam (-c.1, -c.2) (1 - Tf) v) :
    refDefect2 Z P c T Tf v = chordExcess P v ∨ refDefect2 Z P c T Tf v = chordExcess Z v := by
  have hc : (∀ k, Deep2 c T Tf (sector v k).1) ∨ ∀ k, ¬Deep2 c T Tf (sector v k).1 := by
    simp only [IsSeam, not_and_or, not_exists, not_not] at hn hf
    simp only [deep2_iff, not_and_or]
    rcases hn with hn | hn
    · exact Or.inr fun k => Or.inl (hn k)
    · rcases hf with hf | hf
      · exact Or.inr fun k => Or.inr (hf k)
      · exact Or.inl fun k => ⟨hn k, hf k⟩
  unfold refDefect2 chordExcess
  rw [starSum_eq_sum_sector, starSum_eq_sum_sector]
  rcases hc with h | h
  · left
    congr 1
    exact Finset.sum_congr rfl fun k _ => if_pos (h k)
  · right
    congr 1
    exact Finset.sum_congr rfl fun k _ => if_neg (h k)

/-! ## Both seam lemmas for the two-sided defect -/

/-- **Both seam lemmas for the two-sided reference defect.** For Lemma P's `(A, B)` and a
`c`-periodic `Z` meeting the hypotheses of `seam_lemma` at the near seam (threshold `T`) and of
`seam_lemma_far` at the far seam (threshold `1 − Tf` for `−c`), with `T + 2 offsBound c ≤ Tf`: at
the vertices of each seam the two-sided reference defect is at most `6 (θ + (160/(3√3)) κ²)`, each
lies on a seam cycle of at most `4ℓ` vertices closing after `j ≥ 1` turns, and the defect sums to
zero along every such cycle; off both seams it is `P`'s chord excess, which is `0`, or `Z`'s. -/
theorem seam_lemmas_two_sided {mc nc : ℤ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hℓ : 32 * π ≤ ellOf mc nc) {A B : ℂ} (hcl : (mc : ℂ) * A + nc * B = 2 * π * I * ε)
    (hM : ModulusEq A B) (hc : ‖A - expE mc nc ε‖ + ‖B - ω * expE mc nc ε‖ ≤ kappaOf mc nc ^ 3)
    {T Tf : ℤ} (hT : T + 2 * offsBound (mc, nc) ≤ Tf) {Z : ℤ × ℤ → ℂ}
    (hZ : ∀ v, Z (v + (mc, nc)) = Z v) {θ : ℝ}
    (hZccw : ∀ v, IsSeam (mc, nc) T v → ∀ k, ¬Deep (mc, nc) T (sector v k).1 → Ccw Z v k)
    (hZang : ∀ v, IsSeam (mc, nc) T v → ∀ k, ¬Deep (mc, nc) T (sector v k).1 →
      |chordAngle Z (sector v k).1 (sector v k).2 -
        chordAngle (devX (expE mc nc ε) (ω * expE mc nc ε)) (sector v k).1 (sector v k).2| ≤ θ)
    (hZccwf : ∀ v, IsSeam (-mc, -nc) (1 - Tf) v → ∀ k, ¬Deep (-mc, -nc) (1 - Tf) (sector v k).1 →
      Ccw Z v k)
    (hZangf : ∀ v, IsSeam (-mc, -nc) (1 - Tf) v → ∀ k, ¬Deep (-mc, -nc) (1 - Tf) (sector v k).1 →
      |chordAngle Z (sector v k).1 (sector v k).2 -
        chordAngle (devX (expE mc nc ε) (ω * expE mc nc ε)) (sector v k).1 (sector v k).2| ≤ θ)
    (hsmall : 24 * ellOf mc nc * (θ + 160 / (3 * √3) * kappaOf mc nc ^ 2) < 2 * π) :
    (∀ v, IsSeam (mc, nc) T v →
      |refDefect2 Z (devX A B) (mc, nc) T Tf v| ≤ 6 * (θ + 160 / (3 * √3) * kappaOf mc nc ^ 2)) ∧
    (∀ v, IsSeam (mc, nc) T v → ∃ N : ℕ, ∃ j : ℤ, 1 ≤ N ∧ (N : ℝ) ≤ 4 * ellOf mc nc ∧ 0 < j ∧
      (seamNext (mc, nc) T)^[N] v = v + j • (mc, nc)) ∧
    (∀ v, IsSeam (mc, nc) T v → ∀ (N : ℕ) (j : ℤ), 1 ≤ N → (N : ℝ) ≤ 4 * ellOf mc nc →
      (seamNext (mc, nc) T)^[N] v = v + j • (mc, nc) →
      ∑ i ∈ Finset.range N,
        refDefect2 Z (devX A B) (mc, nc) T Tf ((seamNext (mc, nc) T)^[i] v) = 0) ∧
    (∀ v, IsSeam (-mc, -nc) (1 - Tf) v →
      |refDefect2 Z (devX A B) (mc, nc) T Tf v| ≤ 6 * (θ + 160 / (3 * √3) * kappaOf mc nc ^ 2)) ∧
    (∀ v, IsSeam (-mc, -nc) (1 - Tf) v → ∃ N : ℕ, ∃ j : ℤ, 1 ≤ N ∧ (N : ℝ) ≤ 4 * ellOf mc nc ∧
      0 < j ∧ (seamNext (-mc, -nc) (1 - Tf))^[N] v = v + j • (-mc, -nc)) ∧
    (∀ v, IsSeam (-mc, -nc) (1 - Tf) v → ∀ (N : ℕ) (j : ℤ), 1 ≤ N → (N : ℝ) ≤ 4 * ellOf mc nc →
      (seamNext (-mc, -nc) (1 - Tf))^[N] v = v + j • (-mc, -nc) →
      ∑ i ∈ Finset.range N,
        refDefect2 Z (devX A B) (mc, nc) T Tf ((seamNext (-mc, -nc) (1 - Tf))^[i] v) = 0) ∧
    (∀ v, ¬IsSeam (mc, nc) T v → ¬IsSeam (-mc, -nc) (1 - Tf) v →
      refDefect2 Z (devX A B) (mc, nc) T Tf v = 0 ∨
        refDefect2 Z (devX A B) (mc, nc) T Tf v = chordExcess Z v) := by
  have hπ := Real.pi_pos
  have hκ0 : 0 < kappaOf mc nc := div_pos (by positivity) (by linarith)
  obtain ⟨n1, n2, n3⟩ := seam_lemma hε hℓ hcl hM hc T hZ hZccw hZang hsmall
  obtain ⟨f1, f2, f3⟩ := seam_lemma_far hε hℓ hcl hM hc (1 - Tf) hZ hZccwf hZangf hsmall
  have hPflat : ∀ v, chordExcess (devX A B) v = 0 := fun v =>
    lemmaP_chordExcess hε hℓ hc hM
      (by rw [sub_self, sub_self, norm_zero, add_zero]; exact pow_nonneg hκ0.le 3) v
  refine ⟨fun v hv => ?_, n2, fun v hv N j hN hNl hcyc => ?_, fun v hv => ?_, f2,
    fun v hv N j hN hNl hcyc => ?_, fun v hn hf => ?_⟩
  · rw [refDefect2_eq_near hT hv]; exact n1 v hv
  · rw [← n3 v hv N j hN hNl hcyc]
    exact Finset.sum_congr rfl fun i _ => refDefect2_eq_near hT (isSeam_iterate hv i)
  · rw [refDefect2_eq_far (c := (mc, nc)) hT hv]; exact f1 v hv
  · rw [← f3 v hv N j hN hNl hcyc]
    exact Finset.sum_congr rfl fun i _ => refDefect2_eq_far (c := (mc, nc)) hT (isSeam_iterate hv i)
  · rcases refDefect2_off_seams (Z := Z) (P := devX A B) (c := (mc, nc)) hn hf with h | h
    · exact Or.inl (h.trans (hPflat v))
    · exact Or.inr h

/-! ## The seam bound -/

/-- The seam bound for `θ = 13 · seamDelta ℓ` is at most `7300/ℓ²` once `ℓ ≥ 4644`
(`(1280/√3) π² < 7293.8`). -/
theorem seam_bound_le {mc nc : ℤ} (hℓ : 4644 ≤ ellOf mc nc) :
    6 * (13 * seamDelta (ellOf mc nc) + 160 / (3 * √3) * kappaOf mc nc ^ 2) ≤
      7300 / ellOf mc nc ^ 2 := by
  set ℓ := ellOf mc nc with hℓdef
  have hℓ0 : 0 < ℓ := by linarith
  have hd : seamDelta ℓ ≤ 807 / ℓ ^ 6 := seamDelta_le (by linarith)
  have hκ : kappaOf mc nc = 2 * π / ℓ := rfl
  have hs3 : (1.732 : ℝ) ≤ √3 := by
    rw [show (1.732 : ℝ) = √(1.732 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hπ := Real.pi_lt_d4
  have hπ0 := Real.pi_pos
  have h3 : (0 : ℝ) < √3 := by positivity
  have h3' : √3 ≠ 0 := h3.ne'
  have hℓ0' : ℓ ≠ 0 := hℓ0.ne'
  -- the curvature term: `6 · 160/(3√3) · (2π/ℓ)² = (1280/√3) π²/ℓ² ≤ 7299/ℓ²`
  have hcurv : 6 * (160 / (3 * √3) * kappaOf mc nc ^ 2) ≤ 7299 / ℓ ^ 2 := by
    rw [hκ, div_pow, show 6 * (160 / (3 * √3) * ((2 * π) ^ 2 / ℓ ^ 2)) =
      (1280 * π ^ 2 / √3) / ℓ ^ 2 by field_simp; ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ h3]
    nlinarith
  -- the defect term: `78 · 807/ℓ⁶ ≤ 1/ℓ²`
  have hdef : 6 * (13 * seamDelta ℓ) ≤ 1 / ℓ ^ 2 := by
    have h4 : (62946 : ℝ) ≤ ℓ ^ 4 := by
      have : (4644 : ℝ) ^ 4 ≤ ℓ ^ 4 := by gcongr
      nlinarith
    calc 6 * (13 * seamDelta ℓ) ≤ 6 * (13 * (807 / ℓ ^ 6)) := by gcongr
      _ = 62946 / ℓ ^ 4 * (1 / ℓ ^ 2) := by field_simp; ring
      _ ≤ 1 * (1 / ℓ ^ 2) := by
          gcongr
          rw [div_le_one (by positivity)]; exact h4
      _ = 1 / ℓ ^ 2 := one_mul _
  calc 6 * (13 * seamDelta ℓ + 160 / (3 * √3) * kappaOf mc nc ^ 2)
      = 6 * (13 * seamDelta ℓ) + 6 * (160 / (3 * √3) * kappaOf mc nc ^ 2) := by ring
    _ ≤ 1 / ℓ ^ 2 + 7299 / ℓ ^ 2 := add_le_add hdef hcurv
    _ = 7300 / ℓ ^ 2 := by ring

/-! ## The seam lemmas for the lattice model of the band -/

variable {N : Net} {x₀ : Fin N.V} {k₀ : ℕ}

/-- **The seam lemmas for the lattice model of a long cylinder.** Under the hypotheses of
`seam_hyps_placed` (`ℓ = |c| ≥ 4644`, strip height `H ≥ 2ℓ(2 + log ℓ) + ℓ`), for the winding `ε` of
(U5) the lattice model `latModel` is `c`-periodic, and the thresholds `T`, `Tf` of the proof's
placement (`seam_hyps_placed`'s six height bounds) make the two-sided deep faces those with centroid
strictly between the seam heights `ℓ(2 + log ℓ)` and `H − ℓ(2 + log ℓ)`. For every `(A, B)` with
Lemma P's closing equation, modulus condition and distance `κ³` from the model (`lemmaP` gives one),
the two-sided reference defect of `latModel` against `devX A B` is at most `7300/ℓ²` at the vertices
of each seam, each lies on a seam cycle of at most `4ℓ` vertices closing after `j ≥ 1` turns, and the
defect sums to zero along every such cycle; off both seams it is `0` or the chord excess of
`latModel`. -/
theorem seam_lemmas_placed {hP : N.IsPrimeSixNet} {h₀ : Fin N.V}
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
      ∀ A B : ℂ, (c.1 : ℂ) * A + c.2 * B = 2 * π * I * ((ε : ℝ) : ℂ) → ModulusEq A B →
        ‖A - expE c.1 c.2 ε‖ + ‖B - ω * expE c.1 c.2 ε‖ ≤ kappaOf c.1 c.2 ^ 3 →
        (∀ v, IsSeam c T v →
          |refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf v| ≤ 7300 / ‖latZ c‖ ^ 2) ∧
        (∀ v, IsSeam c T v → ∃ n : ℕ, ∃ j : ℤ, 1 ≤ n ∧ (n : ℝ) ≤ 4 * ‖latZ c‖ ∧ 0 < j ∧
          (seamNext c T)^[n] v = v + j • c) ∧
        (∀ v, IsSeam c T v → ∀ (n : ℕ) (j : ℤ), 1 ≤ n → (n : ℝ) ≤ 4 * ‖latZ c‖ →
          (seamNext c T)^[n] v = v + j • c →
          ∑ i ∈ Finset.range n,
            refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf ((seamNext c T)^[i] v) = 0) ∧
        (∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v →
          |refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf v| ≤ 7300 / ‖latZ c‖ ^ 2) ∧
        (∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → ∃ n : ℕ, ∃ j : ℤ, 1 ≤ n ∧
          (n : ℝ) ≤ 4 * ‖latZ c‖ ∧ 0 < j ∧
          (seamNext (-c.1, -c.2) (1 - Tf))^[n] v = v + j • (-c.1, -c.2)) ∧
        (∀ v, IsSeam (-c.1, -c.2) (1 - Tf) v → ∀ (n : ℕ) (j : ℤ), 1 ≤ n →
          (n : ℝ) ≤ 4 * ‖latZ c‖ →
          (seamNext (-c.1, -c.2) (1 - Tf))^[n] v = v + j • (-c.1, -c.2) →
          ∑ i ∈ Finset.range n, refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf
            ((seamNext (-c.1, -c.2) (1 - Tf))^[i] v) = 0) ∧
        (∀ v, ¬IsSeam c T v → ¬IsSeam (-c.1, -c.2) (1 - Tf) v →
          refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf v = 0 ∨
            refDefect2 (latModel hP.1 f x₀ k₀ c) (devX A B) c T Tf v =
              chordExcess (latModel hP.1 f x₀ k₀ c) v) := by
  obtain ⟨ε, hε, hper, T, Tf, hTT, t1, t2, t3, t4, t5, t6, hD, hn1, hn2, hf1, hf2, -, -, hs⟩ :=
    seam_hyps_placed hU h6 hcone hℓ hcR hclose hband hembc hpole hz₀ hz₀H hH
  have hε' : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by
    rcases hε with rfl | rfl <;> norm_num
  have hell : ellOf c.1 c.2 = ‖latZ c‖ := rfl
  have hℓ32 : 32 * π ≤ ellOf c.1 c.2 := by rw [hell]; linarith [Real.pi_lt_d2]
  have hper' : ∀ v, latModel hP.1 f x₀ k₀ c (v + (c.1, c.2)) = latModel hP.1 f x₀ k₀ c v :=
    fun v => hper v
  have hb := seam_bound_le (mc := c.1) (nc := c.2) (by rw [hell]; exact hℓ)
  rw [hell] at hb
  refine ⟨ε, hε, hper, T, Tf, hTT, t1, t2, t3, t4, t5, t6, hD, fun A B hcl hM hc => ?_⟩
  obtain ⟨n1, n2, n3, f1, f2, f3, o⟩ :=
    seam_lemmas_two_sided (mc := c.1) (nc := c.2) hε' hℓ32 hcl hM hc (T := T) (Tf := Tf)
      hTT.le hper' hn1 hn2 hf1 hf2 hs
  exact ⟨fun v hv => (n1 v hv).trans hb, n2, n3, fun v hv => (f1 v hv).trans hb, f2, f3, o⟩

end

end FixedSep.SeamAssembly
