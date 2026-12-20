import FixedSep.LongCyl

set_option autoImplicit false

namespace FixedSep.LongCylTests

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart LatDev LatBand LongCyl
open scoped Real

variable {N : Net}

/-- **Control: T6 feeds part 2b's strip lemma, with the sign of `c`.** On a cylinder of height `H* ≥ 10ℓ` in a
net with separation `s ≥ 4644`, orient `c` by `IsCyl.exists_orient` (the hub's deep labels within
`s/4 + 1 + √3` of the bottom); then `cyl_band`'s conclusion is the hypothesis list of `strip_latChart_band`, with
the strip of height `H* - 8ℓ` starting at cylinder height `4ℓ`: the uniformizer with its pole at the hub, read
through the band chart, which is the cylinder chart on the band, is holomorphic on the strip, `ℓ`-periodic and
one-to-one modulo `ℓ`. -/
theorem oriented_strip (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s) (hs : 4644 ≤ s)
    {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ} (hC : IsCyl N σ c L₀ L₁)
    (hlong : 10 * ‖latZ c‖ ≤ √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖))
    {o₁ h₀ : Fin N.V} (ho₁ : N.deg o₁ ≠ 6)
    (hoh : edist (N.vtxPt hP.1 o₁) (N.vtxPt hP.1 h₀) ≤ ENNReal.ofReal (s / 4))
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) :
    ∃ (c' : ℤ × ℤ) (L₀' L₁' : ℤ),
      ((c' = c ∧ L₀' = L₀ ∧ L₁' = L₁) ∨ (c' = -c ∧ L₀' = -L₁ ∧ L₁' = -L₀)) ∧
      IsCyl N σ c' L₀' L₁' ∧
      (∀ u : ℤ × ℤ, cylIn c' L₀' L₁' 2 u → σ u = h₀ →
        √3 * ((cH c' u : ℝ) - L₀') / (2 * ‖latZ c'‖) ≤ s / 4 + 1 + √3) ∧
      ∃ (P₀ : ℤ × ℤ) (k₀ : ℕ) (Y : ℝ) (z₀ : ℂ),
        √3 * ((cH c' P₀ : ℝ) - L₀') / (2 * ‖latZ c'‖) + bandY c' z₀ = 4 * ‖latZ c'‖ ∧
        (∀ u : ℤ × ℤ, |bandY c' (latZ u)| ≤ Y → bandLabel N (σ P₀) k₀ c' u = σ (P₀ + u)) ∧
        DifferentiableOn ℂ
          (fun z => f (latChart hP.1 (bandLabel N (σ P₀) k₀ c') (z₀ + latZ c' / ‖latZ c'‖ * z)))
          (Cyl.strip (√3 * ((L₁' : ℝ) - L₀') / (2 * ‖latZ c'‖) - 8 * ‖latZ c'‖)) ∧
        (∀ z ∈ Cyl.strip (√3 * ((L₁' : ℝ) - L₀') / (2 * ‖latZ c'‖) - 8 * ‖latZ c'‖),
          f (latChart hP.1 (bandLabel N (σ P₀) k₀ c') (z₀ + latZ c' / ‖latZ c'‖ * (z + ‖latZ c'‖))) =
            f (latChart hP.1 (bandLabel N (σ P₀) k₀ c') (z₀ + latZ c' / ‖latZ c'‖ * z))) ∧
        ∀ z₁ ∈ Cyl.strip (√3 * ((L₁' : ℝ) - L₀') / (2 * ‖latZ c'‖) - 8 * ‖latZ c'‖),
          ∀ z₂ ∈ Cyl.strip (√3 * ((L₁' : ℝ) - L₀') / (2 * ‖latZ c'‖) - 8 * ‖latZ c'‖),
            f (latChart hP.1 (bandLabel N (σ P₀) k₀ c') (z₀ + latZ c' / ‖latZ c'‖ * z₁)) =
              f (latChart hP.1 (bandLabel N (σ P₀) k₀ c') (z₀ + latZ c' / ‖latZ c'‖ * z₂)) →
            ∃ n : ℤ, z₁ - z₂ = n * ‖latZ c'‖ := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hc : 0 < ‖latZ c‖ := norm_latZ_pos hC.ne
  have hH := hH_of_long hc (hC.sqrt3_le h) hlong
  obtain ⟨c', L₀', L₁', hor, hC', hbot⟩ := hC.exists_orient h hH (by linarith) ho₁ hoh
  have hlong' : 10 * ‖latZ c'‖ ≤ √3 * ((L₁' : ℝ) - L₀') / (2 * ‖latZ c'‖) := by
    rcases hor with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hlong
    · rw [latZ_neg, norm_neg]
      have e : √3 * (((-L₀ : ℤ) : ℝ) - ((-L₁ : ℤ) : ℝ)) = √3 * ((L₁ : ℝ) - L₀) := by push_cast; ring
      rw [e]; exact hlong
  obtain ⟨hsl, P₀, k₀, R, Y, z₀, h6, hcone, hcR, hclose, hband, hembc, hpole, hz₀, hz₀H, hz4, -, hbl⟩ :=
    cyl_band hP hsep hs hC' hlong' ho₁ hoh
  obtain ⟨hd, hper, hinj⟩ :=
    strip_latChart_band hU h6 hcone (by linarith) hcR hclose hband hembc hpole hz₀ hz₀H
  exact ⟨c', L₀', L₁', hor, hC', hbot, P₀, k₀, Y, z₀, hz4, hbl, hd, hper, hinj⟩

end

end FixedSep.LongCylTests
