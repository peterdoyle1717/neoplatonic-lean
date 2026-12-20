import IdealPrime.RowWindow

/-!
# The tail angle at a head (second proof, nw3000 §2)

At a head whose front ends in a half-unit side or is a single face, the tail angle is below the
ceiling `119/80`: at a single-face front `s = θ`, so `θ ≤ 7τ/10` (last head, ceiling on `τ`) or
`13θ/9 ≤ θ'` (row window on `θ'`); at a half-unit front `θ ≤ τ` and `θ ≤ θ'`. Applied to the
reflected witness this bounds the incoming angle of a mirror head (nw3000 §2, `G ≤ H`).
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset
open scoped Real

noncomputable section

section Net

variable {N : Net} {R : RivinWitness N}

/-- **The tail angle at a head** is below `119/80` when the front's last side is `1/2` or the front is
one face (nw3000 inputs 2–4). -/
theorem head_tail_lt (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 543 / 1000 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
    (h0 : fanB F₀ Y₀ 0 = 0) (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) {m : ℕ}
    (hcap : fanB F₀ Y₀ (m + 1) = -3) (hmid : ∀ i, 0 < i → i < m + 1 → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i)
    (hfr : fanB F₀ Y₀ (nper R F₀.labs.1 - 1) - fanB F₀ Y₀ (nper R F₀.labs.1) = 1 / 2 ∨
      fanB F₀ Y₀ (nper R F₀.labs.1 - 1) = 1 - N.deg F₀.labs.1) :
    physL (R.vec F₀.labs.1) (R.vec (ell F₀ 0)) (R.vec (ell F₀ (nper R F₀.labs.1 - 1))) (R.vec (ell F₀ 1)) <
      119 / 80 := by
  have hq' : 1 / 2 < q := by linarith
  have hnp := nper_pos F₀
  have hpi := Real.pi_gt_three
  obtain ⟨w, hmw, hwn, hfw, -⟩ := head_front hN hP hL hM hE hmin hq' hq1 F₀ hXY h0 hlong hcap hmid
  obtain ⟨-, hK⟩ := head_K hN hP hL hM hE hmin hq' hq1 F₀ hXY h0 hlong hcap hmid
  rcases hfr with hhalf | hone
  · obtain ⟨-, -, τ, -, -, -, -, -, -, -, -, -, -, -, -, -, hh, hlast⟩ :=
      head_data hN hP hL hM hmin F₀ hXY h0 hmw hwn hlong hcap hfw
    obtain ⟨hθτ, hθθ⟩ := hh hhalf
    rcases hK with ⟨-, rfl, hf1⟩ | hK
    · obtain ⟨hcos, hτπ⟩ := hlast rfl hf1
      have := ceiling hq hτπ hcos
      linarith
    · have := (row_window hN hP hL hM hE hmin hq hq1 F₀ hXY h0 hlong hcap hmid hK).2.1
      have := hθθ (by linarith)
      linarith
  · have hd5 := head_deg hN hP F₀ hXY h0 hlong
    have hd5' : (5 : ℝ) ≤ N.deg F₀.labs.1 := by exact_mod_cast hd5
    have hm1n : m + 1 < nper R F₀.labs.1 - 1 := by
      by_contra hc
      push Not at hc
      have := (strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)).antitone hc
      rw [hcap, hone] at this; linarith
    obtain ⟨b, s, τ, h, -, hb0, -, hs0, -, -, hsev, hh, hh3, -, htr, hsing, -, hlast⟩ :=
      head_data hN hP hL hM hmin F₀ hXY h0 hm1n (by omega) hlong hcap hone
    obtain ⟨hb, hs⟩ := hsing (by omega)
    have hsev' := hsev (by rw [hb]; norm_num)
    rw [← hs]
    rcases hK with ⟨-, rfl, hf1⟩ | hK
    · obtain ⟨hcos, hτπ⟩ := hlast rfl hf1
      have := ceiling hq hτπ hcos
      linarith
    · have hg := gain_of_transfer hs0 hb0.le hsev' hh hh3 htr
      rw [hb, gain_one] at hg
      have := (row_window hN hP hL hM hE hmin hq hq1 F₀ hXY h0 hlong hcap hmid hK).2.1
      linarith

end Net

end

end IdealPrime
