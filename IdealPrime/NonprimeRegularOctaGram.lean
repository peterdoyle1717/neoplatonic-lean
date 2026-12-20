import FixedSep.Nondeg

/-! The opposite pairings of six equilateral ideal octahedron lifts. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg

set_option maxHeartbeats 800000 in
theorem ideal_octahedral_opposite_pairings (U V : Fin 3 → Fin 4 → ℝ) (d : Fin 3 → ℝ)
    (hU : ∀ i, mink (U i) (U i) = 0) (hV : ∀ i, mink (V i) (V i) = 0)
    (hd : ∀ i, 0 < d i) (hpair : ∀ i, mink (U i) (V i) = -d i)
    (hcross : ∀ i j, i ≠ j → mink (U i) (U j) = -1 ∧ mink (U i) (V j) = -1 ∧
      mink (V i) (U j) = -1 ∧ mink (V i) (V j) = -1) :
    ∀ i, d i = 2 := by
  let S i := U i+V i
  let D i := U i-V i
  let Δ i := det4 (D 0) (D 1) (D 2) (S i)
  let K := (2*d 0)*(2*d 1)*(2*d 2)
  have hK : 0 < K := by
    have h0 := hd 0
    have h1 := hd 1
    have h2 := hd 2
    dsimp [K]
    positivity
  have hDD (i : Fin 3) : mink (D i) (D i) = 2*d i := by
    have hu := hU i
    have hv := hV i
    have hp := hpair i
    simp only [mink,D,Pi.sub_apply] at hu hv hp ⊢
    linear_combination hu+hv-2*hp
  have hDD' (i j : Fin 3) (hij : i ≠ j) : mink (D i) (D j) = 0 := by
    obtain ⟨huu,huv,hvu,hvv⟩ := hcross i j hij
    simp only [mink,D,Pi.sub_apply] at huu huv hvu hvv ⊢
    linear_combination huu-huv-hvu+hvv
  have hDS (i j : Fin 3) : mink (D i) (S j) = 0 := by
    by_cases hij : i = j
    · subst j
      have hu := hU i
      have hv := hV i
      simp only [mink,D,S,Pi.sub_apply,Pi.add_apply] at hu hv ⊢
      linear_combination hu-hv
    · obtain ⟨huu,huv,hvu,hvv⟩ := hcross i j hij
      simp only [mink,D,S,Pi.sub_apply,Pi.add_apply] at huu huv hvu hvv ⊢
      linear_combination huu+huv-hvu-hvv
  have hSD (i j : Fin 3) : mink (S i) (D j) = 0 := (mink_comm _ _).trans (hDS j i)
  have hSS (i : Fin 3) : mink (S i) (S i) = -2*d i := by
    have hu := hU i
    have hv := hV i
    have hp := hpair i
    simp only [mink,S,Pi.add_apply] at hu hv hp ⊢
    linear_combination hu+hv+2*hp
  have hSS' (i j : Fin 3) (hij : i ≠ j) : mink (S i) (S j) = -4 := by
    obtain ⟨huu,huv,hvu,hvv⟩ := hcross i j hij
    simp only [mink,S,Pi.add_apply] at huu huv hvu hvv ⊢
    linear_combination huu+huv+hvu+hvv
  have hprod (i j : Fin 3) : Δ i*Δ j = -K*mink (S i) (S j) := by
    have h := gram_det (D 0) (D 1) (D 2) (S i) (D 0) (D 1) (D 2) (S j)
    change Δ i*Δ j = _ at h
    rw [h]
    simp only [hDD,hDD' 0 1 (by decide),hDD' 0 2 (by decide),hDD' 1 0 (by decide),
      hDD' 1 2 (by decide),hDD' 2 0 (by decide),hDD' 2 1 (by decide),hDS,hSD,
      FixedSep.Tests.det4_eq]
    simp [K,mul_assoc]
  have hsquare (i : Fin 3) : Δ i*Δ i = 2*d i*K := by
    rw [hprod,hSS]
    ring
  have hmix (i j : Fin 3) (hij : i ≠ j) : Δ i*Δ j = 4*K := by
    rw [hprod,hSS' i j hij]
    ring
  have hnonzero (i : Fin 3) : Δ i ≠ 0 := by
    intro he
    have h := hsquare i
    rw [he,zero_mul] at h
    exact (ne_of_gt (mul_pos (mul_pos (by norm_num) (hd i)) hK)) h.symm
  have h12 : Δ 1 = Δ 2 := mul_left_cancel₀ (hnonzero 0)
    ((hmix 0 1 (by decide)).trans (hmix 0 2 (by decide)).symm)
  have h02 : Δ 0 = Δ 2 := mul_left_cancel₀ (hnonzero 1)
    ((hmix 1 0 (by decide)).trans (hmix 1 2 (by decide)).symm)
  have hsame (i : Fin 3) : Δ i = Δ 2 := by
    fin_cases i
    · exact h02
    · exact h12
    · rfl
  intro i
  have hmul := (hsquare i).symm.trans (show Δ i*Δ i = 4*K by
    calc
      Δ i*Δ i = Δ 0*Δ 1 := congrArg₂ (· * ·)
        ((hsame i).trans h02.symm) ((hsame i).trans h12.symm)
      _ = 4*K := hmix 0 1 (by decide))
  have hdi := mul_right_cancel₀ hK.ne' hmul
  linarith only [hdi]

end IdealPrime.Nonprime
