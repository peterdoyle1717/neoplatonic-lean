import FixedSep.CylCaps
import FixedSep.CylMeet

/-!
# (S1) for two cylinders

B3, Lemma T (ii): G1 spec `notes/g1-specs/2026-10-30-fixedsep-thincyl.md`; informal proof
`notes/b3-cylinder/lemma-T-ii.md` §8, Case B in vertex form. A cylinder `C` and a cylinder `C'` no thinner, both long;
every deep label of `C'` is a deep label of `C`, at the same heights.
-/

set_option autoImplicit false

namespace FixedSep.Topo

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart LatDev LatBand ConeChart DiscBound Deck Sweep
  NetDiscs LongCyl Kite
open scoped Real

variable {N : Net}

/-- Two classes of equal curvature, one inside the other: every cone point of the larger lies in the
smaller. -/
theorem cone_mem_of_sub (hdeg : ∀ v, N.deg v ≤ 6) {I J : Finset (Fin N.V)} (hJI : J ⊆ I)
    (hk : kappa N I = kappa N J) {v : Fin N.V} (hv : v ∈ I) (hd : N.deg v ≠ 6) : v ∈ J := by
  by_contra hvJ
  have hs : kappa N I = ∑ u ∈ I \ J, (6 - (N.deg u : ℤ)) + kappa N J := by
    unfold kappa
    exact (Finset.sum_sdiff hJI).symm
  have h0 : ∑ u ∈ I \ J, (6 - (N.deg u : ℤ)) = 0 := by linarith
  have hnn : ∀ u ∈ I \ J, (0 : ℤ) ≤ 6 - (N.deg u : ℤ) := fun u _ => by
    have := hdeg u
    omega
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 v (Finset.mem_sdiff.2 ⟨hv, hvJ⟩)
  omega

namespace CylJ

variable {σ σ' : ℤ × ℤ → Fin N.V} {c c' : ℤ × ℤ} {L₀ L₁ L₀' L₁' : ℤ}

theorem bandW_nonempty (hJ : CylJ N σ c L₀ L₁) : ∃ v, v ∈ bandW σ c L₀ L₁ := by
  have hM := hJ.M_pos
  have hL := hJ.long
  obtain ⟨w₀, hw₀, -⟩ := hJ.cyl.bot
  obtain ⟨i, hi⟩ := exists_ustep_cH_eq c
  have e : cH c (w₀ + (6 : ℤ) • ustep i) = L₀ + 6 * cStep c := by rw [cH_add, cH_zsmul, hw₀, hi]
  exact ⟨_, mem_lev_self (R := w₀ + (6 : ℤ) • ustep i) (by linarith) (by linarith)⟩

/-- **The band lies in one class.** A class separated by a set missing the band, and meeting the band,
contains the band. -/
theorem band_sub (hJ : CylJ N σ c L₀ L₁) {I X : Finset (Fin N.V)} (hI : IsSep N I X)
    (hX : ∀ v ∈ bandW σ c L₀ L₁, v ∉ X) {v : Fin N.V} (hv : v ∈ bandW σ c L₀ L₁) (hvI : v ∈ I) :
    bandW σ c L₀ L₁ ⊆ I := by
  have hN := hJ.tri.1
  have hM := hJ.M_pos
  have hL := hJ.long
  obtain ⟨R₀, a1, a2, rfl⟩ := mem_lev.1 hv
  intro u hu
  obtain ⟨R, b1, b2, rfl⟩ := mem_lev.1 hu
  refine band_all (lo := L₀ + 6 * cStep c) (hi := L₁ - 6 * cStep c) (by linarith)
    (fun R => σ R ∈ I) ?_ ⟨a1, a2⟩ ⟨b1, b2⟩ hvI
  intro P j p1 p2 p3 p4 hP
  obtain ⟨F, hF⟩ := hJ.exists_star (R := P) ⟨by linarith, by linarith⟩
  exact (hI.star_step hN hF j).1 hP (hX _ (mem_lev_self p3 p4))

/-- **The margin path across two cylinders.** If the band of `C'` misses the deep part of `C`, a cone
point at an end of `C` in a class separated by that band reaches the band of `C` inside the class. -/
theorem band_meet (hJ : CylJ N σ c L₀ L₁) (hJ' : CylJ N σ' c' L₀' L₁') {I : Finset (Fin N.V)}
    (hI : IsSep N I (bandW σ' c' L₀' L₁'))
    (hB : ∀ P, cylIn c L₀ L₁ 2 P → σ P ∉ bandW σ' c' L₀' L₁')
    {w : ℤ × ℤ} (hw : cH c w = L₀ ∨ cH c w = L₁) (hd : N.deg (σ w) ≠ 6) (ho : σ w ∈ I) :
    ∃ v ∈ bandW σ c L₀ L₁, v ∈ I := by
  have hN := hJ.tri.1
  have hM := hJ.M_pos
  have hL := hJ.long
  have key : ∀ k : Fin 6, (∀ j : ℕ, 1 ≤ j → j ≤ 6 → cylIn c L₀ L₁ 1 (w + (j : ℤ) • ustep k)) →
      (∀ j : ℕ, 2 ≤ j → j ≤ 6 → cylIn c L₀ L₁ 2 (w + (j : ℤ) • ustep k)) →
      σ (w + ((6 : ℕ) : ℤ) • ustep k) ∈ bandW σ c L₀ L₁ → ∃ v ∈ bandW σ c L₀ L₁, v ∈ I := by
    intro k h1 h2 h6
    refine ⟨_, h6, (hJ.chain hI w k 6 h1 fun j hj hmem => ?_).1 ho⟩
    rcases Nat.lt_or_ge j 2 with h | h
    · interval_cases j
      · simp only [Nat.cast_zero, zero_smul, add_zero] at hmem
        exact hd (hJ'.deg_W hmem)
      · obtain ⟨F, hF⟩ := hJ.exists_star (h1 1 le_rfl (by norm_num))
        have e : w + ((1 : ℕ) : ℤ) • ustep k + ustep (k + 3) = w := by
          rw [ustep_add_three]
          ext <;> simp
        have := hJ'.deg_of_adj_W (hF.mem (k + 3)) (hF.corner_center hN _) (hF.corner_left hN _) hmem
        rw [e] at this
        exact hd this
    · exact hB _ (h2 j h hj) hmem
  obtain ⟨i, hi⟩ := exists_ustep_cH_eq c
  rcases hw with hw | hw
  · have hlev : ∀ j : ℤ, cH c (w + j • ustep i) = L₀ + j * cStep c := fun j => by
      rw [cH_add, cH_zsmul, hw, hi]
    have h6 : cH c (w + ((6 : ℕ) : ℤ) • ustep i) = L₀ + 6 * cStep c := by rw [hlev]; push_cast; ring
    refine key i (fun j h1 h2 => ?_) (fun j h1 h2 => ?_) (mem_lev_self (by linarith) (by linarith))
    · have h1' : (1 : ℤ) ≤ j := by exact_mod_cast h1
      have h2' : (j : ℤ) ≤ 6 := by exact_mod_cast h2
      exact ⟨by rw [hlev]; nlinarith, by rw [hlev]; nlinarith⟩
    · have h1' : (2 : ℤ) ≤ j := by exact_mod_cast h1
      have h2' : (j : ℤ) ≤ 6 := by exact_mod_cast h2
      exact ⟨by rw [hlev]; nlinarith, by rw [hlev]; nlinarith⟩
  · have hi3 : cH c (ustep (i + 3)) = -cStep c := by rw [ustep_add_three, cH_neg_right, hi]
    have hlev : ∀ j : ℤ, cH c (w + j • ustep (i + 3)) = L₁ - j * cStep c := fun j => by
      rw [cH_add, cH_zsmul, hw, hi3]; ring
    have h6 : cH c (w + ((6 : ℕ) : ℤ) • ustep (i + 3)) = L₁ - 6 * cStep c := by
      rw [hlev]; push_cast; ring
    refine key (i + 3) (fun j h1 h2 => ?_) (fun j h1 h2 => ?_)
      (mem_lev_self (by linarith) (by linarith))
    · have h1' : (1 : ℤ) ≤ j := by exact_mod_cast h1
      have h2' : (j : ℤ) ≤ 6 := by exact_mod_cast h2
      exact ⟨by rw [hlev]; nlinarith, by rw [hlev]; nlinarith⟩
    · have h1' : (2 : ℤ) ≤ j := by exact_mod_cast h1
      have h2' : (j : ℤ) ≤ 6 := by exact_mod_cast h2
      exact ⟨by rw [hlev]; nlinarith, by rw [hlev]; nlinarith⟩

/-- Case B, the core: with `W' ⊆ Ia` and `W ⊆ Jb`, the class `Ja` of `C'` lies in `Ia`, so it holds
the cone point of `C` in `Ia`, whose margin path then meets `W ⊆ Jb`. -/
theorem caseB_core (hJ : CylJ N σ c L₀ L₁) (hJ' : CylJ N σ' c' L₀' L₁') (hdeg : ∀ v, N.deg v ≤ 6)
    (hC : N.connectedB = true) (hB : ∀ P, cylIn c L₀ L₁ 2 P → σ P ∉ bandW σ' c' L₀' L₁')
    (hWW : ∀ v ∈ bandW σ c L₀ L₁, v ∉ bandW σ' c' L₀' L₁')
    {Ia Ib Ja Jb : Finset (Fin N.V)}
    (hcov : ∀ v, v ∈ bandW σ c L₀ L₁ ∨ v ∈ Ia ∨ v ∈ Ib) (hdI : Disjoint Ia Ib)
    (hdIbW : Disjoint Ib (bandW σ c L₀ L₁)) (hsIb : IsSep N Ib (bandW σ c L₀ L₁))
    (hdJ : Disjoint Ja Jb) (hsJa : IsSep N Ja (bandW σ' c' L₀' L₁'))
    (hW'Ia : bandW σ' c' L₀' L₁' ⊆ Ia) (hWJb : bandW σ c L₀ L₁ ⊆ Jb)
    (hk : kappa N Ia = 6) (hk' : kappa N Ja = 6)
    {w : ℤ × ℤ} (hw : cH c w = L₀ ∨ cH c w = L₁) (hwd : N.deg (σ w) ≠ 6) (hwI : σ w ∈ Ia) :
    False := by
  have hcl : ∀ u x, u ∈ Ib ∩ Ja → N.adjB u x = true → x ∈ Ib ∩ Ja := by
    intro u x hu hux
    obtain ⟨g, hg, hug, hxg⟩ := FixedSep.Topo.exists_face_corner_of_adjB hux
    rw [Finset.mem_inter] at hu ⊢
    have h1 := hsIb u hu.1 g hg hug x hxg
    have h2 := hsJa u hu.2 g hg hug x hxg
    constructor
    · rcases h1 with h | h
      · exact h
      · exfalso
        rcases h2 with h' | h'
        · exact Finset.disjoint_left.1 hdJ h' (hWJb h)
        · exact hWW x h h'
    · rcases h2 with h | h
      · exact h
      · exfalso
        rcases h1 with h' | h'
        · exact Finset.disjoint_left.1 hdI (hW'Ia h) h'
        · exact hWW x h' h
  have hK : Ib ∩ Ja = ∅ := by
    by_contra hne
    have huniv := eq_univ_of_adj_closed hC (Finset.nonempty_iff_ne_empty.2 hne) hcl
    obtain ⟨v, hv⟩ := hJ.bandW_nonempty
    have : v ∈ Ib ∩ Ja := by rw [huniv]; exact Finset.mem_univ v
    exact Finset.disjoint_left.1 hdIbW (Finset.mem_inter.1 this).1 hv
  have hsub : Ja ⊆ Ia := by
    intro v hv
    rcases hcov v with h | h | h
    · exact absurd (hWJb h) (Finset.disjoint_left.1 hdJ hv)
    · exact h
    · have : v ∈ Ib ∩ Ja := Finset.mem_inter.2 ⟨h, hv⟩
      rw [hK] at this
      simp at this
  have hwJ : σ w ∈ Ja := cone_mem_of_sub hdeg hsub (by rw [hk, hk']) hwI hwd
  obtain ⟨v, hvW, hvJ⟩ := hJ.band_meet hJ' hsJa hB hw hwd hwJ
  exact Finset.disjoint_left.1 hdJ hvJ (hWJb hvW)

/-- **Case B is impossible.** The band of `C'` meets the deep part of `C`. -/
theorem caseB (hJ : CylJ N σ c L₀ L₁) (hJ' : CylJ N σ' c' L₀' L₁') (hdeg : ∀ v, N.deg v ≤ 6)
    (hC : N.connectedB = true) (hE : N.eulerB = true)
    (hB : ∀ P, cylIn c L₀ L₁ 2 P → σ P ∉ bandW σ' c' L₀' L₁') : False := by
  have hM := hJ.M_pos
  have hWW : ∀ v ∈ bandW σ c L₀ L₁, v ∉ bandW σ' c' L₀' L₁' := by
    intro v hv
    obtain ⟨R, h1, h2, rfl⟩ := mem_lev.1 hv
    exact hB R ⟨by linarith, by linarith⟩
  have hW'X : ∀ u ∈ bandW σ' c' L₀' L₁', u ∉ bandW σ c L₀ L₁ := fun u hu h => hWW u h hu
  obtain ⟨I₀, I₁, hcov, hd01, hdW0, hdW1, hs0, hs1, hk0, hk1, hbot, htop⟩ := hJ.lemmaJ hdeg hC hE
  obtain ⟨J₀, J₁, hcov', hd01', -, -, hs0', hs1', hk0', hk1', -, -⟩ := hJ'.lemmaJ hdeg hC hE
  obtain ⟨v, hv⟩ := hJ.bandW_nonempty
  obtain ⟨v', hv'⟩ := hJ'.bandW_nonempty
  obtain ⟨wb, hwb, hwbd⟩ := hJ.cyl.bot
  obtain ⟨wt, hwt, hwtd⟩ := hJ.cyl.top
  have hcov10 : ∀ u, u ∈ bandW σ c L₀ L₁ ∨ u ∈ I₁ ∨ u ∈ I₀ := fun u => by
    rcases hcov u with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  rcases (hcov v').resolve_left (hW'X v' hv') with h | h
  · have hIa := hJ'.band_sub hs0 hW'X hv' h
    rcases (hcov' v).resolve_left (hWW v hv) with g | g
    · exact caseB_core hJ hJ' hdeg hC hB hWW hcov hd01 hdW1 hs1 hd01'.symm hs1' hIa
        (hJ.band_sub hs0' hWW hv g) hk0 hk1' (Or.inl hwb) hwbd (hbot wb hwb hwbd)
    · exact caseB_core hJ hJ' hdeg hC hB hWW hcov hd01 hdW1 hs1 hd01' hs0' hIa
        (hJ.band_sub hs1' hWW hv g) hk0 hk0' (Or.inl hwb) hwbd (hbot wb hwb hwbd)
  · have hIa := hJ'.band_sub hs1 hW'X hv' h
    rcases (hcov' v).resolve_left (hWW v hv) with g | g
    · exact caseB_core hJ hJ' hdeg hC hB hWW hcov10 hd01.symm hdW0 hs0 hd01'.symm hs1' hIa
        (hJ.band_sub hs0' hWW hv g) hk1 hk1' (Or.inr hwt) hwtd (htop wt hwt hwtd)
    · exact caseB_core hJ hJ' hdeg hC hB hWW hcov10 hd01.symm hdW0 hs0 hd01' hs0' hIa
        (hJ.band_sub hs1' hWW hv g) hk1 hk0' (Or.inr hwt) hwtd (htop wt hwt hwtd)

/-- **Case A.** A deep point of `C` and a deep point of `C'` with one label: Lemma S carries every deep point
`Y'` of `C'` to a deep point `Y` of `C` with the same label and the same two heights (swapped if `C'` is
flipped). -/
theorem caseA (hJ : CylJ N σ c L₀ L₁) (hJ' : CylJ N σ' c' L₀' L₁') (hcc : ‖latZ c‖ ≤ ‖latZ c'‖)
    (hT : 4 + 2 * (√3 / 3) ≤ √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖))
    (hT' : ‖latZ c'‖ + 4 + 2 * (√3 / 3) ≤ √3 * ((L₁' : ℝ) - L₀') / (2 * ‖latZ c'‖))
    {P Q : ℤ × ℤ} (e0 : σ' Q = σ P) (hP : cylIn c L₀ L₁ 2 P) (hQ : cylIn c' L₀' L₁' 2 Q)
    {Y' : ℤ × ℤ} (hY' : cylIn c' L₀' L₁' 2 Y') {X : ℝ}
    (h0 : X < √3 * ((cH c' Y' : ℝ) - L₀') / (2 * ‖latZ c'‖))
    (h1 : X < √3 * ((L₁' : ℝ) - cH c' Y') / (2 * ‖latZ c'‖)) :
    ∃ Y, σ Y = σ' Y' ∧ cylIn c L₀ L₁ 2 Y ∧
      X < √3 * ((cH c Y : ℝ) - L₀) / (2 * ‖latZ c‖) ∧ X < √3 * ((L₁ : ℝ) - cH c Y) / (2 * ‖latZ c‖) := by
  obtain ⟨c'', L₀'', L₁'', k, hor, -, hrot, hL0, hL1, hcH, hmem, hov⟩ :=
    lemmaS hJ.tri hJ.cyl hJ'.cyl hJ'.hH hcc hT hT' e0 hP hQ
  have hgY : Q + rotZ k (P + rotZ (-k) (Y' - Q) - P) = Y' := by
    rw [add_sub_cancel_left, rotZ_neg_rotZ, add_sub_cancel]
  have hnorm : ‖latZ c‖ = ‖latZ c''‖ := by rw [← hrot, norm_latZ_rotZ]
  have hY'' : cylIn c'' L₀'' L₁'' 2 Y' ∧ X < √3 * ((cH c'' Y' : ℝ) - L₀'') / (2 * ‖latZ c''‖) ∧
      X < √3 * ((L₁'' : ℝ) - cH c'' Y') / (2 * ‖latZ c''‖) := by
    rcases hor with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨hY', h0, h1⟩
    · have e1 : ((cH (-c') Y' : ℤ) : ℝ) - ((-L₁' : ℤ) : ℝ) = (L₁' : ℝ) - cH c' Y' := by
        rw [cH_neg_left]; push_cast; ring
      have e2 : ((-L₀' : ℤ) : ℝ) - ((cH (-c') Y' : ℤ) : ℝ) = (cH c' Y' : ℝ) - L₀' := by
        rw [cH_neg_left]; push_cast; ring
      rw [e1, e2, latZ_neg, norm_neg]
      exact ⟨cylIn_flip hY', h1, h0⟩
  obtain ⟨hY2, hX0, hX1⟩ := hY''
  have hY : cylIn c L₀ L₁ 2 (P + rotZ (-k) (Y' - Q)) := (hmem 2 _).2 (by rw [hgY]; exact hY2)
  have e := hcH (P + rotZ (-k) (Y' - Q))
  rw [hgY] at e
  have f0 : ((cH c (P + rotZ (-k) (Y' - Q)) : ℤ) : ℝ) - L₀ = (cH c'' Y' : ℝ) - L₀'' := by
    have : cH c (P + rotZ (-k) (Y' - Q)) - L₀ = cH c'' Y' - L₀'' := by linarith
    exact_mod_cast this
  have f1 : (L₁ : ℝ) - ((cH c (P + rotZ (-k) (Y' - Q)) : ℤ) : ℝ) = (L₁'' : ℝ) - cH c'' Y' := by
    have : L₁ - cH c (P + rotZ (-k) (Y' - Q)) = L₁'' - cH c'' Y' := by linarith
    exact_mod_cast this
  refine ⟨P + rotZ (-k) (Y' - Q), ?_, hY, ?_, ?_⟩
  · have := hov _ hY
    rw [hgY] at this
    exact this.symm
  · rw [f0, hnorm]
    exact hX0
  · rw [f1, hnorm]
    exact hX1

/-- **(S1) for two cylinders.** `C'` no thinner than `C`, both long: every deep point `Y'` of `C'` has the label
of a deep point `Y` of `C`, and a lower bound on both heights of `Y'` in `C'` holds for both heights of `Y` in
`C`. -/
theorem s1 (hJ : CylJ N σ c L₀ L₁) (hJ' : CylJ N σ' c' L₀' L₁') (hdeg : ∀ v, N.deg v ≤ 6)
    (hC : N.connectedB = true) (hE : N.eulerB = true) (hcc : ‖latZ c‖ ≤ ‖latZ c'‖)
    (hT : 4 + 2 * (√3 / 3) ≤ √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖))
    (hT' : ‖latZ c'‖ + 4 + 2 * (√3 / 3) ≤ √3 * ((L₁' : ℝ) - L₀') / (2 * ‖latZ c'‖))
    {Y' : ℤ × ℤ} (hY' : cylIn c' L₀' L₁' 2 Y') {X : ℝ}
    (h0 : X < √3 * ((cH c' Y' : ℝ) - L₀') / (2 * ‖latZ c'‖))
    (h1 : X < √3 * ((L₁' : ℝ) - cH c' Y') / (2 * ‖latZ c'‖)) :
    ∃ Y, σ Y = σ' Y' ∧ cylIn c L₀ L₁ 2 Y ∧
      X < √3 * ((cH c Y : ℝ) - L₀) / (2 * ‖latZ c‖) ∧ X < √3 * ((L₁ : ℝ) - cH c Y) / (2 * ‖latZ c‖) := by
  by_cases hA : ∃ P, cylIn c L₀ L₁ 2 P ∧ σ P ∈ bandW σ' c' L₀' L₁'
  · obtain ⟨P, hP, hPW⟩ := hA
    obtain ⟨Q, q1, q2, e0⟩ := mem_lev.1 hPW
    have hM' := hJ'.M_pos
    exact hJ.caseA hJ' hcc hT hT' e0 hP ⟨by linarith, by linarith⟩ hY' h0 h1
  · exact (hJ.caseB hJ' hdeg hC hE fun P hP hPW => hA ⟨P, hP, hPW⟩).elim

end CylJ

end

end FixedSep.Topo
