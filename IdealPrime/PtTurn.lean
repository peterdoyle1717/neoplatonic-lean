import IdealPrime.HeadData

/-!
# Turning at a `P_t` head (second proof, nw3000 §2)

In the corner polygon at a head whose front ends in a half-unit side, the turns of one period sum to `2π`; the turns
at the cap's interior corners make up `τ`, and the physical angle `θ` at the tail is at most `τ` (`head_pt`). So the
angle `y` at the cap end and the angle `G` at any corner strictly between the cap end and the tail have
`y + G ≥ π + τ − θ ≥ π` (nw3000 §2, `G + y = π + τ − θ + κ + χ`).
-/

namespace IdealPrime

open Complex Finset FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn
open scoped Real

noncomputable section

namespace SampleData

variable {c : ℕ → ℂ} {κ : ℕ → ℤ} {n M : ℕ} (hd : SampleData c κ n M)
include hd

/-- Three physical angles after the first `i` turns: the other turns are nonnegative. -/
theorem three_angles {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < n) :
    π + dirFrom c 0 i ≤ physAt c i + physAt c j + physAt c k := by
  have hs := hd.turn_sum 0
  simp only [zero_add] at hs
  rw [← sum_range_add_sum_Ico _ (show i ≤ n by omega)] at hs
  have hsub : ({i, j, k} : Finset ℕ) ⊆ Ico i n := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rw [mem_Ico]; omega
  have hle := sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => (hd.turnAt_mem x).1
  rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega),
    sum_insert (by simp only [mem_singleton]; omega), sum_singleton] at hle
  have hdir : dirFrom c 0 i = ∑ x ∈ range i, turnAt c x := by simp only [dirFrom, zero_add]
  simp only [physAt]
  linarith

end SampleData

section Net

variable {N : Net} {R : RivinWitness N}

/-- **Turning at a `P_t` head.** At a head whose front's last side is `1/2`, the physical angle at the cap end plus
the physical angle at any corner `v` strictly between the cap end and the tail is at least `π`. -/
theorem head_turn (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec)
    (hM : N.maxDeg ≤ 6) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (h0 : fanB F₀ Y₀ 0 = 0) {m v : ℕ}
    (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) (hcap : fanB F₀ Y₀ (m + 1) = -3)
    (hmv : m + 1 < v) (hvn : v < nper R F₀.labs.1)
    (hhalf : fanB F₀ Y₀ (nper R F₀.labs.1 - 1) - fanB F₀ Y₀ (nper R F₀.labs.1) = 1 / 2) :
    π ≤ physL (R.vec F₀.labs.1) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) +
      physL (R.vec F₀.labs.1) (R.vec (ell F₀ v)) (R.vec (ell F₀ (v - 1))) (R.vec (ell F₀ (v + 1))) := by
  set X := F₀.labs.1 with hXdef
  set d := N.deg X with hddef
  have hvx : ell F₀ 0 ≠ X := (ell_ne_x F₀ 0).symm
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hvx
  obtain ⟨g, hd, hside, -, -, -, -⟩ := cusp_from hN hP hF F₀ Y₀ rfl hXY (by rw [h0])
  set c : ℕ → ℂ := fun j => cpt F₀ e₁ e₂ j - g with hc
  have hcj : ∀ j, c j = chart (R.vec X) e₁ e₂ (R.vec (ell F₀ j)) - g := fun j => rfl
  have hsd : ∀ i, ‖pside c i‖ = fanB F₀ Y₀ i - fanB F₀ Y₀ (i + 1) := fun i => by
    show ‖(cpt F₀ e₁ e₂ (i + 1) - g) - (cpt F₀ e₁ e₂ i - g)‖ = _
    rw [sub_sub_sub_cancel_right, hside i, fanB_drop F₀ hXY i]
  have hper := fanB_period F₀ hXY 0
  rw [zero_add, h0] at hper
  have hdeg : (d : ℝ) ≤ 6 := by exact_mod_cast (deg_le_maxDeg _).trans hM
  have hh : 5 / 2 ≤ ‖pside c 0‖ := by rw [hsd]; exact hlong
  have hcap' : ∑ k ∈ range (m + 1), ‖pside c k‖ = 3 := by
    rw [range_eq_Ico, sum_congr rfl fun k _ => hsd k, sum_Ico_drop _ (Nat.zero_le _), h0, hcap]; norm_num
  set n := nper R X with hndef
  have hn1 : 1 ≤ n := nper_pos F₀
  have hen : ell F₀ n = ell F₀ 0 := by have := ell_period F₀ 0; rwa [zero_add] at this
  have hen1 : ell F₀ (n + 1) = ell F₀ 1 := by have := ell_period F₀ 1; rwa [add_comm] at this
  have hθt : physAt c (n - 1) =
      physL (R.vec X) (R.vec (ell F₀ 0)) (R.vec (ell F₀ (n - 1))) (R.vec (ell F₀ 1)) :=
    physAt_eq_physL hF (R.null _) (R.null _) (R.null _) (ht_pos R (ell_ne_x F₀ (n - 1)).symm)
      (ht_pos R (ell_ne_x F₀ 0).symm) (ht_pos R (ell_ne_x F₀ 1).symm) (hcj (n - 1))
      (by rw [Nat.sub_add_cancel hn1, hcj, hen]) (by rw [show n - 1 + 2 = n + 1 by omega, hcj, hen1])
      (hd.pside_ne _) (hd.pside_ne _) (hd.physAt_mem _)
  have hθ : physAt c m = physL (R.vec X) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) :=
    physAt_eq_physL hF (R.null _) (R.null _) (R.null _) (ht_pos R (ell_ne_x F₀ m).symm)
      (ht_pos R (ell_ne_x F₀ (m + 1)).symm) (ht_pos R (ell_ne_x F₀ (m + 2)).symm) (hcj m) (hcj (m + 1))
      (hcj (m + 2)) (hd.pside_ne m) (hd.pside_ne (m + 1)) (hd.physAt_mem m)
  have hG : physAt c (v - 1) =
      physL (R.vec X) (R.vec (ell F₀ v)) (R.vec (ell F₀ (v - 1))) (R.vec (ell F₀ (v + 1))) :=
    physAt_eq_physL hF (R.null _) (R.null _) (R.null _) (ht_pos R (ell_ne_x F₀ (v - 1)).symm)
      (ht_pos R (ell_ne_x F₀ v).symm) (ht_pos R (ell_ne_x F₀ (v + 1)).symm) (hcj (v - 1))
      (by rw [Nat.sub_add_cancel (by omega : 1 ≤ v)]; exact hcj v) (by rw [show v - 1 + 2 = v + 1 by omega]; exact hcj _)
      (hd.pside_ne _) (hd.pside_ne _) (hd.physAt_mem _)
  have hpn : n = n - 1 + 1 := by omega
  have hp2 : ‖pside c (n - 1)‖ = 1 / 2 := by rw [hsd, Nat.sub_add_cancel hn1]; exact hhalf
  have hrest : ‖c (n - 1) - c (m + 1)‖ ≤ 5 / 2 := by
    have hle := SampleData.arc_le (c := c) (show m + 1 ≤ n - 1 by omega)
    rw [sum_congr rfl fun k _ => hsd k, sum_Ico_drop _ (show m + 1 ≤ n - 1 by omega), hcap] at hle
    have : fanB F₀ Y₀ (n - 1) = 1 / 2 - d := by rw [hper] at hhalf; linarith
    linarith
  have hpt := hd.head_pt hpn hh hcap' hp2 hrest
  have h3 := hd.three_angles (i := m) (j := v - 1) (k := n - 1) (by omega) (by omega) (by omega)
  rw [← hθ, ← hG]
  linarith

end Net

end

end IdealPrime
