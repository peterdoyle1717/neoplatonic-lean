import FixedSep.ConeChart

/-!
# The cone charts (C4d, part 2): coverage and the exact distance

Under part 1's `hcone` and `hret` at radius `R`, every point at flat distance less than `r` from the cone point `o`,
where `r + 1 + √3/3 ≤ R`, is `coneChart ζ` with `‖ζ‖^{d/6}` its flat distance (`exists_coneChart_eq`): a shortest path
from `o` lifts into the cone chart in steps shorter than `1/6` (`exists_coneChart_step`), through B1c's chart near `o`
and the centred lattice chart elsewhere. With `hemb`, `coneChart ζ` is at flat distance exactly `‖ζ‖^{d/6}`
(`edist_vtxPt_coneChart`). `exists_coneCoord` is E4's regular coordinate: `u₀` with `‖u₀‖ = r^p/p`.
-/

set_option autoImplicit false

namespace FixedSep.ConeChart

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart LatDev
open scoped Real

variable {N : Net}

/-- **The centred position inverted** on the open upper half-plane, in the centred window. -/
theorem exists_coneCen_eq {o : Fin N.V} (h3 : 3 ≤ N.deg o) (k : ℕ) {w : ℂ} (hw : 0 < w.im) :
    ∃ ζ : ℂ, coneCen N o k ζ = w ∧
      -(3 * π / N.deg o) < arg (ζ * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))) ∧
      arg (ζ * cexp (-(↑((2 * k + 1) * π / N.deg o) * I))) < 3 * π / N.deg o := by
  have hd : (3 : ℝ) ≤ N.deg o := by exact_mod_cast h3
  have hd0 : (0 : ℝ) < N.deg o := by linarith
  have hπ := Real.pi_pos
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have hα0 : 0 < arg w := by
    refine lt_of_le_of_ne (arg_nonneg_iff.2 hw.le) fun e => ?_
    have := (arg_eq_zero_iff.1 e.symm).2
    linarith
  have hαπ : arg w < π := arg_lt_pi_iff.2 (Or.inr hw.ne')
  have hs : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h3π : 3 * π / N.deg o ≤ π := by
    rw [div_le_iff₀ hd0]
    nlinarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 6 / N.deg o * (arg w - π / 2) := ⟨_, rfl⟩
  have hβ1 : -(3 * π / N.deg o) < β := by
    rw [hβ, show -(3 * π / N.deg o) = 6 / N.deg o * (-(π / 2)) by field_simp; ring]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hβ2 : β < 3 * π / N.deg o := by
    rw [hβ, show 3 * π / N.deg o = 6 / N.deg o * (π / 2) by field_simp; ring]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  refine ⟨↑(‖w‖ ^ (6 / (N.deg o : ℝ))) * cexp (↑(β + (2 * k + 1) * π / N.deg o) * I), ?_⟩
  have hrot : ↑(‖w‖ ^ (6 / (N.deg o : ℝ))) * cexp (↑(β + (2 * k + 1) * π / N.deg o) * I) *
      cexp (-(↑((2 * k + 1) * π / N.deg o) * I)) = ↑(‖w‖ ^ (6 / (N.deg o : ℝ))) * cexp (↑β * I) := by
    rw [mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  have harg : arg (↑(‖w‖ ^ (6 / (N.deg o : ℝ))) * cexp (↑(β + (2 * k + 1) * π / N.deg o) * I) *
      cexp (-(↑((2 * k + 1) * π / N.deg o) * I))) = β := by
    rw [hrot]
    exact arg_polar (Real.rpow_pos_of_pos hs _) (by linarith) (by linarith)
  refine ⟨?_, by rw [harg]; exact hβ1, by rw [harg]; exact hβ2⟩
  have hc : ((N.deg o : ℂ) / 6) = (((N.deg o : ℝ) / 6 : ℝ) : ℂ) := by push_cast; ring
  unfold coneCen
  rw [hrot, hc, polar_cpow (Real.rpow_nonneg hs.le _) (by linarith) (by linarith), I_mul_polar,
    ← Real.rpow_mul hs.le, show 6 / (N.deg o : ℝ) * ((N.deg o : ℝ) / 6) = 1 by field_simp,
    Real.rpow_one, show π / 2 + (N.deg o : ℝ) / 6 * β = arg w by rw [hβ]; field_simp; ring]
  exact norm_mul_exp_arg_mul_I w

/-- A point of height above `2/3` is within `√3/3` only of lattice points of row `≥ 1`. -/
theorem one_le_row_of_near' {w : ℂ} {v : ℤ × ℤ} (hw : 2 / 3 < crdB w)
    (hv : ‖w - latZ v‖ ≤ √3 / 3) : 1 ≤ v.2 := by
  have h3 : 0 < √3 := by positivity
  have hB := crdB_latZ v
  have him : |(w - latZ v).im| ≤ ‖w - latZ v‖ := abs_im_le_norm _
  have e : crdB w - crdB (latZ v) = 2 * (w - latZ v).im / √3 := by
    unfold crdB
    rw [sub_im]
    ring
  have h1 : 2 * (w - latZ v).im / √3 ≤ 2 / 3 := by
    rw [div_le_iff₀ h3]
    have := (abs_le.1 (him.trans hv)).2
    linarith
  have hlt : (0 : ℝ) < v.2 := by
    rw [← hB]
    linarith
  have : (0 : ℤ) < v.2 := by exact_mod_cast hlt
  omega

section Cover

variable {o : Fin N.V} {R : ℝ}

/-- **One lifting step** in the cone chart: within `1/6` of `coneChart ζ`, every point is
`coneChart ζ'` with `‖ζ'‖^{d/6}` at most `‖ζ‖^{d/6}` plus the step. -/
theorem exists_coneChart_step (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < R → devQuad N o k a b ≠ o) {ζ : ℂ}
    (hζ : ‖ζ‖ ^ ((N.deg o : ℝ) / 6) + 1 + √3 / 3 < R) {q : N.FlatPt}
    (hq : edist (coneChart N h.1 o ζ) q < ENNReal.ofReal (1 / 6)) :
    ∃ ζ' : ℂ, coneChart N h.1 o ζ' = q ∧
      ‖ζ'‖ ^ ((N.deg o : ℝ) / 6) ≤
        ‖ζ‖ ^ ((N.deg o : ℝ) / 6) + (edist (coneChart N h.1 o ζ) q).toReal := by
  have hL := h.2.1 o
  have h3 := h.2.2 o
  have hd : (3 : ℝ) ≤ N.deg o := by exact_mod_cast h3
  have hd0 : (0 : ℝ) < N.deg o := by linarith
  have hs3 : 0 < √3 := by positivity
  have hs3' : (5 / 3 : ℝ) < √3 := by nlinarith [sqrt3_mul_self]
  have hr0 : 0 ≤ ‖ζ‖ ^ ((N.deg o : ℝ) / 6) := Real.rpow_nonneg (norm_nonneg _) _
  have hfin : edist (coneChart N h.1 o ζ) q ≠ ⊤ := ne_top_of_lt hq
  have he0 : 0 ≤ (edist (coneChart N h.1 o ζ) q).toReal := ENNReal.toReal_nonneg
  have hle := edist_vtxPt_coneChart_le h hcone hret (ζ := ζ) (by linarith)
  rcases le_or_gt (‖ζ‖ ^ ((N.deg o : ℝ) / 6)) (2 / 3) with hsmall | hbig
  · -- near the cone point: B1c's chart
    have hoq : edist (N.vtxPt h.1 o) q < ENNReal.ofReal (√3 / 2) := by
      calc edist (N.vtxPt h.1 o) q
          ≤ edist (N.vtxPt h.1 o) (coneChart N h.1 o ζ) + edist (coneChart N h.1 o ζ) q :=
            edist_triangle _ _ _
        _ < ENNReal.ofReal (‖ζ‖ ^ ((N.deg o : ℝ) / 6)) + ENNReal.ofReal (1 / 6) :=
            ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle) hle hq
        _ = ENNReal.ofReal (‖ζ‖ ^ ((N.deg o : ℝ) / 6) + 1 / 6) :=
            (ENNReal.ofReal_add hr0 (by norm_num)).symm
        _ ≤ ENNReal.ofReal (√3 / 2) := ENNReal.ofReal_le_ofReal (by linarith)
    refine ⟨N.starChart o q, ?_, ?_⟩
    · rw [coneChart_eq_chartInv h (starChart_mem_ball h.1 hL h3 hoq)]
      exact chartInv_starChart h.1 hL h3 hoq
    · rw [norm_starChart_rpow h.1 hL h3 hoq]
      have ht := edist_triangle (N.vtxPt h.1 o) (coneChart N h.1 o ζ) q
      have h1 : edist (N.vtxPt h.1 o) (coneChart N h.1 o ζ) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
      calc (edist (N.vtxPt h.1 o) q).toReal
          ≤ (edist (N.vtxPt h.1 o) (coneChart N h.1 o ζ) + edist (coneChart N h.1 o ζ) q).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, hfin⟩) ht
        _ = (edist (N.vtxPt h.1 o) (coneChart N h.1 o ζ)).toReal +
              (edist (coneChart N h.1 o ζ) q).toReal := ENNReal.toReal_add h1 hfin
        _ ≤ _ := by
            have := ENNReal.toReal_le_of_le_ofReal hr0 hle
            linarith
  · -- away from the cone point: the centred lattice chart
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      rw [norm_zero, Real.zero_rpow (by positivity)] at hbig
      linarith
    obtain ⟨k, -, hmem⟩ := exists_chartSector h3 ζ
    obtain ⟨hb1, hb2⟩ := arg_cen_mem h3 hζ0 hmem
    have hq0 : 0 < π / N.deg o := by positivity
    have e3 : 3 * π / N.deg o = 3 * (π / N.deg o) := by ring
    have hlt3 : π / N.deg o < 3 * (π / N.deg o) := lt_mul_of_one_lt_left hq0 (by norm_num)
    have hcen := coneChart_eq_cen h k (by rw [e3]; exact (neg_lt_neg hlt3).trans_le hb1)
      (by rw [e3]; exact hb2.trans_lt hlt3)
    have hwn := norm_coneCen o k ζ
    have hwB := norm_le_crdB_coneCen h3 hζ0 hmem
    obtain ⟨v, hv⟩ := exists_latZ_near (coneCen N o k ζ)
    have hv1 := one_le_row_of_near' (by linarith) hv
    have hvn : ‖latZ v‖ ≤ ‖coneCen N o k ζ‖ + √3 / 3 := by
      have := norm_sub_norm_le (latZ v) (coneCen N o k ζ)
      rw [norm_sub_rev] at this
      linarith
    have hvi : v ∈ latInt (upDiscFaces R) := mem_latInt_upDisc hv1 (by linarith)
    have hφ := isLatChart_mono (isLatChart_up h hcone hret (k + N.deg o - 1))
      (upDiscFaces_subset_upFaces R)
    have hhop := hop_up h hcone hret (k + N.deg o - 1) hvi
    rw [hcen] at hq hfin ⊢
    obtain ⟨w', hw', hd⟩ := exists_latChart_eq_near h hφ hvi hhop
      (hq.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
    have hd' := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hd
    have him : 0 < w'.im := by
      have h1 : |(w' - coneCen N o k ζ).im| ≤ ‖w' - coneCen N o k ζ‖ := abs_im_le_norm _
      have h2 := (abs_le.1 h1).1
      have h4 : (edist (latChart h.1 (devLabel N o (k + N.deg o - 1)) (coneCen N o k ζ)) q).toReal
          < 1 / 6 := ENNReal.toReal_lt_of_lt_ofReal hq
      have h6 : √3 / 3 < (coneCen N o k ζ).im := by
        have h7 : crdB (coneCen N o k ζ) * √3 = 2 * (coneCen N o k ζ).im := by
          unfold crdB
          field_simp
        have h8 : 2 / 3 < crdB (coneCen N o k ζ) := by linarith
        nlinarith
      rw [sub_im] at h2
      linarith
    obtain ⟨ζ', hζ'w, h1', h2'⟩ := exists_coneCen_eq (o := o) h3 k him
    refine ⟨ζ', ?_, ?_⟩
    · rw [coneChart_eq_cen h k h1' h2', hζ'w, hw']
    · rw [← norm_coneCen o k ζ', hζ'w, ← hwn]
      have := norm_sub_norm_le w' (coneCen N o k ζ)
      linarith

/-- **Lifting a chain of short steps** into the cone chart. -/
theorem exists_coneChart_chain (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < R → devQuad N o k a b ≠ o) {ζ₀ : ℂ}
    (P : ℕ → N.FlatPt) (hP0 : P 0 = coneChart N h.1 o ζ₀) (n : ℕ)
    (hstep : ∀ i < n, edist (P i) (P (i + 1)) < ENNReal.ofReal (1 / 6))
    (hlen : ‖ζ₀‖ ^ ((N.deg o : ℝ) / 6) + ∑ i ∈ Finset.range n, (edist (P i) (P (i + 1))).toReal +
      1 + √3 / 3 < R) :
    ∃ ζ : ℂ, coneChart N h.1 o ζ = P n ∧
      ‖ζ‖ ^ ((N.deg o : ℝ) / 6) ≤
        ‖ζ₀‖ ^ ((N.deg o : ℝ) / 6) + ∑ i ∈ Finset.range n, (edist (P i) (P (i + 1))).toReal := by
  have key : ∀ m ≤ n, ∃ ζ : ℂ, coneChart N h.1 o ζ = P m ∧
      ‖ζ‖ ^ ((N.deg o : ℝ) / 6) ≤
        ‖ζ₀‖ ^ ((N.deg o : ℝ) / 6) + ∑ i ∈ Finset.range m, (edist (P i) (P (i + 1))).toReal := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨ζ₀, hP0.symm, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨ζ, hζ, hζd⟩ := ih (by omega)
      have hsum : ∑ i ∈ Finset.range m, (edist (P i) (P (i + 1))).toReal ≤
          ∑ i ∈ Finset.range n, (edist (P i) (P (i + 1))).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun _ _ _ => ENNReal.toReal_nonneg
      have hq : edist (coneChart N h.1 o ζ) (P (m + 1)) < ENNReal.ofReal (1 / 6) := by
        rw [hζ]
        exact hstep m (by omega)
      obtain ⟨ζ', hζ', hd⟩ := exists_coneChart_step h hcone hret (by linarith) hq
      refine ⟨ζ', hζ', ?_⟩
      rw [Finset.sum_range_succ]
      rw [hζ] at hd
      linarith
  exact key n le_rfl

/-- **Path lifting** into the cone chart: a path from `coneChart ζ₀` of length `L` with
`‖ζ₀‖^{d/6} + L + 1 + √3/3 < R` ends at `coneChart ζ` with `‖ζ‖^{d/6} ≤ ‖ζ₀‖^{d/6} + L`. -/
theorem exists_coneChart_path (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < R → devQuad N o k a b ≠ o) {ζ₀ : ℂ}
    {q : N.FlatPt} (γ : Path (coneChart N h.1 o ζ₀) q) (hfin : pathLength γ ≠ ⊤)
    (hlen : ‖ζ₀‖ ^ ((N.deg o : ℝ) / 6) + (pathLength γ).toReal + 1 + √3 / 3 < R) :
    ∃ ζ : ℂ, coneChart N h.1 o ζ = q ∧
      ‖ζ‖ ^ ((N.deg o : ℝ) / 6) ≤ ‖ζ₀‖ ^ ((N.deg o : ℝ) / 6) + (pathLength γ).toReal := by
  have hu : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous γ.continuous
  obtain ⟨δ, hδ, hδγ⟩ := EMetric.uniformContinuous_iff.1 hu (ENNReal.ofReal (1 / 6))
    (ENNReal.ofReal_pos.2 (by norm_num))
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  obtain ⟨t, ht⟩ : ∃ t : ℕ → unitInterval,
      t = fun i : ℕ => Set.projIcc 0 1 zero_le_one ((i : ℝ) / n) := ⟨_, rfl⟩
  have htm : Monotone t := by
    intro a b hab
    rw [ht]
    exact Set.monotone_projIcc _ (div_le_div_of_nonneg_right (Nat.cast_le.2 hab) hnR.le)
  have hstep : ∀ i, edist (γ (t i)) (γ (t (i + 1))) < ENNReal.ofReal (1 / 6) := by
    intro i
    apply hδγ
    refine lt_of_le_of_lt ?_ hn
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq, ht]
    calc ENNReal.ofReal |((Set.projIcc 0 1 zero_le_one ((i : ℝ) / n) : unitInterval) : ℝ) -
          (Set.projIcc 0 1 zero_le_one (((i + 1 : ℕ) : ℝ) / n) : unitInterval)|
        ≤ ENNReal.ofReal |(i : ℝ) / n - ((i + 1 : ℕ) : ℝ) / n| :=
          ENNReal.ofReal_le_ofReal (Set.abs_projIcc_sub_projIcc _)
      _ = (n : ENNReal)⁻¹ := by
          rw [show (i : ℝ) / n - ((i + 1 : ℕ) : ℝ) / n = -(1 / n) by push_cast; ring, abs_neg,
            abs_of_pos (by positivity), one_div, ENNReal.ofReal_inv_of_pos hnR,
            ENNReal.ofReal_natCast]
  have ht0 : t 0 = 0 := by
    rw [ht]
    simp only [Nat.cast_zero, zero_div]
    exact Set.projIcc_left _
  have htn : t n = 1 := by
    rw [ht]
    simp only [div_self hnR.ne']
    exact Set.projIcc_right _
  have hP0 : γ (t 0) = coneChart N h.1 o ζ₀ := by
    rw [ht0]
    exact γ.source
  have hsumR : ∑ i ∈ Finset.range n, (edist (γ (t i)) (γ (t (i + 1)))).toReal ≤
      (pathLength γ).toReal := by
    rw [← ENNReal.toReal_sum fun i _ => ne_top_of_lt (hstep i)]
    apply ENNReal.toReal_mono hfin
    calc ∑ i ∈ Finset.range n, edist (γ (t i)) (γ (t (i + 1)))
        = ∑ i ∈ Finset.range n, edist (γ (t (i + 1))) (γ (t i)) :=
          Finset.sum_congr rfl fun i _ => edist_comm _ _
      _ ≤ eVariationOn (⇑γ) Set.univ := eVariationOn.sum_le htm fun _ => Set.mem_univ _
      _ = pathLength γ := rfl
  obtain ⟨ζ, hζ, hζd⟩ := exists_coneChart_chain h hcone hret (fun i => γ (t i)) hP0 n
    (fun i _ => hstep i) (by linarith)
  refine ⟨ζ, ?_, by linarith⟩
  rw [hζ, htn]
  exact γ.target

/-- **Coverage with the exact distance**: when `r + 1 + √3/3 ≤ R`, every point at flat distance
`< r` from the cone point is `coneChart ζ` with `‖ζ‖^{d/6}` its flat distance. -/
theorem exists_coneChart_eq (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < R → devQuad N o k a b ≠ o) {r : ℝ}
    (hr : r + 1 + √3 / 3 ≤ R) {q : N.FlatPt} (hq : edist (N.vtxPt h.1 o) q < ENNReal.ofReal r) :
    ∃ ζ : ℂ, coneChart N h.1 o ζ = q ∧
      ‖ζ‖ ^ ((N.deg o : ℝ) / 6) = (edist (N.vtxPt h.1 o) q).toReal := by
  have hd0 : (0 : ℝ) < (N.deg o : ℝ) / 6 := by
    have : (0 : ℝ) < N.deg o := by exact_mod_cast deg_pos h.1 (h.2.1 o)
    positivity
  have hq' : edist (coneChart N h.1 o 0) q < ENNReal.ofReal r := by
    rwa [coneChart_zero h]
  obtain ⟨γ, hγ⟩ := exists_shortest_path (ne_top_of_lt hq')
  have hL : (pathLength γ).toReal < r := by
    rw [hγ]
    exact ENNReal.toReal_lt_of_lt_ofReal hq'
  obtain ⟨ζ, hζ, hζd⟩ := exists_coneChart_path h hcone hret γ (by rw [hγ]; exact ne_top_of_lt hq')
    (by rw [norm_zero, Real.zero_rpow hd0.ne']; linarith)
  rw [norm_zero, Real.zero_rpow hd0.ne', zero_add, hγ, coneChart_zero h] at hζd
  refine ⟨ζ, hζ, le_antisymm hζd ?_⟩
  have hle := edist_vtxPt_coneChart_le h hcone hret (ζ := ζ) (by
    have := ENNReal.toReal_lt_of_lt_ofReal hq
    linarith [Real.sqrt_nonneg 3])
  rw [hζ] at hle
  exact ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg (norm_nonneg _) _) hle

/-- **The exact distance** on the embedded cone disc: `d(o, coneChart ζ) = ‖ζ‖^{d/6}`. -/
theorem edist_vtxPt_coneChart (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : Set.InjOn (coneChart N h.1 o) (Metric.ball 0 (R ^ N.coneExp o))) {ζ : ℂ}
    (hζ : ‖ζ‖ ^ ((N.deg o : ℝ) / 6) + 1 + √3 / 3 < R) :
    edist (N.vtxPt h.1 o) (coneChart N h.1 o ζ) = ENNReal.ofReal (‖ζ‖ ^ ((N.deg o : ℝ) / 6)) := by
  have hL := h.2.1 o
  have hp := coneExp_pos h.1 hL
  have hs3 : 0 < √3 := by positivity
  have hret := devQuad_ne_of_injOn h hemb
  have hr0 : 0 ≤ ‖ζ‖ ^ ((N.deg o : ℝ) / 6) := Real.rpow_nonneg (norm_nonneg _) _
  have hle := edist_vtxPt_coneChart_le h hcone hret (ζ := ζ) (by linarith)
  obtain ⟨ζ', hζ', hn⟩ := exists_coneChart_eq h hcone hret (r := R - 1 - √3 / 3) (by linarith)
    (hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)))
  have hmem : ∀ ξ : ℂ, ‖ξ‖ ^ ((N.deg o : ℝ) / 6) < R → ξ ∈ Metric.ball (0 : ℂ) (R ^ N.coneExp o) := by
    intro ξ hξ
    rw [mem_ball_zero_iff, ← rpow_rpow_coneExp h.1 hL (norm_nonneg ξ)]
    exact Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hξ hp
  have hfin : edist (N.vtxPt h.1 o) (coneChart N h.1 o ζ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hn' : (edist (N.vtxPt h.1 o) (coneChart N h.1 o ζ)).toReal ≤ ‖ζ‖ ^ ((N.deg o : ℝ) / 6) :=
    ENNReal.toReal_le_of_le_ofReal hr0 hle
  have e := hemb (hmem ζ' (by rw [hn]; linarith)) (hmem ζ (by linarith)) hζ'
  rw [e] at hn
  rw [hn, ENNReal.ofReal_toReal hfin]

/-- **The regular coordinate of a point** of the flat ball (E4's `hu`): `u₀` with
`coneChart (p u₀)` the point and `‖u₀‖ = r^p/p`, `r` its flat distance from `o`. -/
theorem exists_coneCoord (h : N.IsTriSurface)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < R → devQuad N o k a b ≠ o) {r : ℝ}
    (hr : r + 1 + √3 / 3 ≤ R) {q : N.FlatPt} (hq : edist (N.vtxPt h.1 o) q < ENNReal.ofReal r) :
    ∃ u₀ : ℂ, coneChart N h.1 o (N.coneExp o * u₀) = q ∧
      ‖u₀‖ = (edist (N.vtxPt h.1 o) q).toReal ^ N.coneExp o / N.coneExp o := by
  have hL := h.2.1 o
  have hp := coneExp_pos h.1 hL
  obtain ⟨ζ, hζ, hn⟩ := exists_coneChart_eq h hcone hret hr hq
  refine ⟨ζ / N.coneExp o, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ (ofReal_ne_zero.2 hp.ne')]
    exact hζ
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, ← hn,
      rpow_rpow_coneExp h.1 hL (norm_nonneg ζ)]

end Cover

end

end FixedSep.ConeChart
