import IdealPrime.Anchor

/-!
# Every face of nonnegative defect has a unit edge, at `q > 1/2`

Second proof, package S, input to nw2920 §1: nw2720 §§2–4 at the lower bound `q > 1/2` (the plan's `q > 4/9`
input; `1/2` is what §2's six-site count uses). The first proof's cores and plane lemmas (`RangeCore`, `Anchor`)
are stated at `5/8 < q`; the lemmas here are the same statements and proofs with `1/2 < q`, which is all they use:
`mark_corner` needs `(1 − s)² < q` and `s² ≤ q` for `s ≤ 2/3`, `core4_real` needs
`q > 1 − 18s/5 + 4s² ≤ 17/45` on `[1/3, 2/3]`, the cap case `q ≤ 4/9`, and `plane_lt` mutual distances `> 1/√2`.
`face_plane` is `no_anchor`'s chart, for a face whose corner exceeds `5/2`. Then every corner is `< 107/36`
(`corner_lt_low`) and a face with no unit edge has negative defect (`unit_edge_low`).
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset
open scoped Real

noncomputable section

/-! ## The cores at `q > 1/2` -/


/-- The convex quadratic `R² + ρ² − 2ρd − q w²` on `0 ≤ ρ ≤ s w`, `w ≥ 1`: its corners. -/
theorem mark_corner_low {R ρ d s q w : ℝ} (hs1 : 1 / 3 ≤ s) (hs2 : s ≤ 2 / 3) (hq : 1 / 2 < q) (hw : 1 ≤ w)
    (hR0 : 0 ≤ R) (hρ0 : 0 ≤ ρ) (hR : R ≤ 1 - s) (hz : ρ ≤ s * w) (h : q * w ^ 2 ≤ R ^ 2 + ρ ^ 2 - 2 * ρ * d) :
    q ≤ R ^ 2 - 2 * s * d + s ^ 2 := by
  by_contra hlt; push Not at hlt
  have hw2 : 1 ≤ w ^ 2 := by nlinarith
  have hqw : q ≤ q * w ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hw2 (show 0 ≤ q by linarith)]
  have hR2 : R * R ≤ (1 - s) * (1 - s) := mul_le_mul hR hR hR0 (by linarith)
  have hss : s * s ≤ 2 / 3 * (2 / 3) := mul_le_mul hs2 hs2 (by linarith) (by norm_num)
  have hG0 : R ^ 2 - q * w ^ 2 < 0 := by nlinarith
  have hGs : R ^ 2 + s ^ 2 * w ^ 2 - 2 * s * w * d - q * w ^ 2 < 0 := by
    have hid : R ^ 2 + s ^ 2 * w ^ 2 - 2 * s * w * d - q * w ^ 2 =
        (w ^ 2 - w) * (s ^ 2 - q) + w * (R ^ 2 - 2 * s * d + s ^ 2 - q) + R ^ 2 * (1 - w) := by ring
    rw [hid]
    have h0 : 0 ≤ w ^ 2 - w := by nlinarith
    have h1 := mul_nonneg h0 (show 0 ≤ q - s ^ 2 by nlinarith)
    have h2 := mul_pos (show (0 : ℝ) < w by linarith) (show 0 < q - (R ^ 2 - 2 * s * d + s ^ 2) by linarith)
    have h3 := mul_nonneg (sq_nonneg R) (sub_nonneg.2 hw)
    linarith
  have hρ2 : ρ * ρ ≤ ρ * (s * w) := mul_le_mul_of_nonneg_left hz hρ0
  rcases le_total 0 (s * w - 2 * d) with hsl | hsl
  · have := mul_le_mul_of_nonneg_right hz hsl
    nlinarith
  · have := mul_nonneg hρ0 (neg_nonneg.2 hsl)
    nlinarith

/-- §4's final count: `4 s p > 1 − q`. -/
theorem core4_real_low {s h q d R : ℝ} (hs1 : 1 / 3 ≤ s) (hs2 : s ≤ 2 / 3) (hh : 29 / 10 ≤ h) (hq : 1 / 2 < q)
    (hR0 : 0 ≤ R) (hR : R ≤ 1 - s) (hmark : q ≤ R ^ 2 - 2 * s * d + s ^ 2) (hd1 : 2 * h - 5 - s ≤ d) : False := by
  have hs0 : 0 < s := by linarith
  have h2 : 2 * s * (2 * h - 5 - s) ≤ 2 * s * d := mul_le_mul_of_nonneg_left hd1 (by linarith)
  have hR2 : R * R ≤ (1 - s) * (1 - s) := mul_le_mul hR hR hR0 (by linarith)
  have hsh : s * (29 / 10) ≤ s * h := mul_le_mul_of_nonneg_left hh hs0.le
  have hss := mul_nonneg (show 0 ≤ s - 1 / 3 by linarith) (show 0 ≤ 2 / 3 - s by linarith)
  nlinarith

/-- **§4 core.** The anchor side runs from `Y` to `Z = Y + h e`; the mark `P₀ = Y + s e` is on it; `U`, `V` are the
marks before `Y` and after `Z`; `z0` is the vertex at mark `0`, of root `w`. -/
theorem core4_low {Y Z e U V z0 : ℂ} {s h q w : ℝ} (he : ‖e‖ = 1) (hZ : Z = Y + (h : ℂ) * e) (hs1 : 1 / 3 ≤ s)
    (hs2 : s ≤ 2 / 3) (hh : 29 / 10 ≤ h) (hq : 1 / 2 < q) (hw : 1 ≤ w)
    (hU : ‖U - Y‖ ≤ 1 - s) (hV : ‖V - Z‖ ≤ 3 - h + s) (hUV : ‖V - U‖ ≤ 2)
    (hz : ‖z0 - Y‖ ≤ s * w) (harm : q * w ^ 2 ≤ ‖U - z0‖ ^ 2)
    (hcz : 0 ≤ cross e (z0 - Y)) (hcu : 0 ≤ cross e (U - Y)) (hray : cross e (U - Y) = 0 → dot (U - Y) e ≤ 0)
    (hcap : cross (z0 - Y) (U - Y) < 0 → ‖z0 - U‖ + ‖z0 - Y‖ ≤ 1 - s) : False := by
  have hqw : q ≤ q * w ^ 2 := by
    have : 1 ≤ w ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ q by linarith)]
  by_cases hc : cross (z0 - Y) (U - Y) < 0
  · -- the cap beyond the chord `U Y` is too small
    have h1 := hcap hc
    have h2 : ‖U - z0‖ ≤ 2 / 3 := by rw [norm_sub_rev]; linarith [norm_nonneg (z0 - Y)]
    nlinarith [norm_nonneg (U - z0)]
  · push Not at hc
    set u := U - Y
    set z := z0 - Y
    have hcone := cone_dot he hcz hc hcu hray
    have hUz : ‖U - z0‖ ^ 2 = ‖u‖ ^ 2 + ‖z‖ ^ 2 - 2 * dot u z := by
      rw [show U - z0 = u - z by simp only [u, z]; ring, norm_sub_sq_dot]
    set R := ‖u‖
    set ρ := ‖z‖
    set d := dot u e
    have hR0 : 0 ≤ R := norm_nonneg _
    have hρ0 : 0 ≤ ρ := norm_nonneg _
    have hmark := mark_corner_low hs1 hs2 hq hw hR0 hρ0 hU hz (by linarith)
    -- the far mark `V`
    have hVe : 2 * h - 3 - s ≤ dot (V - Y) e := by
      have := (abs_dot_le he (V - Z)).1
      rw [show V - Y = (V - Z) + (h : ℂ) * e by rw [hZ]; ring, dot_add_left, dot_real_mul_left,
        dot_self_unit he]
      linarith
    have hUV' : dot (V - Y) e - d ≤ 2 := by
      have := (abs_dot_le he (V - U)).2
      have e1 : dot (V - U) e = dot (V - Y) e - d := by
        rw [show V - U = (V - Y) - u by simp only [u]; ring, dot_sub_left]
      linarith
    exact core4_real_low hs1 hs2 hh hq hR0 hU hmark (by linarith)

section MirrorLow

open ComplexConjugate

/-- `core4_low` read from the far end of the side: the conjugate configuration, traversed backwards. -/
theorem core4_mir_low {Y Z e U V z0 : ℂ} {s h q w : ℝ} (he : ‖e‖ = 1) (hZ : Z = Y + (h : ℂ) * e) (hs1 : 1 / 3 ≤ s)
    (hs2 : s ≤ 2 / 3) (hh : 29 / 10 ≤ h) (hq : 1 / 2 < q) (hw : 1 ≤ w)
    (hU : ‖U - Z‖ ≤ 1 - s) (hV : ‖V - Y‖ ≤ 3 - h + s) (hUV : ‖V - U‖ ≤ 2)
    (hz : ‖z0 - Z‖ ≤ s * w) (harm : q * w ^ 2 ≤ ‖U - z0‖ ^ 2)
    (hcz : 0 ≤ cross e (z0 - Z)) (hcu : 0 ≤ cross e (U - Z)) (hray : cross e (U - Z) = 0 → 0 ≤ dot (U - Z) e)
    (hcap : cross (U - Z) (z0 - Z) < 0 → ‖z0 - U‖ + ‖z0 - Z‖ ≤ 1 - s) : False := by
  refine core4_low (Y := conj Z) (Z := conj Y) (e := -conj e) (U := conj U) (V := conj V) (z0 := conj z0)
    (s := s) (h := h) (q := q) (w := w) ?_ ?_ hs1 hs2 hh hq hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [norm_neg, Complex.norm_conj, he]
  · rw [hZ]; simp only [map_add, map_mul, Complex.conj_ofReal]; ring
  · rw [norm_conj_sub]; exact hU
  · rw [norm_conj_sub]; exact hV
  · rw [norm_conj_sub]; exact hUV
  · rw [norm_conj_sub]; exact hz
  · rw [norm_conj_sub]; exact harm
  · rw [← map_sub, cross_mir]; exact hcz
  · rw [← map_sub, cross_mir]; exact hcu
  · rw [← map_sub, cross_mir, dot_mir]; intro h0; linarith [hray h0]
  · rw [← map_sub, ← map_sub, cross_conj]; simp only [norm_conj_sub, Complex.norm_conj]; intro hc
    exact hcap (by rw [cross_swap]; linarith)


end MirrorLow

section PlaneLow

set_option linter.unusedSectionVars false

variable {V : Type*} {z : V → ℂ} {H : V → ℝ} {n : ℕ → V} {yv zv : V}
  {b : ℕ → ℂ} {ρ iY iZ : ℕ} {e : ℂ} {h s q : ℝ}
  (hb : ConvexAround b (6 * ρ)) (hρ : 0 < ρ) (hstep : ∀ k, ‖b (k + 1) - b k‖ = 1 / ρ) (he : ‖e‖ = 1)
  (hYZ : iY < iZ) (hZM : iZ ≤ iY + 6 * ρ)
  (hside : ∀ k, iY ≤ k → k ≤ iZ → b k = b iY + ((((k : ℝ) - iY) / ρ : ℝ) : ℂ) * e)
  (hh : h = ((iZ : ℝ) - iY) / ρ) (hiY : (iY : ℝ) = 6 * ρ - ρ * s) (hs0 : 0 ≤ s) (hs1 : s < 1)
  (hq : 1 / 2 < q) (hq1 : q < 1)
  (hcont : ∀ j, Contains b (6 * ρ) (z (n j)))
  (hHq : ∀ j, q ≤ H (n j)) (hHn : ∀ j, H (n j) ≤ 1)
  (hne : ∀ i j, i % 6 ≠ j % 6 → n i ≠ n j)
  (hdist : ∀ i j, n i ≠ n j → q ≤ H (n i) * H (n j) * ‖z (n i) - z (n j)‖ ^ 2)
  (harmN : ∀ j i, H (n j) * H (n i) * ‖z (n j) - z (n i)‖ ^ 2 ≤ H (n i) * ‖b (ρ * j) - z (n i)‖ ^ 2)
  (hzY : z yv = b iY) (hzZ : z zv = b iZ) (hHY : 0 < H yv) (hHZ : 0 < H zv)
  (harmY : ∀ j, H (n j) * H yv * ‖z (n j) - z yv‖ ^ 2 ≤ H yv * ‖b (ρ * j) - z yv‖ ^ 2)
  (harmZ : ∀ j, H (n j) * H zv * ‖z (n j) - z zv‖ ^ 2 ≤ H zv * ‖b (ρ * j) - z zv‖ ^ 2)
  (hedge : ∀ j, H (n j) * H (n (j + 1)) * ‖z (n j) - z (n (j + 1))‖ ^ 2 ≤ 1)
include hb hρ hstep he hYZ hZM hside hh hiY hs0 hs1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY hHZ harmY
  harmZ hedge

theorem plane_iZ_low : (iZ : ℝ) = 6 * ρ - ρ * s + ρ * h := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  rw [hh, ← hiY]; field_simp; ring

/-- **The corner is `< 107/36`** (nw2720 §2, `core2`). -/
theorem plane_lt_low : h < 107 / 36 := by
  have hZ := side_Z hYZ hside hh
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hL : (((iY + 6 * ρ : ℕ) : ℝ) - iZ) / ρ = 6 - h := by
    rw [hh]; push_cast; field_simp; ring
  refine core2 he hZ (fun i : Fin 6 => z (n i)) (fun i => left_side hρ hYZ hside (hcont i))
    (fun i => ?_) (fun i j hij => ?_)
  · rw [← hL]
    exact hb.focal_le (fun j => focal_vertex hb hstep he hYZ hZM hside hh j) (hcont i)
  · have hn : n i ≠ n j := hne i j (by
      rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2]; exact fun h' => hij (Fin.ext h'))
    have h1 := hdist i j hn
    have hq0 : 0 < q := by linarith
    have hi0 : 0 ≤ H (n i) := by linarith [hHq i]
    have hHH : H (n i) * H (n j) ≤ 1 := by
      calc H (n i) * H (n j) ≤ 1 * 1 := mul_le_mul (hHn i) (hHn j) (by linarith [hHq j]) zero_le_one
        _ = 1 := by ring
    have : H (n i) * H (n j) * ‖z (n i) - z (n j)‖ ^ 2 ≤ ‖z (n i) - z (n j)‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hHH
    show 1 / 2 < ‖z (n i) - z (n j)‖ ^ 2
    linarith

/-- **No nonunit anchor, near side** (nw2720 §4, `core4_low`). -/
theorem plane_nfwd_low (hs1' : 1 / 3 ≤ s) (hs2' : s ≤ 2 / 3) (hh1 : 29 / 10 ≤ h) : False := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hlt := plane_lt_low hb hρ hstep he hYZ hZM hside hh hiY hs0 hs1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY
    hHZ harmY harmZ hedge
  have hiZ := plane_iZ_low hb hρ hstep he hYZ hZM hside hh hiY hs0 hs1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ
    hHY hHZ harmY harmZ hedge
  have hZ := side_Z hYZ hside hh
  have hq0 : 0 < q := by linarith
  -- positions: `5ρ < i_Y ≤ 6ρ`, `i_Z ≤ 9ρ`
  have p1 : ρ * 5 < iY := by
    have : ((ρ * 5 : ℕ) : ℝ) < iY := by push_cast; nlinarith
    exact_mod_cast this
  have p2 : iY ≤ ρ * 6 := by
    have : (iY : ℝ) ≤ ((ρ * 6 : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have p3 : ρ * 6 ≤ iZ := by
    have : ((ρ * 6 : ℕ) : ℝ) ≤ iZ := by push_cast; nlinarith
    exact_mod_cast this
  have p4 : iZ ≤ ρ * 9 := by
    have : (iZ : ℝ) ≤ ((ρ * 9 : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  obtain ⟨w, hw1, hwH, -⟩ := exists_root hq0 (hHq 6) (hHn 6)
  have hd56 := hdist 5 6 (hne 5 6 (by norm_num))
  refine core4_low (Y := b iY) (Z := b iZ) (e := e) (U := b (ρ * 5)) (V := b (ρ * 9)) (z0 := z (n 6)) (s := s)
    (h := h) (q := q) (w := w) he hZ hs1' hs2' hh1 hq hw1 ?_ ?_ ?_ ?_ ?_ (left_side hρ hYZ hside (hcont 6))
    (left_side hρ hYZ hside (hb.contains_vertex _)) ?_ ?_
  · rw [norm_sub_rev]; refine (arc_le hstep p1.le).trans_eq ?_
    rw [hiY]; push_cast; field_simp; ring
  · refine (arc_le hstep p4).trans_eq ?_
    rw [hiZ]; push_cast; field_simp; ring
  · have := arc_le (b := b) hstep (show ρ * 9 ≤ ρ * 11 by omega)
    rw [show ρ * 11 = ρ * 5 + 6 * ρ by ring, hb.periodic] at this
    refine (norm_sub_rev _ _).le.trans (this.trans_eq ?_)
    push_cast; field_simp; ring
  · have h6 := harmY 6
    rw [hzY, side_sub_Y he hside p2 p3] at h6
    have hs6 : ((ρ * 6 : ℕ) : ℝ) - iY = ρ * s := by rw [hiY]; push_cast; ring
    rw [hs6, mul_div_cancel_left₀ _ hρ'.ne'] at h6
    exact arm_one hHY hwH (by linarith) hs0 h6
  · exact arm_two hd56 (harmN 5 6) hwH
  · intro hc
    by_contra hpos; push Not at hpos
    have hle := (abs_dot_le he (b (ρ * 5) - b iY)).2
    have hU : ‖b (ρ * 5) - b iY‖ < h := by
      rw [norm_sub_rev]; refine (arc_le hstep p1.le).trans_lt ?_
      rw [hiY]; push_cast; field_simp; nlinarith
    exact absurd (ray_fwd hb hρ he hYZ hside hh p1 (by omega) hU hc) (not_le.2 hpos)
  · intro hc
    have := cap_focal (hcont 6) p1 (by rw [orient_end]; exact hc)
    rw [arc_eq hstep p1.le] at this
    rw [norm_sub_rev (z (n 6)) (b iY)] at this ⊢
    refine this.trans_eq ?_
    rw [hiY]; push_cast; field_simp; ring



/-- **No nonunit anchor, far side** (nw2720 §4 mirrored, `core4_mir_low`); `ℓ = ⌊h − s⌋ = 2`. -/
theorem plane_nmir_low {s' : ℝ} {ℓ : ℕ} (hr : h - s = ℓ + s') (hs1' : 1 / 3 ≤ s') (hs2' : s' ≤ 2 / 3)
    (hh1 : 29 / 10 ≤ h) : False := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hlt := plane_lt_low hb hρ hstep he hYZ hZM hside hh hiY hs0 hs1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY
    hHZ harmY harmZ hedge
  have hiZ := plane_iZ_low hb hρ hstep he hYZ hZM hside hh hiY hs0 hs1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ
    hHY hHZ harmY harmZ hedge
  have hl : ℓ = 2 := by
    have a : (1 : ℝ) < ℓ := by linarith
    have c : (ℓ : ℝ) < 3 := by linarith
    have : 1 < ℓ := by exact_mod_cast a
    have : ℓ < 3 := by exact_mod_cast c
    omega
  subst hl
  push_cast at hr
  have hZ := side_Z hYZ hside hh
  have hq0 : 0 < q := by linarith
  have p1 : ρ * 5 < iY := by
    have : ((ρ * 5 : ℕ) : ℝ) < iY := by push_cast; nlinarith
    exact_mod_cast this
  have p2 : iY ≤ ρ * 8 := by
    have : (iY : ℝ) ≤ ((ρ * 8 : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have p3 : ρ * 8 ≤ iZ := by
    have : ((ρ * 8 : ℕ) : ℝ) ≤ iZ := by push_cast; rw [hiZ]; nlinarith
    exact_mod_cast this
  have p4 : iZ < ρ * 9 := by
    have : (iZ : ℝ) < ((ρ * 9 : ℕ) : ℝ) := by push_cast; rw [hiZ]; nlinarith
    exact_mod_cast this
  have aU : (((ρ * 9 : ℕ) : ℝ) - iZ) / ρ = 1 - s' := div_rho hρ' (by push_cast; rw [hiZ]; linear_combination (-(ρ : ℝ)) * hr)
  have aV : ((iY : ℝ) - ((ρ * 5 : ℕ) : ℝ)) / ρ = 1 - s := div_rho hρ' (by push_cast; rw [hiY]; ring)
  obtain ⟨w, hw1, hwH, -⟩ := exists_root hq0 (hHq 8) (hHn 8)
  refine core4_mir_low (Y := b iY) (Z := b iZ) (e := e) (U := b (ρ * 9)) (V := b (ρ * 5)) (z0 := z (n 8)) (s := s')
    (h := h) (q := q) (w := w) he hZ hs1' hs2' hh1 hq hw1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (arc_le hstep p4.le).trans_eq aU
  · rw [norm_sub_rev]; have := arc_le hstep p1.le; rw [aV] at this; linarith
  · have := arc_le (b := b) hstep (show ρ * 9 ≤ ρ * 11 by omega)
    rw [show ρ * 11 = ρ * 5 + 6 * ρ by ring, hb.periodic] at this
    refine this.trans_eq ?_
    push_cast; field_simp; ring
  · have h8 := harmZ 8
    rw [hzZ, side_sub_Z he hYZ hside hh p2 p3] at h8
    have c : (((ρ * 8 : ℕ) : ℝ) - iY) / ρ = 2 + s := div_rho hρ' (by push_cast; rw [hiY]; ring)
    rw [c, show h - (2 + s) = s' by linarith] at h8
    exact arm_one hHZ hwH (by linarith) (by linarith) h8
  · exact arm_two (hdist 9 8 (hne 9 8 (by norm_num))) (harmN 9 8) hwH
  · rw [cross_Z hZ]; exact left_side hρ hYZ hside (hcont 8)
  · rw [cross_Z hZ]; exact left_side hρ hYZ hside (hb.contains_vertex _)
  · intro hc
    refine ray_bwd hb hρ he hYZ hside hh p4 (by omega) ?_ hc
    refine (arc_le hstep p4.le).trans_lt ?_
    rw [aU]; linarith
  · intro hc
    have := cap_focal (hcont 8) p4 hc
    rw [arc_eq hstep p4.le, aU] at this
    rw [norm_sub_rev (z (n 8)) (b iZ)] at this ⊢
    linarith


end PlaneLow

/-! ## The chart at a face -/

section FacePlane

variable {N : Net} {R : RivinWitness N}

/-- **The chart at a face with a corner `> 5/2`** (`no_anchor`'s chart): the vertex has degree six and the face's
opposite side is the side `Y Z` of the sampled polygon, of length the corner `h`, with all the data of the plane
lemmas; a nonunit side of length 2 or 3 puts its end at fractional part `∈ [1/3, 2/3]`. -/
theorem face_plane (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    {t : Fin N.V × Fin N.V × Fin N.V} (htT : t ∈ R.T) (i : ℕ) {h : ℝ}
    (hhdef : (tlam R t (i + 1) : ℝ) / ((tlam R t i : ℝ) * tlam R t (i + 2)) = h) (hbig : 5 < 2 * h) :
    ∃ (z : Fin N.V → ℂ) (H : Fin N.V → ℝ) (n : ℕ → Fin N.V) (yv zv : Fin N.V) (b : ℕ → ℂ) (ρ iY iZ : ℕ) (e : ℂ)
      (s : ℝ), ConvexAround b (6 * ρ) ∧ 0 < ρ ∧ (∀ k, ‖b (k + 1) - b k‖ = 1 / ρ) ∧ ‖e‖ = 1 ∧ iY < iZ ∧
      iZ ≤ iY + 6 * ρ ∧ (∀ k, iY ≤ k → k ≤ iZ → b k = b iY + ((((k : ℝ) - iY) / ρ : ℝ) : ℂ) * e) ∧
      h = ((iZ : ℝ) - iY) / ρ ∧ (iY : ℝ) = 6 * ρ - ρ * s ∧ 0 ≤ s ∧ s < 1 ∧
      (∀ j, Contains b (6 * ρ) (z (n j))) ∧ (∀ j, q ≤ H (n j)) ∧ (∀ j, H (n j) ≤ 1) ∧
      (∀ i j, i % 6 ≠ j % 6 → n i ≠ n j) ∧
      (∀ i j, n i ≠ n j → q ≤ H (n i) * H (n j) * ‖z (n i) - z (n j)‖ ^ 2) ∧
      (∀ j i, H (n j) * H (n i) * ‖z (n j) - z (n i)‖ ^ 2 ≤ H (n i) * ‖b (ρ * j) - z (n i)‖ ^ 2) ∧
      z yv = b iY ∧ z zv = b iZ ∧ 0 < H yv ∧ 0 < H zv ∧
      (∀ j, H (n j) * H yv * ‖z (n j) - z yv‖ ^ 2 ≤ H yv * ‖b (ρ * j) - z yv‖ ^ 2) ∧
      (∀ j, H (n j) * H zv * ‖z (n j) - z zv‖ ^ 2 ≤ H zv * ‖b (ρ * j) - z zv‖ ^ 2) ∧
      (∀ j, H (n j) * H (n (j + 1)) * ‖z (n j) - z (n (j + 1))‖ ^ 2 ≤ 1) ∧
      (2 ≤ tlam R t i → tlam R t i ≤ 3 → 1 / 3 ≤ s ∧ s ≤ 2 / 3) ∧
      (2 ≤ tlam R t (i + 2) → tlam R t (i + 2) ≤ 3 →
        ∃ (ℓ : ℕ) (s' : ℝ), h - s = ℓ + s' ∧ 1 / 3 ≤ s' ∧ s' ≤ 2 / 3) := by
  set F : TFace R := TFace.ofT t htT i with hFdef
  have hA0 := tlam_pos R htT i
  have hB0 := tlam_pos R htT (i + 2)
  have hC0 := tlam_pos R htT (i + 1)
  -- the face and its chart
  obtain ⟨x, hx⟩ : ∃ x, F.labs.1 = x := ⟨_, rfl⟩
  have hyx : F.labs.2.1 ≠ x := by rw [← hx]; exact (ell_ne_x F 0).symm
  have hell1 : ell F 1 = F.labs.2.2 := (fseq_far F 0).symm
  have hzx : F.labs.2.2 ≠ x := by rw [← hx, ← hell1]; exact (ell_ne_x F 1).symm
  have hlX : R.lab F.pts.1 = x := F.lab_pts.1.trans hx
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hyx
  obtain ⟨Y₀, hXY, h0, h1⟩ := exists_aligned F
  obtain ⟨g, hd, -, hstep, -, hcon, harm⟩ := cusp_from hN hP hF F Y₀ hx hXY h0
  have hρ := rhoF_pos F hXY
  have hκ := kposD_eq F hXY
  have hdrop : fanB F Y₀ 0 - fanB F Y₀ 1 =
      (tlam R t (i + 1) : ℝ) / ((tlam R t i : ℝ) * tlam R t (i + 2)) := face_drop F hXY
  have hc0 : (fun j => cpt F e₁ e₂ j - g) 0 = chart (R.vec x) e₁ e₂ (R.vec F.labs.2.1) - g := by
    simp only [cpt, hx]; rfl
  have hc1 : (fun j => cpt F e₁ e₂ j - g) 1 = chart (R.vec x) e₁ e₂ (R.vec F.labs.2.2) - g := by
    simp only [cpt, hx, hell1]
  generalize (fun j => cpt F e₁ e₂ j - g) = c at hd hstep hcon harm hc0 hc1
  generalize kposD F Y₀ = κ at hd hstep hcon harm hκ
  generalize rhoF F = ρ at hd hstep hcon harm hκ hρ
  generalize hsdef : fanB F Y₀ 0 = s at h0 h1 hκ hdrop
  rw [hhdef] at hdrop
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hAr : (0 : ℝ) < tlam R t i := by exact_mod_cast hA0
  have hBr : (0 : ℝ) < tlam R t (i + 2) := by exact_mod_cast hB0
  -- positions
  set nn := nper R x
  have hb := hd.convexAround
  have hM0 := hb.pos
  have hdeg1 : 1 ≤ N.deg x := Nat.pos_of_ne_zero fun h' => by rw [h', zero_mul] at hM0; exact lt_irrefl 0 hM0
  have hkn : κ nn = κ 0 + ((N.deg x * ρ : ℕ) : ℤ) := by have := hd.kper 0; rwa [zero_add] at this
  have hkn1 : κ (nn + 1) = κ 1 + ((N.deg x * ρ : ℕ) : ℤ) := by have := hd.kper 1; rwa [add_comm 1 nn] at this
  have hk0 := hκ 0
  have hk1 := hκ 1
  rw [hsdef] at hk0
  have hdegr : (1 : ℝ) ≤ N.deg x := by exact_mod_cast hdeg1
  have hnn0 : 0 ≤ κ nn := by
    have : (0 : ℝ) ≤ (κ nn : ℝ) := by
      rw [hkn]; push_cast; rw [hk0]
      nlinarith [mul_pos hρ' (sub_pos.2 h1), mul_le_mul_of_nonneg_right hdegr hρ'.le]
    exact_mod_cast this
  have hmono := hd.mono nn
  have hnn1 : 0 ≤ κ (nn + 1) := le_trans hnn0 hmono.le
  obtain ⟨iY, hiY⟩ : ∃ iY : ℕ, (iY : ℤ) = κ nn := ⟨_, Int.toNat_of_nonneg hnn0⟩
  obtain ⟨iZ, hiZ⟩ : ∃ iZ : ℕ, (iZ : ℤ) = κ (nn + 1) := ⟨_, Int.toNat_of_nonneg hnn1⟩
  have hYZ : iY < iZ := by omega
  have hZM : iZ ≤ iY + N.deg x * ρ := by
    have := hd.strictMono.monotone (show nn + 1 ≤ nn + nn by have := hd.pos; omega)
    have h2 := hd.kper nn
    push_cast at h2 ⊢; omega
  have hiYr : (iY : ℝ) = (κ nn : ℝ) := by exact_mod_cast hiY
  have hiZr : (iZ : ℝ) = (κ (nn + 1) : ℝ) := by exact_mod_cast hiZ
  have hcY : sample c κ iY = c 0 := by
    have := hd.sample_corner nn hnn0
    rw [show (κ nn).toNat = iY by omega] at this
    rw [this]; have := hd.cper 0; rwa [zero_add] at this
  have hcZ : sample c κ iZ = c 1 := by
    have := hd.sample_corner (nn + 1) hnn1
    rw [show (κ (nn + 1)).toNat = iZ by omega] at this
    rw [this]; have := hd.cper 1; rwa [add_comm 1 nn] at this
  have hlin : ∀ k, iY ≤ k → k ≤ iZ → sample c κ k = sample c κ iY +
      ((((k : ℝ) - iY) / ((iZ : ℝ) - iY) : ℝ) : ℂ) * (sample c κ iZ - sample c κ iY) := by
    intro k hk1 hk2
    rw [hd.sample_eq nn k (by omega) (by omega), hcY, hcZ, onSide]
    have e1 := hd.cper 0
    have e2 := hd.cper 1
    rw [zero_add] at e1; rw [add_comm 1 nn] at e2
    rw [e1, e2]; congr 2
    simp only [tpar]; rw [hiYr, hiZr]; push_cast; ring
  obtain ⟨e, he, hside⟩ := exists_dir hρ hstep hYZ hlin
  have hh : h = ((iZ : ℝ) - iY) / ρ := by
    rw [hiYr, hiZr, hkn, hkn1]; push_cast; rw [hk0, hk1, ← hdrop]
    rw [eq_div_iff hρ'.ne']; ring
  -- degree six
  have hdeg : N.deg x = 6 := by
    have a := arc_le hstep hZM
    rw [hb.periodic iY, norm_sub_rev, side_norm hYZ he hside hh, le_div_iff₀ hρ'] at a
    have hh' : h * ρ = (iZ : ℝ) - iY := by rw [hh]; field_simp
    push_cast at a
    have h2 : 2 * h ≤ N.deg x := by
      by_contra hc; push Not at hc; nlinarith
    have hle : N.deg x ≤ 6 := (deg_le_maxDeg x).trans hM
    have h5 : (5 : ℝ) < N.deg x := by linarith
    have : 5 < N.deg x := by exact_mod_cast h5
    omega
  rw [hdeg] at hb hcon hZM
  have hiY6 : (iY : ℝ) = 6 * ρ - ρ * s := by
    rw [hiYr, hkn, hdeg]; push_cast; rw [hk0]; ring
  -- the chart data
  have hX : R.lab F.pts.1 = x := hlX
  set n : ℕ → Fin N.V := fun j => N.linkIter x (R.lab Y₀) j with hndef
  have hn_arc : ∀ j, (n j, n (j + 1)) ∈ N.linkArcs x := fun j => by
    have := line_arc (R := R) hN hXY j; rwa [hX] at this
  have hnx : ∀ j, n j ≠ x := fun j => ((ne_of_mem_linkArcs hN (hn_arc j)).1).symm
  have hper : ∀ j, n (j + 6) = n j := fun j => by
    have := line_period (R := R) hN hXY (by rw [hX]; exact hL x) (by rw [hX]; exact hdeg) j
    rwa [hX] at this
  have hne : ∀ i j, i % 6 ≠ j % 6 → n i ≠ n j := fun i j hij => by
    have := line_ne (R := R) hN hXY (by rw [hX]; exact hL x) (by rw [hX]; exact hdeg) hij
    rwa [hX] at this
  set z : Fin N.V → ℂ := fun v => chart (R.vec x) e₁ e₂ (R.vec v) - g with hzdef
  set H : Fin N.V → ℝ := fun v => ht (R.vec x) (R.vec v) with hHdef
  have hmk : ∀ u v, u ≠ x → v ≠ x → -mink (R.vec u) (R.vec v) = H u * H v * ‖z u - z v‖ ^ 2 := by
    intro u v hu hv
    rw [hF.neg_mink_chart (R.null u) (R.null v) (ht_pos R hu).ne' (ht_pos R hv).ne']
    simp only [hzdef, hHdef, sub_sub_sub_cancel_right]
  have hH := hingeCmp_of_poly hP
  have hHq : ∀ j, q ≤ H (n j) := fun j => hmin (n j) x (hnx j)
  have hHn : ∀ j, H (n j) ≤ 1 := fun j => by
    have := edge_upper hH hN (hL x) (dedges_of_mem_linkArcs (hn_arc j)).1 (by rw [hdeg]; norm_num)
    simp only [hHdef, ht]; rw [mink_comm]; exact this
  have hdist : ∀ i j, n i ≠ n j → q ≤ H (n i) * H (n j) * ‖z (n i) - z (n j)‖ ^ 2 := fun i j hij => by
    rw [← hmk _ _ (hnx i) (hnx j)]; exact hmin _ _ hij
  have harmN : ∀ j i, H (n j) * H (n i) * ‖z (n j) - z (n i)‖ ^ 2 ≤ H (n i) * ‖sample c κ (ρ * j) - z (n i)‖ ^ 2 :=
    fun j i => by rw [← hmk _ _ (hnx j) (hnx i)]; exact harm j (n i) (hnx i)
  have harmY : ∀ j, H (n j) * H F.labs.2.1 * ‖z (n j) - z F.labs.2.1‖ ^ 2 ≤
      H F.labs.2.1 * ‖sample c κ (ρ * j) - z F.labs.2.1‖ ^ 2 :=
    fun j => by rw [← hmk _ _ (hnx j) hyx]; exact harm j _ hyx
  have harmZ : ∀ j, H (n j) * H F.labs.2.2 * ‖z (n j) - z F.labs.2.2‖ ^ 2 ≤
      H F.labs.2.2 * ‖sample c κ (ρ * j) - z F.labs.2.2‖ ^ 2 :=
    fun j => by rw [← hmk _ _ (hnx j) hzx]; exact harm j _ hzx
  have hedge : ∀ j, H (n j) * H (n (j + 1)) * ‖z (n j) - z (n (j + 1))‖ ^ 2 ≤ 1 := fun j => by
    have hd' := (dedges_of_mem_linkArcs (hn_arc j)).2.1
    rw [← hmk _ _ (hnx j) (hnx (j + 1))]
    exact edge_upper hH hN (hL _) hd' (deg_ne_zero_of_dedge hN hd')
  have hzY : z F.labs.2.1 = sample c κ iY := by rw [hcY, hc0]
  have hzZ : z F.labs.2.2 = sample c κ iZ := by rw [hcZ, hc1]
  have hHY := ht_pos R hyx
  have hHZ := ht_pos R hzx
  have hcont : ∀ j, Contains (sample c κ) (6 * ρ) (z (n j)) := fun j => hcon (n j) (hnx j)
  refine ⟨z, H, n, F.labs.2.1, F.labs.2.2, sample c κ, ρ, iY, iZ, e, s, hb, hρ, hstep, he, hYZ, hZM, hside, hh,
    hiY6, h0, h1, hcont, hHq, hHn, hne, hdist, harmN, hzY, hzZ, hHY, hHZ, harmY, harmZ, hedge,
    fun hA2 hA3 => ?_, fun hB2 hB3 => ?_⟩
  · obtain ⟨hs1, hs2⟩ := nonunit_near F hXY (by rw [hsdef]; exact h0) (by rw [hsdef]; exact h1) hA2 hA3
    rw [hsdef] at hs1 hs2
    exact ⟨hs1, hs2⟩
  · obtain ⟨hs1, hs2⟩ := nonunit_far F hXY hB2 hB3
    have hs1' : (1 : ℝ) / 3 ≤ ((det2 Y₀ F.pts.2.2 % tlam R t (i + 2) : ℤ) : ℝ) / tlam R t (i + 2) := hs1
    have hs2' : ((det2 Y₀ F.pts.2.2 % tlam R t (i + 2) : ℤ) : ℝ) / tlam R t (i + 2) ≤ 2 / 3 := hs2
    have hr : h - s = ((det2 Y₀ F.pts.2.2 / tlam R t (i + 2) : ℤ) : ℝ) +
        ((det2 Y₀ F.pts.2.2 % tlam R t (i + 2) : ℤ) : ℝ) / tlam R t (i + 2) :=
      (by linarith : h - s = -fanB F Y₀ 1).trans (far_split F (Y₀ := Y₀))
    generalize det2 Y₀ F.pts.2.2 / tlam R t (i + 2) = ℓz at hr
    have hℓ0 : 0 ≤ ℓz := by
      have : (-1 : ℝ) < ℓz := by linarith
      have : (-1 : ℤ) < ℓz := by exact_mod_cast this
      omega
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, (ℓ : ℤ) = ℓz := ⟨_, Int.toNat_of_nonneg hℓ0⟩
    refine ⟨ℓ, _, ?_, hs1', hs2'⟩
    rw [hr, ← hℓ, Int.cast_natCast]

/-- **Every corner is `< 107/36`** (nw2720 §2 at `q > 1/2`): a corner `≤ 5/2` trivially, a larger one by
`plane_lt_low` in `face_plane`'s chart. -/
theorem corner_lt_low (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 1 / 2 < q)
    (hq1 : q < 1) {t : Fin N.V × Fin N.V × Fin N.V} (htT : t ∈ R.T) (i : ℕ) :
    (tlam R t (i + 1) : ℝ) / ((tlam R t i : ℝ) * tlam R t (i + 2)) < 107 / 36 := by
  by_cases hbig : 5 < 2 * ((tlam R t (i + 1) : ℝ) / ((tlam R t i : ℝ) * tlam R t (i + 2)))
  · obtain ⟨z, H, n, yv, zv, b, ρ, iY, iZ, e, s, hb, hρ, hstep, he, hYZ, hZM, hside, hh, hiY, h0, h1, hcont, hHq,
      hHn, hne, hdist, harmN, hzY, hzZ, hHY, hHZ, harmY, harmZ, hedge, -, -⟩ := face_plane hN hP hL hM hmin htT i rfl hbig
    exact plane_lt_low hb hρ hstep he hYZ hZM hside hh hiY h0 h1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY hHZ
      harmY harmZ hedge
  · push Not at hbig; linarith

/-- A face with both sides at a corner nonunit, the opposite side the longest, has negative defect
(nw2720 §§3–4 at `q > 1/2`). -/
theorem nonunit_false (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 1 / 2 < q)
    (hq1 : q < 1) {t : Fin N.V × Fin N.V × Fin N.V} (htT : t ∈ R.T) (i : ℕ) (hA2 : 2 ≤ tlam R t i)
    (hB2 : 2 ≤ tlam R t (i + 2)) (hAC : tlam R t i ≤ tlam R t (i + 1)) (hBC : tlam R t (i + 2) ≤ tlam R t (i + 1))
    (hd : 0 ≤ defect (tlam R t i) (tlam R t (i + 2)) (tlam R t (i + 1))) : False := by
  have hAr : (0 : ℝ) < tlam R t i := by exact_mod_cast (by omega : 0 < tlam R t i)
  have hBr : (0 : ℝ) < tlam R t (i + 2) := by exact_mod_cast (by omega : 0 < tlam R t (i + 2))
  have hlt := corner_lt_low hN hP hL hM hmin hq hq1 htT i
  set h := (tlam R t (i + 1) : ℝ) / ((tlam R t i : ℝ) * tlam R t (i + 2)) with hhdef
  have h36 : 36 * tlam R t (i + 1) < 107 * tlam R t i * tlam R t (i + 2) := by
    have : (tlam R t (i + 1) : ℝ) < 107 / 36 * ((tlam R t i : ℝ) * tlam R t (i + 2)) := by
      rw [← div_lt_iff₀ (mul_pos hAr hBr)]; exact hlt
    have : ((36 * tlam R t (i + 1) : ℤ) : ℝ) < ((107 * tlam R t i * tlam R t (i + 2) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  obtain ⟨hm23, h29⟩ := nonunit_corner' hA2 hB2 hAC hBC hd h36
  have hh29 : 29 / 10 ≤ h := by
    rw [hhdef, le_div_iff₀ (mul_pos hAr hBr)]
    have : ((29 * tlam R t i * tlam R t (i + 2) : ℤ) : ℝ) ≤ ((10 * tlam R t (i + 1) : ℤ) : ℝ) := by
      exact_mod_cast h29
    push_cast at this; linarith
  obtain ⟨z, H, n, yv, zv, b, ρ, iY, iZ, e, s, hb, hρ, hstep, he, hYZ, hZM, hside, hh, hiY, h0, h1, hcont, hHq,
    hHn, hne, hdist, harmN, hzY, hzZ, hHY, hHZ, harmY, harmZ, hedge, hnear, hfar⟩ :=
    face_plane hN hP hL hM hmin htT i hhdef.symm (by linarith)
  rcases le_total (tlam R t i) (tlam R t (i + 2)) with hAB | hAB
  · rw [min_eq_left hAB] at hm23
    obtain ⟨hs1, hs2⟩ := hnear hA2 (by omega)
    exact plane_nfwd_low hb hρ hstep he hYZ hZM hside hh hiY h0 h1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY
      hHZ harmY harmZ hedge hs1 hs2 hh29
  · rw [min_eq_right hAB] at hm23
    obtain ⟨ℓ, s', hr, hs1, hs2⟩ := hfar hB2 (by omega)
    exact plane_nmir_low hb hρ hstep he hYZ hZM hside hh hiY h0 h1 hq hq1 hcont hHq hHn hne hdist harmN hzY hzZ hHY
      hHZ harmY harmZ hedge hr hs1 hs2 hh29

/-- **Every face of nonnegative defect has a unit edge** (nw2720 §§2–4 at `q > 1/2`). -/
theorem unit_edge_low (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 1 / 2 < q)
    (hq1 : q < 1) {t : Fin N.V × Fin N.V × Fin N.V} (htT : t ∈ R.T) (hd : 0 ≤ defectT R t) :
    ∃ i < 3, tlam R t i = 1 := by
  by_contra hno
  push Not at hno
  have g0 : 2 ≤ tlam R t 0 := by have := tlam_pos R htT 0; have := hno 0 (by norm_num); omega
  have g1 : 2 ≤ tlam R t 1 := by have := tlam_pos R htT 1; have := hno 1 (by norm_num); omega
  have g2 : 2 ≤ tlam R t 2 := by have := tlam_pos R htT 2; have := hno 2 (by norm_num); omega
  have e3 : tlam R t 3 = tlam R t 0 := tlam_add_three R t 0
  have e4 : tlam R t 4 = tlam R t 1 := tlam_add_three R t 1
  simp only [defectT] at hd
  have F := nonunit_false hN hP hL hM hmin hq hq1 htT
  rcases le_total (tlam R t 0) (tlam R t 1) with h01 | h01 <;>
    rcases le_total (tlam R t 1) (tlam R t 2) with h12 | h12 <;>
    rcases le_total (tlam R t 0) (tlam R t 2) with h02 | h02
  all_goals first
    | exact F 0 g0 g2 h01 (by omega) (by simp only [defect] at hd ⊢; linarith)
    | exact F 1 g1 (by norm_num only [e3]; exact g0) h12 (by norm_num only [e3]; omega)
        (by norm_num only [e3]; simp only [defect] at hd ⊢; linarith)
    | exact F 2 g2 (by norm_num only [e4]; exact g1) (by norm_num only [e3]; omega) (by norm_num only [e3, e4]; omega)
        (by norm_num only [e3, e4]; simp only [defect] at hd ⊢; linarith)

end FacePlane

end

end IdealPrime
