import IdealPrime.QuadMark
import IdealPrime.PtQuad
import IdealPrime.HeadQuad

/-!
# A row has at most three heads

Second proof, nw3000 §3. Every head after the first is fed by a quadrilateral (§2, `pt_quad`) whose other apex has
`17 b² > 16` (§1, `small_quad_face`), so its front chord has half-bend `δ = arccos b < 49/200` and gain
`g(b) > 439/308`: `θ' ≥ g (θ − δ)` (`quad_fed`). At a last head, `θ ≤ 7α/10 + δ < 1029/800`; physical angles do not
decrease along a row, so a head with `θ > 1029/800` cannot occur (`row_late`, by induction along the row). From
`θ₂ > 53/50` two transfers overshoot (`four_heads`): the third head of a row is its last (`row_three`).
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset
open scoped Real

noncomputable section

section Net

variable {N : Net} {R : RivinWitness N}

/-- The half-bend of a quad front: `17 b² > 16` gives `arccos b < 49/200` and `b > 31/32`. -/
theorem quad_bend {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (h : 16 < 17 * b ^ 2) :
    0 ≤ Real.arccos b ∧ Real.arccos b < 49 / 200 ∧ 31 / 32 < b := by
  have hc := Real.cos_arccos (by linarith : (-1 : ℝ) ≤ b) hb1
  have hlt := Real.arccos_lt_pi_div_two.2 hb0
  have ht : Real.tan (Real.arccos b) < 1 / 4 := by
    rw [Real.tan_eq_sin_div_cos, hc, Real.sin_arccos, div_lt_iff₀ hb0]
    have hs : Real.sqrt (1 - b ^ 2) < 1 / 4 * b := by
      rw [Real.sqrt_lt' (by positivity)]; nlinarith
    linarith
  obtain ⟨h1, h2⟩ := half_bend_lt (Real.arccos_nonneg b) hlt ht
  rw [hc] at h2
  exact ⟨Real.arccos_nonneg b, h1, h2⟩

set_option maxHeartbeats 800000 in
/-- **A head fed by a quadrilateral** (nw3000 §§1–3). At a head `x₁` whose last label is at least five, the next head
`x₂` (its fan `F₁` started at `x₁`) has tail angle `θ = physL x₁ x₂ (ell m) (ell (m+2))`, and with `θ'` the angle at
`x₂`'s cap end: `θ' ≥ g (θ − δ)` with `δ < 49/200`, `g > 439/308`; `θ ≤ θ'` when `θ' < π − 1/2`; and `θ < 1029/800`
when `x₂` is a last head. -/
theorem quad_fed (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 543 / 1000 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
    (h0 : fanB F₀ Y₀ 0 = 0) (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) {m : ℕ}
    (hcap : fanB F₀ Y₀ (m + 1) = -3) (hmid : ∀ i, 0 < i → i < m + 1 → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i)
    (hK : 5 ≤ tlam R (fseq F₀ m).t (fseq F₀ m).i)
    (F₁ : TFace R) {Y₁ : Z2} (hx1 : F₁.labs.1 = ell F₀ (m + 1)) (hXY₁ : det2 F₁.pts.1 Y₁ = 1)
    (h01 : fanB F₁ Y₁ 0 = 0) (he0 : ell F₁ 0 = F₀.labs.1) (he1 : ell F₁ 1 = ell F₀ m)
    (hen : ell F₁ (nper R F₁.labs.1 - 1) = ell F₀ (m + 2)) (hfirst : 5 / 2 ≤ fanB F₁ Y₁ 0 - fanB F₁ Y₁ 1)
    {m₁ : ℕ} (hcap₁ : fanB F₁ Y₁ (m₁ + 1) = -3)
    (hmid₁ : ∀ i, 0 < i → i < m₁ + 1 → 2 ≤ tlam R (fseq F₁ i).t (fseq F₁ i).i) :
    ∃ δ g : ℝ, 0 ≤ δ ∧ δ < 49 / 200 ∧ 439 / 308 < g ∧
      g * (physL (R.vec F₀.labs.1) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) - δ) ≤
        physL (R.vec F₁.labs.1) (R.vec (ell F₁ (m₁ + 1))) (R.vec (ell F₁ m₁)) (R.vec (ell F₁ (m₁ + 2))) ∧
      (physL (R.vec F₁.labs.1) (R.vec (ell F₁ (m₁ + 1))) (R.vec (ell F₁ m₁)) (R.vec (ell F₁ (m₁ + 2))) < π - 1 / 2 →
        physL (R.vec F₀.labs.1) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) ≤
          physL (R.vec F₁.labs.1) (R.vec (ell F₁ (m₁ + 1))) (R.vec (ell F₁ m₁)) (R.vec (ell F₁ (m₁ + 2)))) ∧
      (m₁ = 1 → fanB F₁ Y₁ 1 = -5 / 2 →
        physL (R.vec F₀.labs.1) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) < 1029 / 800) := by
  have hq' : 1 / 2 < q := by linarith
  set X := F₀.labs.1 with hXdef
  obtain ⟨hk', -⟩ := row_front hN hP hL hM hE hmin hq' hq1 F₀ hXY h0 hlong hcap hmid hK
  obtain ⟨-, -, hc2⟩ := row_window hN hP hL hM hE hmin hq hq1 F₀ hXY h0 hlong hcap hmid hK
  obtain ⟨hk, hc, hdl, hnn, hu, hmk, hone⟩ := fan_ladder hN hP hL hM hE hmin hq' hq1 F₀ hXY
  simp only at hk hc hdl hnn hu hmk hone
  set n₁ := nper R F₁.labs.1 with hn₁
  have hnp := nper_pos F₁
  have hθeq : physL (R.vec F₁.labs.1) (R.vec (ell F₁ 0)) (R.vec (ell F₁ (n₁ - 1))) (R.vec (ell F₁ 1)) =
      physL (R.vec X) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) := by
    rw [hx1, he0, hen, he1, physL_swap]
  set c' := tlam R (fseq F₀ (m + 1)).t ((fseq F₀ (m + 1)).i + 1) with hc'def
  have hper₁ := fanB_period F₁ hXY₁ 0
  rw [zero_add, h01, zero_sub, ← hn₁] at hper₁
  have hu1 : tlam R (fseq F₀ (m + 1)).t (fseq F₀ (m + 1)).i = 1 := unit_at F₀ hXY (n := 3) (by rw [hcap]; norm_num)
  have hP1 : ell F₁ n₁ = X := by
    have := ell_period F₁ 0
    rw [zero_add, he0] at this; exact this
  -- the last corner of `x₂` is `1/2`
  have hdrop : (fanB F₁ Y₁ (n₁ - 1) - fanB F₁ Y₁ n₁) * c' = 1 := by
    have hd := drop_sq F₁ hXY₁ (n₁ - 1)
    rw [Nat.sub_add_cancel hnp] at hd
    obtain ⟨t, ht⟩ : ∃ t, t = fanB F₁ Y₁ (n₁ - 1) - fanB F₁ Y₁ n₁ := ⟨_, rfl⟩
    rw [← ht, hen, hP1, hx1, mink_comm (R.vec (ell F₀ (m + 2))), ← near_sq, hk',
      ← far_sq, ← hc'def, mink_comm (R.vec (ell F₀ (m + 1))), ← near_sq, hu1] at hd
    rw [← ht]
    have ht0 : 0 < t := by
      have := fanB_lt F₁ hXY₁ (n₁ - 1)
      rw [Nat.sub_add_cancel hnp] at this; linarith
    have hc0 : (0 : ℝ) < c' := by exact_mod_cast tlam_pos R (fseq F₀ (m + 1)).mem _
    have e : (t * c') ^ 2 = 1 := by rw [mul_pow, hd]; field_simp
    nlinarith [sq_nonneg (t * c' - 1), mul_pos ht0 hc0]
  rw [hc2] at hdrop
  have hhalf₁ : fanB F₁ Y₁ (n₁ - 1) - fanB F₁ Y₁ n₁ = 1 / 2 := by push_cast at hdrop; linarith
  -- §2: the front of `x₂` is `1, 2, 1`
  have hpt := pt_quad hN hP hL hM hE hmin hq hq1 F₁ hXY₁ h01 hfirst hcap₁ hmid₁ hhalf₁
  have hd5 := head_deg hN hP F₁ hXY₁ h01 hfirst
  have hd5' : (5 : ℝ) ≤ N.deg F₁.labs.1 := by exact_mod_cast hd5
  have hanti := (strictAnti_nat_of_succ_lt (fanB_lt F₁ hXY₁)).antitone
  have hm1n : m₁ + 1 < n₁ - 2 := by
    by_contra hcn
    push Not at hcn
    have := hanti hcn
    rw [hcap₁, hpt] at this; linarith
  have hfw : fanB F₁ Y₁ (n₁ - 2) - fanB F₁ Y₁ (n₁ - 1) = 1 / 2 := by
    rw [hpt]; rw [hper₁] at hhalf₁; linarith
  obtain ⟨b, s, τ, h, -, hb0, hb1, hs0, -, -, hsev, hh, hh3, -, htr, -, hhalf, hlast, hbsq, hquad⟩ :=
    head_quad hN hP hL hM hmin F₁ hXY₁ h01 (w := n₁ - 2) hm1n (by omega) hfirst hcap₁ hpt
  have hqd := hquad (by omega) hfw hhalf₁
  -- §1: the other apex of the quad
  have hfive : fanB F₀ Y₀ (m + 2) = -5 := by
    have := hdl (m + 1)
    rw [hu1, hk', ← hc'def, hc2] at this
    push_cast at this; linarith
  set z := ell F₁ (n₁ - 2) with hz
  have hzV : -mink (R.vec (ell F₀ (m + 1))) (R.vec z) = 1 := by
    rw [← hx1, hz, ← near_sq F₁ (n₁ - 2), unit_at F₁ hXY₁ (n := N.deg F₁.labs.1 - 1)
      (by rw [hpt]; push_cast [Nat.one_le_iff_ne_zero.2 (by omega : N.deg F₁.labs.1 ≠ 0)]; ring)]
    norm_num
  have hW4 : -mink (R.vec F₁.labs.1) (R.vec (ell F₁ (n₁ - 1))) = 4 := by
    rw [hx1, hen, ← far_sq F₀ (m + 1), ← hc'def, hc2]; norm_num
  have hzV' : -mink (R.vec F₁.labs.1) (R.vec z) = 1 := by rw [hx1]; exact hzV
  have hzW : -mink (R.vec (ell F₀ (m + 2))) (R.vec z) = 1 := by
    have hd := drop_sq F₁ hXY₁ (n₁ - 2)
    rw [show n₁ - 2 + 1 = n₁ - 1 by omega, hfw, hW4, ← hz, hzV'] at hd
    rw [← hen, mink_comm]
    linarith
  set F := (fseq F₁ (n₁ - 2)).rot.rot with hF
  have hFl : F.labs = (ell F₁ (n₁ - 1), F₁.labs.1, z) := by
    rw [hF, TFace.labs_rot, TFace.labs_rot, fseq_labs, show n₁ - 2 + 1 = n₁ - 1 by omega]; rfl
  have hsq := small_quad_face hN hP hL hM hmin hq F₀ hXY h0 hlong hcap hfive (F := F)
    (by rw [hFl, hen]) (by rw [hFl, hx1]) (by rw [hFl]; exact hzV) (by rw [hFl]; exact hzW)
  rw [hFl] at hsq
  simp only at hsq
  have hb17 : 16 < 17 * b ^ 2 := by rw [hbsq, he0, mink_comm]; exact hsq
  obtain ⟨hδ0, hδ, hb32⟩ := quad_bend hb0 hb1 hb17
  have hg := gain_quad (b := b) hb32.le (by linarith)
  have hsev' := hsev (by linarith)
  have hgs := gain_of_transfer hs0 hb0.le hsev' hh hh3 htr
  rw [hθeq] at hqd hhalf
  refine ⟨Real.arccos b, _, hδ0, hδ, hg, le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hgs,
    (hhalf hhalf₁).2, fun hm1 hf1 => ?_⟩
  obtain ⟨hcos, hτπ⟩ := hlast hm1 hf1
  have hα := ceiling hq hτπ hcos
  exact last_head_lt (α := τ) (δ := Real.arccos b) (by linarith) hα hδ

/-- **No late head overshoots** (nw3000 §3): at a head whose last label is at least five, the next head's tail angle
is at most `1029/800`. By induction along the row: a last head stays below by `quad_fed`, and otherwise the angle
does not decrease into the next head. -/
theorem row_late (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 543 / 1000 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
    (h0 : fanB F₀ Y₀ 0 = 0) (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) {m : ℕ}
    (hcap : fanB F₀ Y₀ (m + 1) = -3) (hmid : ∀ i, 0 < i → i < m + 1 → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i)
    (hK : 5 ≤ tlam R (fseq F₀ m).t (fseq F₀ m).i) :
    physL (R.vec F₀.labs.1) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) ≤ 1029 / 800 := by
  classical
  have hq' : 1 / 2 < q := by linarith
  set st : Fin N.V × Fin N.V → ℝ := fun p => R.vec p.1 3 - R.vec p.2 3 / -mink (R.vec p.1) (R.vec p.2) with hst
  suffices H : ∀ k : ℕ, ∀ (F₀ : TFace R) (Y₀ : Z2), det2 F₀.pts.1 Y₀ = 1 → fanB F₀ Y₀ 0 = 0 →
      5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1 → ∀ m : ℕ, fanB F₀ Y₀ (m + 1) = -3 →
      (∀ i, 0 < i → i < m + 1 → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i) →
      5 ≤ tlam R (fseq F₀ m).t (fseq F₀ m).i →
      (univ.filter fun r => st r < st (F₀.labs.1, ell F₀ 1)).card = k →
      physL (R.vec F₀.labs.1) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) ≤ 1029 / 800 by
    exact H _ F₀ Y₀ hXY h0 hlong m hcap hmid hK rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro F₀ Y₀ hXY h0 hlong m hcap hmid hK hk
  obtain ⟨F₁, Y₁, hx1, hXY₁, h01, he0, he1, hen, hfirst, -⟩ :=
    row_next hN hP hL hM hE hmin hq' hq1 F₀ hXY h0 hlong hcap hK
  obtain ⟨m₁, hcap₁, hmid₁⟩ := cap_end hN hP hL hM hE hmin hq' hq1 F₁ hXY₁ h01 hfirst
  obtain ⟨δ, g, -, -, -, -, hnd, hlastθ⟩ := quad_fed hN hP hL hM hE hmin hq hq1 F₀ hXY h0 hlong hcap hmid hK
    F₁ hx1 hXY₁ h01 he0 he1 hen hfirst hcap₁ hmid₁
  have hu1 : tlam R (fseq F₀ (m + 1)).t (fseq F₀ (m + 1)).i = 1 := unit_at F₀ hXY (n := 3) (by rw [hcap]; norm_num)
  have hcs := causal_step hN hP F₀ hXY h0.ge (a := 0) (c := m) (by
    obtain ⟨hm1, -⟩ := head_K hN hP hL hM hE hmin hq' hq1 F₀ hXY h0 hlong hcap hmid; omega)
    hu1 hlong (by rw [h0, hcap]; norm_num)
  simp only [zero_add] at hcs
  have hcard : (univ.filter fun r => st r < st (F₁.labs.1, ell F₁ 1)).card < k := by
    rw [← hk]
    apply state_card_lt
    simp only [hst, hx1, he1]
    exact hcs
  have hpi := Real.pi_gt_three
  rcases head_K hN hP hL hM hE hmin hq' hq1 F₁ hXY₁ h01 hfirst hcap₁ hmid₁ with ⟨-, hK₁⟩
  rcases hK₁ with ⟨-, rfl, hf1'⟩ | hK₁
  · exact (hlastθ rfl hf1').le
  · have hw := (row_window hN hP hL hM hE hmin hq hq1 F₁ hXY₁ h01 hfirst hcap₁ hmid₁ hK₁).2.1
    have := IH _ hcard F₁ Y₁ hXY₁ h01 hfirst m₁ hcap₁ hmid₁ hK₁ rfl
    have := hnd (by linarith)
    linarith

/-- **A row has at most three heads** (nw3000 §3). Three consecutive heads `x₁, x₂, x₃` (each the cap end of the
previous, `F₁, F₂` the fans at `x₂, x₃` started at the previous head) cannot all have last label at least five. -/
theorem row_three (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 543 / 1000 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
    (h0 : fanB F₀ Y₀ 0 = 0) (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) {m : ℕ}
    (hcap : fanB F₀ Y₀ (m + 1) = -3) (hmid : ∀ i, 0 < i → i < m + 1 → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i)
    (hK : 5 ≤ tlam R (fseq F₀ m).t (fseq F₀ m).i)
    (F₁ : TFace R) {Y₁ : Z2} (hx1 : F₁.labs.1 = ell F₀ (m + 1)) (hXY₁ : det2 F₁.pts.1 Y₁ = 1)
    (h01 : fanB F₁ Y₁ 0 = 0) (he0 : ell F₁ 0 = F₀.labs.1) (he1 : ell F₁ 1 = ell F₀ m)
    (hen : ell F₁ (nper R F₁.labs.1 - 1) = ell F₀ (m + 2)) (hfirst : 5 / 2 ≤ fanB F₁ Y₁ 0 - fanB F₁ Y₁ 1)
    {m₁ : ℕ} (hcap₁ : fanB F₁ Y₁ (m₁ + 1) = -3)
    (hmid₁ : ∀ i, 0 < i → i < m₁ + 1 → 2 ≤ tlam R (fseq F₁ i).t (fseq F₁ i).i)
    (hK₁ : 5 ≤ tlam R (fseq F₁ m₁).t (fseq F₁ m₁).i)
    (F₂ : TFace R) {Y₂ : Z2} (hx2 : F₂.labs.1 = ell F₁ (m₁ + 1)) (hXY₂ : det2 F₂.pts.1 Y₂ = 1)
    (h02 : fanB F₂ Y₂ 0 = 0) (he0₂ : ell F₂ 0 = F₁.labs.1) (he1₂ : ell F₂ 1 = ell F₁ m₁)
    (hen₂ : ell F₂ (nper R F₂.labs.1 - 1) = ell F₁ (m₁ + 2)) (hfirst₂ : 5 / 2 ≤ fanB F₂ Y₂ 0 - fanB F₂ Y₂ 1)
    {m₂ : ℕ} (hcap₂ : fanB F₂ Y₂ (m₂ + 1) = -3)
    (hmid₂ : ∀ i, 0 < i → i < m₂ + 1 → 2 ≤ tlam R (fseq F₂ i).t (fseq F₂ i).i) :
    tlam R (fseq F₂ m₂).t (fseq F₂ m₂).i < 5 := by
  by_contra hc
  push Not at hc
  have h2 := (row_window hN hP hL hM hE hmin hq hq1 F₀ hXY h0 hlong hcap hmid hK).1
  obtain ⟨δ₂, g₂, -, hδ₂, hg₂, h3, -⟩ := quad_fed hN hP hL hM hE hmin hq hq1 F₀ hXY h0 hlong hcap hmid hK
    F₁ hx1 hXY₁ h01 he0 he1 hen hfirst hcap₁ hmid₁
  obtain ⟨δ₃, g₃, -, hδ₃, hg₃, h4, -⟩ := quad_fed hN hP hL hM hE hmin hq hq1 F₁ hXY₁ h01 hfirst hcap₁ hmid₁ hK₁
    F₂ hx2 hXY₂ h02 he0₂ he1₂ hen₂ hfirst₂ hcap₂ hmid₂
  have := four_heads h2 hg₂ hg₃ hδ₂ hδ₃ h3 h4
  have := row_late hN hP hL hM hE hmin hq hq1 F₂ hXY₂ h02 hfirst₂ hcap₂ hmid₂ hc
  linarith

end Net

end

end IdealPrime
