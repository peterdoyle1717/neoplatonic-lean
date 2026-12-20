import FixedSep.NetMargins
import FixedSep.NetSum
import FixedSep.CornerTail
import FixedSep.Uniformizer

/-!
# E4 packet 11: the export

Part 11 of the E4-rest plan (`notes/e4-rest/PLAN.md` lines 28–35 and 191–193): (X), the trial's export to F. There are
`τ` and `g` with `0 < τ ≤ 1` and `0 < g` such that for every `ε > 0` some `s₀` has: every prime 6-net with `V ≥ 5` whose
cone points are at least `s ≥ s₀` apart has a vertex `h₀` of degree six and a row `q`, zero at `h₀` and at its six
neighbours (the pins), with `PinnedConnected` on every other vertex (`free`), the sine margin `τ`, the gap `g` on every
edge with neither end `h₀` and not both ends pins, the pin sectors in `[g, π − g]`, and the angle excess of dual size at
most `ε` on `free`. The rows at degrees 4 and 5 are `cornerRowExists`'s; `τ` and `g` come from their margins alone
(packet 10's third interface check); the net is used at the scale `s₀ = 50w²⁴`, `w` chosen from `ε`; the cases are
packet 9's: no short closing, a short cylinder, a long one (`lemmaT_ii`, `exists_tube_thin`).

* `arc_mem_linkArcs`, `arc_mem_linkArcs'`, `angle_add_eq_starFace`: the two angles opposite an edge at a vertex of
  degree six as packet 10's star-face corners;
* `edge_gap_of_star`: packet 10's gap at vertices of degree six gives the gap on edges;
* `pinnedConnected_free`: from `connectedB`;
* `flatConeSeparated_anti`: separation at `s` is separation at every `s' ≤ s`;
* `export_bound`: the dual bound at most `ε` once `w ≥ (D/(με))²`;
* `dual_none_le`, `dual_thin_le`, `dual_tube_le`: the dual bound at most `ε` in each case;
* `coneRow_bounds`: `ConeRows`'s properties with one margin, tail constant and radius for both degrees;
* `export_of_margins`: (X)'s properties of a row with packet 10's margins;
* `export_net`: (X)'s `h₀` and `q` at one net, the constants chosen before it;
* `trial_export`: (X).
-/

set_option autoImplicit false

namespace FixedSep.TrialExport

noncomputable section

open FixedSep Net BlendLoad NetDiscs CornerRow ConeLab CornerTail HubNet NetTrial NetTrialLong NetSum NetMargins Seam
  LatChart LongCyl ThinCyl FixedSep.SeamBand
open scoped Real

variable {N : Net}

/-! ## The two angles opposite an edge -/

/-- Read from corner `j + 1`, a face goes on to corners `j + 2` and `j`: an arc of the link there. -/
theorem arc_mem_linkArcs (hN : N.ClosedOriented) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (j : Fin 3) :
    (N.faceVertex f (j + 2), N.faceVertex f j) ∈ N.linkArcs (N.faceVertex f (j + 1)) := by
  rw [mem_linkArcs_iff hN]
  obtain ⟨a, b, c⟩ := f
  fin_cases j <;> simp [Net.faceVertex, hf]

/-- Read from corner `j + 2`, a face goes on to corners `j` and `j + 1`. -/
theorem arc_mem_linkArcs' (hN : N.ClosedOriented) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (j : Fin 3) :
    (N.faceVertex f j, N.faceVertex f (j + 1)) ∈ N.linkArcs (N.faceVertex f (j + 2)) := by
  rw [mem_linkArcs_iff hN]
  obtain ⟨a, b, c⟩ := f
  fin_cases j <;> simp [Net.faceVertex, hf]

/-- At a corner `x = faceVertex f (j + 1)` of degree six, the angles opposite the edge from `x` to
`faceVertex f (j + 2)`, corner `j` of `f` and corner `j'` of the face `f'` holding the edge back, are corner `2` of
`starFace x k` and corner `1` of `starFace x (k + 5)` for some `k`. -/
theorem angle_add_eq_starFace (hP : N.IsPrimeSixNet) {f f' : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (hf' : f' ∈ N.faces) {j j' : Fin 3} (h1 : N.faceVertex f' (j' + 1) = N.faceVertex f (j + 2))
    (h2 : N.faceVertex f' (j' + 2) = N.faceVertex f (j + 1)) (h6 : N.deg (N.faceVertex f (j + 1)) = 6)
    (q : Fin N.V → ℝ) :
    ∃ k : ℕ, N.angle q f j + N.angle q f' j' =
      rowAngle q (N.starFace (N.faceVertex f (j + 1)) k) 2 +
        rowAngle q (N.starFace (N.faceVertex f (j + 1)) (k + 5)) 1 := by
  have hN := hP.1
  have hL := (isPrimeSixNet_parts hP).2.2.1 (N.faceVertex f (j + 1))
  obtain ⟨k, hk, hb, hc⟩ := exists_lv_of_mem hN hL (arc_mem_linkArcs hN hf j)
  have a2 := arc_mem_linkArcs' hN hf' j'
  rw [h1, h2] at a2
  obtain ⟨k', hk', hd, hb'⟩ := exists_lv_of_mem hN hL a2
  have e6 : ∀ i, N.lv (N.faceVertex f (j + 1)) (6 + i) = N.lv (N.faceVertex f (j + 1)) i := fun i => by
    have := lv_deg_add hN hL i
    rwa [h6] at this
  have h5 : N.lv (N.faceVertex f (j + 1)) (k + 5) = N.faceVertex f' j' := by
    rcases Nat.lt_or_ge (k' + 1) 6 with h | h
    · have e := lv_inj hN hL (by omega : k' + 1 < N.deg (N.faceVertex f (j + 1))) hk (hb'.trans hb.symm)
      rw [show k + 5 = 6 + k' by omega, e6]
      exact hd
    · have hk5 : k' = 5 := by omega
      subst hk5
      have e0 : N.lv (N.faceVertex f (j + 1)) 0 = N.lv (N.faceVertex f (j + 1)) k :=
        calc N.lv (N.faceVertex f (j + 1)) 0 = N.lv (N.faceVertex f (j + 1)) (6 + 0) := (e6 0).symm
          _ = N.lv (N.faceVertex f (j + 1)) (5 + 1) := rfl
          _ = N.lv (N.faceVertex f (j + 1)) k := hb'.trans hb.symm
      have e := lv_inj hN hL (by omega : 0 < N.deg (N.faceVertex f (j + 1))) hk e0
      subst e
      simpa using hd
  have h6' : N.lv (N.faceVertex f (j + 1)) (k + 5 + 1) = N.faceVertex f (j + 2) := by
    rw [show k + 5 + 1 = 6 + k by omega, e6]
    exact hb
  have eA : N.angle q f j = rowAngle q (N.faceVertex f (j + 1), N.faceVertex f (j + 2), N.faceVertex f j) 2 := by
    have := TubeNet.rowAngle_rot (g := f) (F := (N.faceVertex f (j + 1), N.faceVertex f (j + 2), N.faceVertex f j))
      (φ := id) (r := j + 1) (fun i => by fin_cases i <;> fin_cases j <;> rfl) q 2
    rw [show (2 : Fin 3) + (j + 1) = j by fin_cases j <;> rfl] at this
    exact this
  have eB : N.angle q f' j' =
      rowAngle q (N.faceVertex f' (j' + 2), N.faceVertex f' j', N.faceVertex f' (j' + 1)) 1 := by
    have := TubeNet.rowAngle_rot (g := f')
      (F := (N.faceVertex f' (j' + 2), N.faceVertex f' j', N.faceVertex f' (j' + 1)))
      (φ := id) (r := j' + 2) (fun i => by fin_cases i <;> fin_cases j' <;> rfl) q 1
    rw [show (1 : Fin 3) + (j' + 2) = j' by fin_cases j' <;> rfl] at this
    exact this
  refine ⟨k, ?_⟩
  rw [eA, eB, h1, h2]
  simp only [Net.starFace, hb, hc, h5, h6']

/-- **The gap on edges**: from the gap at every vertex of degree six other than `h₀` and the pins, the two angles
opposite an edge with neither end `h₀` and not both ends pins sum to at most `π − γ`. Such an edge has an end that is
neither `h₀` nor a pin; if that end is a cone point, the other end is no cone point (the cone points are at least
`s ≥ 24` apart) and no pin (a cone point is at least `s/8 ≥ 3` from `h₀`), so it has degree six. -/
theorem edge_gap_of_star (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {s : ℝ} (hs : 24 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {q : Fin N.V → ℝ} {γ : ℝ}
    (hgap : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → N.deg x = 6 → ∀ m : ℕ,
      rowAngle q (N.starFace x m) 2 + rowAngle q (N.starFace x (m + 5)) 1 ≤ π - γ)
    {f f' : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hf' : f' ∈ N.faces) {j j' : Fin 3}
    (h1 : N.faceVertex f' (j' + 1) = N.faceVertex f (j + 2)) (h2 : N.faceVertex f' (j' + 2) = N.faceVertex f (j + 1))
    (ha : N.faceVertex f (j + 1) ≠ h₀) (hb : N.faceVertex f (j + 2) ≠ h₀)
    (hpin : N.adjB h₀ (N.faceVertex f (j + 1)) = false ∨ N.adjB h₀ (N.faceVertex f (j + 2)) = false) :
    N.angle q f j + N.angle q f' j' ≤ π - γ := by
  have hcone : ∀ u v : Fin N.V, N.graph.Adj u v → N.deg u ≠ 6 → N.deg v = 6 ∧ N.adjB h₀ v = false := by
    intro u v huv hu
    have e1 := edist_vtxPt_le_one hP huv
    refine ⟨hconeM_of_flatSep hP hsep (by linarith : (2 : ℝ) ≤ s) u hu v huv.ne.symm
      (e1.trans_lt (ENNReal.one_lt_ofReal.2 (by norm_num))), ?_⟩
    refine (ne_hub_of_far hP (r := s / 8 - 1) (by linarith) ?_).2
    rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one, tsub_le_iff_left, edist_comm]
    exact (hfar u hu).trans ((edist_triangle _ _ _).trans (add_le_add e1 le_rfl))
  have hne : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide
  have hadj : N.graph.Adj (N.faceVertex f (j + 1)) (N.faceVertex f (j + 2)) :=
    adj_of_mem_verts hf (faceVertex_mem_verts f _) (faceVertex_mem_verts f _)
      (fun e => hne j (TubeNet.faceVertex_inj hP.1 hf e))
  have caseA : N.adjB h₀ (N.faceVertex f (j + 1)) = false → N.deg (N.faceVertex f (j + 1)) = 6 →
      N.angle q f j + N.angle q f' j' ≤ π - γ := fun hp h6 => by
    obtain ⟨k, hk⟩ := angle_add_eq_starFace hP hf hf' h1 h2 h6 q
    rw [hk]
    exact hgap _ ha hp h6 k
  have caseB : N.adjB h₀ (N.faceVertex f (j + 2)) = false → N.deg (N.faceVertex f (j + 2)) = 6 →
      N.angle q f j + N.angle q f' j' ≤ π - γ := fun hp h6 => by
    obtain ⟨k, hk⟩ := angle_add_eq_starFace hP hf' hf h2.symm h1.symm (by rw [h1]; exact h6) q
    rw [add_comm, hk, h1]
    exact hgap _ hb hp h6 k
  rcases hpin with hp | hp
  · by_cases h6 : N.deg (N.faceVertex f (j + 1)) = 6
    · exact caseA hp h6
    · obtain ⟨h6', hp'⟩ := hcone _ _ hadj h6
      exact caseB hp' h6'
  · by_cases h6 : N.deg (N.faceVertex f (j + 2)) = 6
    · exact caseB hp h6
    · obtain ⟨h6', hp'⟩ := hcone _ _ hadj.symm h6
      exact caseA hp' h6'

/-! ## `free`, the separation, the bound -/

/-- `free`, every vertex other than `h₀` and the pins, is pinned-connected: the net is connected (`connectedB`), so
every vertex reaches `h₀`, which is not free. -/
theorem pinnedConnected_free (hP : N.IsPrimeSixNet) (h₀ : Fin N.V) :
    N.PinnedConnected (Finset.univ.filter fun v => v ≠ h₀ ∧ N.adjB h₀ v = false) := by
  intro v _
  refine ⟨h₀, by simp, ?_⟩
  exact ((SimpleGraph.reachable_iff_reflTransGen v h₀).1
    (reachable_of_connectedB (isPrimeSixNet_parts hP).2.1 v h₀)).mono
      fun a b hab => ((graph_adj_iff_adjB N a b).1 hab).2

/-- Separation at `s` is separation at every `s' ≤ s`. -/
theorem flatConeSeparated_anti {s s' : ℝ} (hsep : N.FlatConeSeparated s) (h : s' ≤ s) : N.FlatConeSeparated s' :=
  fun u v huv hu hv => (ENNReal.ofReal_le_ofReal h).trans (hsep u v huv hu hv)

/-- **The bound**: with `w ≥ 2`, `s = 50w²⁴ ≤ ℓ`, `B ≥ 0` and `w ≥ (D/(με))²`, a number `x` at most the long case's
sum bound (packet 9's `sum_long`, its `δ` written `109440A²/w¹⁸`) gives `dual_long`'s bound (its `δ` written
`97280B/w³`) at most `ε`: every term is at most a constant over `√w`. -/
theorem export_bound {μ ε w s ℓ A B D x : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (hB : 0 ≤ B) (hw : 2 ≤ w)
    (hs : s = 50 * w ^ 24)
    (hD : 2 * √(1313280 * A ^ 2 + 7 * 10 ^ 15 + 10156800000 + 57982058496 * 4564) + 1167360 * B + 168600 ≤ D)
    (hwD : (D / (μ * ε)) ^ 2 ≤ w) (hℓ : s ≤ ℓ)
    (hx : x ≤ 12 * (109440 * A ^ 2 / w ^ 18) + 7 * 10 ^ 15 / (s / 50) ^ 4 + 10156800000 / ℓ ^ 5 +
      57982058496 * (4560 / (3 * √(s / 50) + 1) ^ 2 + 4 * (1 + Real.log ℓ) / ℓ ^ 2)) :
    2 / μ * √x + (12 * (97280 * B / w ^ 3) / μ + 168600 / √ℓ / μ) ≤ ε := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 1313280 * A ^ 2 + 7 * 10 ^ 15 + 10156800000 + 57982058496 * 4564 := ⟨_, rfl⟩
  rw [← hS] at hD
  have hw0 : 0 < w := by linarith
  have hw1 : 1 ≤ w := by linarith
  have hs50 : s / 50 = w ^ 24 := by rw [hs]; ring
  have hw24 : w ≤ w ^ 24 := le_self_pow₀ hw1 (by norm_num)
  have hwℓ : w ≤ ℓ := by
    have : 0 ≤ w ^ 24 := by positivity
    linarith
  have hℓ1 : 1 ≤ ℓ := hw1.trans hwℓ
  have hℓ0 : 0 < ℓ := by linarith
  have t1 : 12 * (109440 * A ^ 2 / w ^ 18) ≤ 1313280 * A ^ 2 / w := by
    rw [mul_div_assoc', show (12 : ℝ) * (109440 * A ^ 2) = 1313280 * A ^ 2 by ring]
    exact div_le_div_of_nonneg_left (by positivity) hw0 (le_self_pow₀ hw1 (by norm_num))
  have t2 : 7 * 10 ^ 15 / (s / 50) ^ 4 ≤ 7 * 10 ^ 15 / w := by
    rw [hs50, ← pow_mul]
    exact div_le_div_of_nonneg_left (by positivity) hw0 (le_self_pow₀ hw1 (by norm_num))
  have t3 : 10156800000 / ℓ ^ 5 ≤ 10156800000 / w :=
    div_le_div_of_nonneg_left (by positivity) hw0 (hwℓ.trans (le_self_pow₀ hℓ1 (by norm_num)))
  have t4 : 4560 / (3 * √(s / 50) + 1) ^ 2 ≤ 4560 / w := by
    have hsq : √(s / 50) = w ^ 12 := by
      rw [hs50, show w ^ 24 = (w ^ 12) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    have h12 : w ≤ w ^ 12 := le_self_pow₀ hw1 (by norm_num)
    have h1 : w ≤ 3 * w ^ 12 + 1 := by linarith
    rw [hsq]
    exact div_le_div_of_nonneg_left (by positivity) hw0 (h1.trans (le_self_pow₀ (by linarith) (by norm_num)))
  have t5 : 4 * (1 + Real.log ℓ) / ℓ ^ 2 ≤ 4 / w := by
    have hl : 1 + Real.log ℓ ≤ ℓ := by linarith [Real.log_le_sub_one_of_pos hℓ0]
    rw [div_le_div_iff₀ (by positivity) hw0]
    calc 4 * (1 + Real.log ℓ) * w = 4 * ((1 + Real.log ℓ) * w) := by ring
      _ ≤ 4 * (ℓ * ℓ) := mul_le_mul_of_nonneg_left (mul_le_mul hl hwℓ hw0.le hℓ0.le) (by norm_num)
      _ = 4 * ℓ ^ 2 := by ring
  have hxS : x ≤ S / w := by
    have e : S / w = 1313280 * A ^ 2 / w + 7 * 10 ^ 15 / w + 10156800000 / w + 57982058496 * (4560 / w + 4 / w) := by
      rw [hS]
      ring
    rw [e]
    linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hsw : 0 < √w := Real.sqrt_pos.2 hw0
  have hsx : √x ≤ √S / √w := by
    rw [← Real.sqrt_div hS0]
    exact Real.sqrt_le_sqrt hxS
  have hsw3 : √w ≤ w ^ 3 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [← pow_mul]; exact le_self_pow₀ hw1 (by norm_num)⟩
  have hsℓ : √w ≤ √ℓ := Real.sqrt_le_sqrt hwℓ
  have d1 : 2 / μ * √x ≤ 2 * √S / (μ * √w) :=
    calc 2 / μ * √x ≤ 2 / μ * (√S / √w) := mul_le_mul_of_nonneg_left hsx (by positivity)
      _ = 2 * √S / (μ * √w) := by ring
  have d2 : 12 * (97280 * B / w ^ 3) / μ ≤ 1167360 * B / (μ * √w) := by
    rw [show 12 * (97280 * B / w ^ 3) / μ = 1167360 * B / (μ * w ^ 3) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hsw3 hμ.le)
  have d3 : 168600 / √ℓ / μ ≤ 168600 / (μ * √w) := by
    rw [div_div, mul_comm (√ℓ)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hsℓ hμ.le)
  have hDw : D / (μ * ε) ≤ √w := (le_abs_self _).trans (Real.abs_le_sqrt hwD)
  have hD' : D ≤ ε * (μ * √w) :=
    calc D ≤ √w * (μ * ε) := (div_le_iff₀ (by positivity)).1 hDw
      _ = ε * (μ * √w) := by ring
  have hsum : 2 * √S / (μ * √w) + 1167360 * B / (μ * √w) + 168600 / (μ * √w) ≤ ε := by
    rw [← add_div, ← add_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-! ## The dual bound in each case -/

/-- No short closing: `pieceTrial`'s angle excess has dual size at most `ε` (`dual_short`, `sum_short_none`). -/
theorem dual_none_le (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {A B D μ ε : ℝ}
    (hδ : ∀ o, N.deg o ≠ 6 → 109440 * (1088 * (2304 * C (N.deg o) + 36) + 49152) ^ 2 / w ^ 18 ≤
      109440 * A ^ 2 / w ^ 18)
    (hδ' : ∀ o, N.deg o ≠ 6 → 97280 * (64 * (2304 * C (N.deg o) + 36) + 24576) / w ^ 3 ≤ 97280 * B / w ^ 3)
    (hB : 0 ≤ B)
    (hD : 2 * √(1313280 * A ^ 2 + 7 * 10 ^ 15 + 10156800000 + 57982058496 * 4564) + 1167360 * B + 168600 ≤ D)
    (hwD : (D / (μ * ε)) ^ 2 ≤ w) (hμ : 0 < μ) (hε : 0 < ε) {free : Finset (Fin N.V)}
    (hfree : ∀ v ∈ free, v ≠ h₀ ∧ N.adjB h₀ v = false) (hnone : ¬∃ x k t, ShortClosing hP x k t)
    (hq : N.SineMargin (pieceTrial N hP.1 f h₀ qr s) μ) :
    N.DualLe free (pieceTrial N hP.1 f h₀ qr s) (N.angleExcess (pieceTrial N hP.1 f h₀ qr s)) ε := by
  obtain ⟨-, hs2, -, -⟩ := net_scale hs hw
  have hs0 : 0 < s := by linarith
  have h5 : 0 ≤ 10156800000 / s ^ 5 := by positivity
  have h6 : 0 ≤ 4 * (1 + Real.log s) / s ^ 2 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ s by linarith)
    positivity
  have hb := export_bound hμ hε hB hw hs hD hwD le_rfl
    ((sum_short_none hP hV hU hsep hfar hrows hs hw hδ hnone).trans (by linarith))
  have : 0 ≤ 168600 / √s / μ := by positivity
  exact dualLe_mono (dual_short hP hV hU hsep hfar hrows hs hw hδ' hfree hμ hq) (by linarith)

/-- A short cylinder: `pieceTrial`'s angle excess has dual size at most `ε` (`dual_short`, `sum_short_thin`). -/
theorem dual_thin_le (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {A B D μ ε : ℝ}
    (hδ : ∀ o, N.deg o ≠ 6 → 109440 * (1088 * (2304 * C (N.deg o) + 36) + 49152) ^ 2 / w ^ 18 ≤
      109440 * A ^ 2 / w ^ 18)
    (hδ' : ∀ o, N.deg o ≠ 6 → 97280 * (64 * (2304 * C (N.deg o) + 36) + 24576) / w ^ 3 ≤ 97280 * B / w ^ 3)
    (hB : 0 ≤ B)
    (hD : 2 * √(1313280 * A ^ 2 + 7 * 10 ^ 15 + 10156800000 + 57982058496 * 4564) + 1167360 * B + 168600 ≤ D)
    (hwD : (D / (μ * ε)) ^ 2 ≤ w) (hμ : 0 < μ) (hε : 0 < ε) {free : Finset (Fin N.V)}
    (hfree : ∀ v ∈ free, v ≠ h₀ ∧ N.adjB h₀ v = false)
    {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ} (hC : IsCyl N σ c L₀ L₁) (hsℓ : s ≤ ‖latZ c‖)
    (hmin : ∀ x k t, ShortClosing hP x k t → ‖latZ c‖ ≤ ‖latZ t‖)
    (hshort : √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) < ‖latZ c‖ * (13 + 2 * Real.log ‖latZ c‖))
    (hS1 : ∀ y k t, ShortClosing hP y k t → ∃ Y, σ Y = y ∧ cylIn c L₀ L₁ 2 Y ∧
      ‖latZ c‖ + √3 < √3 * ((cH c Y : ℝ) - L₀) / (2 * ‖latZ c‖) ∧
      ‖latZ c‖ + √3 < √3 * ((L₁ : ℝ) - cH c Y) / (2 * ‖latZ c‖))
    (hq : N.SineMargin (pieceTrial N hP.1 f h₀ qr s) μ) :
    N.DualLe free (pieceTrial N hP.1 f h₀ qr s) (N.angleExcess (pieceTrial N hP.1 f h₀ qr s)) ε := by
  have h5 : 0 ≤ 10156800000 / ‖latZ c‖ ^ 5 := by positivity
  have hb := export_bound hμ hε hB hw hs hD hwD hsℓ
    ((sum_short_thin hP hV hU hsep hfar hrows hs hw hδ hC hsℓ hmin hshort hS1).trans (by linarith))
  have : 0 ≤ 168600 / √‖latZ c‖ / μ := by positivity
  exact dualLe_mono (dual_short hP hV hU hsep hfar hrows hs hw hδ' hfree hμ hq) (by linarith)

/-- A long cylinder: `tubeTrial`'s angle excess has dual size at most `ε` (`dual_long`, `sum_long`). -/
theorem dual_tube_le (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {A B D μ ε : ℝ}
    (hδ : ∀ o, N.deg o ≠ 6 → 109440 * (1088 * (2304 * C (N.deg o) + 36) + 49152) ^ 2 / w ^ 18 ≤
      109440 * A ^ 2 / w ^ 18)
    (hδ' : ∀ o, N.deg o ≠ 6 → 97280 * (64 * (2304 * C (N.deg o) + 36) + 24576) / w ^ 3 ≤ 97280 * B / w ^ 3)
    (hB : 0 ≤ B)
    (hD : 2 * √(1313280 * A ^ 2 + 7 * 10 ^ 15 + 10156800000 + 57982058496 * 4564) + 1167360 * B + 168600 ≤ D)
    (hwD : (D / (μ * ε)) ^ 2 ≤ w) (hμ : 0 < μ) (hε : 0 < ε) {free : Finset (Fin N.V)}
    (hfree : ∀ v ∈ free, v ≠ h₀ ∧ N.adjB h₀ v = false) {t : TubeData N} (ht : IsTube hP f h₀ s t)
    (hmin : ∀ x k u, ShortClosing hP x k u → ‖latZ t.c‖ ≤ ‖latZ u‖)
    (hthin : ∀ W : Finset (Fin N.V), (∀ v ∈ W, v ∉ t.D ∧ ∃ k u, ShortClosing hP v k u) →
      (W.card : ℝ) ≤ 4 * ‖latZ t.c‖ ^ 2 * (1 + Real.log ‖latZ t.c‖))
    (hq : N.SineMargin (tubeTrial N hP.1 f h₀ qr s t) μ) :
    N.DualLe free (tubeTrial N hP.1 f h₀ qr s t) (N.angleExcess (tubeTrial N hP.1 f h₀ qr s t)) ε :=
  dualLe_mono (dual_long hP hV hU hsep hfar hrows hs hw hδ' ht hfree hμ hq)
    (export_bound hμ hε hB hw hs hD hwD ht.s_le (sum_long hP hV hU hsep hfar hrows hs hw hδ ht hmin hthin))

/-! ## The export -/

/-- A corner row with sine margin `τ ≥ μ` and tail constant `C ≤ Cs` from `r ≤ R` on has `ConeRows`'s properties
with the margin `μ`, the constant `Cs` and the radius `R`. -/
theorem coneRow_bounds {d : ℕ} {q : ConeLabel → ℝ} (hq : IsCornerRow d q) {τ μ C Cs r R w : ℝ}
    (hs : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, τ ≤ Real.sin (labAngle q (coneFace d P j) i))
    (ht : ∀ P : ConeLabel, 1 ≤ P.2.1 → r ≤ coneR P → ∀ j : Fin 6,
      |cornerDev d q (coneNbr d j P) - cornerDev d q P| ≤ C * Real.log (coneR P) ^ 3 / coneR P ^ 2)
    (hμ : 0 < μ) (hμτ : μ ≤ τ) (hCs : 0 ≤ Cs) (hC : C ≤ Cs) (hr : 2 ≤ r) (hR : r ≤ R) (hRw : 2 * R ≤ w)
    (hCw : 32768 * (2304 * Cs + 36) ≤ w) :
    IsCornerRow d q ∧ 0 < μ ∧ (∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, μ ≤ Real.sin (labAngle q (coneFace d P j) i)) ∧
      0 ≤ Cs ∧ (∀ P : ConeLabel, 1 ≤ P.2.1 → R ≤ coneR P → ∀ j : Fin 6,
        |cornerDev d q (coneNbr d j P) - cornerDev d q P| ≤ Cs * Real.log (coneR P) ^ 3 / coneR P ^ 2) ∧
      2 * R ≤ w ∧ 32768 * (2304 * Cs + 36) ≤ w := by
  refine ⟨hq, hμ, fun P hP j i => hμτ.trans (hs P hP j i), hCs,
    fun P hP hRP j => (ht P hP (hR.trans hRP) j).trans ?_, hRw, hCw⟩
  have hl : 0 ≤ Real.log (coneR P) := Real.log_nonneg (by linarith)
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hC (div_nonneg (pow_nonneg hl 3) (sq_nonneg _))

/-- (X)'s properties of a row with packet 10's margins (`margins_short`'s and `margins_long`'s form), zero at `h₀` and
the pins, whose angle excess has dual size at most `ε` on `free`. -/
theorem export_of_margins (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {s : ℝ} (hs : 24 ≤ s) (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {q : Fin N.V → ℝ} {μ γ ε : ℝ} (hpins : q h₀ = 0 ∧ ∀ p, N.adjB h₀ p = true → q p = 0)
    (hm : N.SineMargin q μ ∧
      (∀ x, x ≠ h₀ → N.adjB h₀ x = false → N.deg x = 6 → ∀ m : ℕ,
        rowAngle q (N.starFace x m) 2 + rowAngle q (N.starFace x (m + 5)) 1 ≤ π - γ) ∧
      ∀ p, N.adjB h₀ p = true →
        γ ≤ cornerStar N (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q F j) p ∧
        cornerStar N (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q F j) p ≤ π - γ)
    (hd : N.DualLe (Finset.univ.filter fun v => v ≠ h₀ ∧ N.adjB h₀ v = false) q (N.angleExcess q) ε) :
    (q h₀ = 0 ∧ ∀ p, N.adjB h₀ p = true → q p = 0) ∧
      N.PinnedConnected (Finset.univ.filter fun v => v ≠ h₀ ∧ N.adjB h₀ v = false) ∧ N.SineMargin q μ ∧
      (∀ f ∈ N.faces, ∀ f' ∈ N.faces, ∀ j j' : Fin 3,
        N.faceVertex f' (j' + 1) = N.faceVertex f (j + 2) → N.faceVertex f' (j' + 2) = N.faceVertex f (j + 1) →
        N.faceVertex f (j + 1) ≠ h₀ → N.faceVertex f (j + 2) ≠ h₀ →
        (N.adjB h₀ (N.faceVertex f (j + 1)) = false ∨ N.adjB h₀ (N.faceVertex f (j + 2)) = false) →
        N.angle q f j + N.angle q f' j' ≤ π - γ) ∧
      (∀ p, N.adjB h₀ p = true →
        γ ≤ cornerStar N (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q F j) p ∧
        cornerStar N (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q F j) p ≤ π - γ) ∧
      N.DualLe (Finset.univ.filter fun v => v ≠ h₀ ∧ N.adjB h₀ v = false) q (N.angleExcess q) ε :=
  ⟨hpins, pinnedConnected_free hP h₀, hm.1,
    fun _ hf _ hf' _ _ h1 h2 ha hb hpin => edge_gap_of_star hP hs hsep hfar hm.2.1 hf hf' h1 h2 ha hb hpin, hm.2.2, hd⟩

/-- **The export at one net**: with the rows `qr`, the margin `μ`, the tail constant `Cs`, the radius `R` and the scale
`w` chosen before the net (`ConeRows`, the gap `γ` of the rows, `w ≥ (D/(με))²`), every prime 6-net with `V ≥ 5` and
`FlatConeSeparated (50w²⁴)` has (X)'s `h₀` and `q`: the hub (`exists_hub`), the uniformizer, and the three cases
(no short closing; a short cylinder; a long one, `lemmaT_ii`'s height condition failing `sum_short_thin`'s). -/
theorem export_net (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {qr : ℕ → ConeLabel → ℝ} {μ γ Cs R w D ε s : ℝ}
    (hrows : ConeRows N qr (fun _ => μ) (fun _ => Cs) (fun _ => R) w) (hw : 2 ≤ w) (hμ : 0 < μ)
    (hμ3 : μ ≤ 3 / 32) (hCs : 0 ≤ Cs)
    (hγ : ∀ o, N.deg o ≠ 6 → ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j : Fin 6,
      labAngle (qr (N.deg o)) (coneFace (N.deg o) P j) 2 +
        labAngle (qr (N.deg o)) (coneFace (N.deg o) P (j + 5)) 1 ≤ π - γ)
    (hγ2 : γ ≤ 1 / 2) (hε : 0 < ε)
    (hD : 2 * √(1313280 * (1088 * (2304 * Cs + 36) + 49152) ^ 2 + 7 * 10 ^ 15 + 10156800000 + 57982058496 * 4564) +
      1167360 * (64 * (2304 * Cs + 36) + 24576) + 168600 ≤ D)
    (hwD : (D / (μ * ε)) ^ 2 ≤ w) (hs : s = 50 * w ^ 24) (hsep : N.FlatConeSeparated s) :
    ∃ h₀ : Fin N.V, N.deg h₀ = 6 ∧ ∃ q : Fin N.V → ℝ,
      (q h₀ = 0 ∧ ∀ p, N.adjB h₀ p = true → q p = 0) ∧
      N.PinnedConnected (Finset.univ.filter fun v => v ≠ h₀ ∧ N.adjB h₀ v = false) ∧
      N.SineMargin q μ ∧
      (∀ f ∈ N.faces, ∀ f' ∈ N.faces, ∀ j j' : Fin 3,
        N.faceVertex f' (j' + 1) = N.faceVertex f (j + 2) → N.faceVertex f' (j' + 2) = N.faceVertex f (j + 1) →
        N.faceVertex f (j + 1) ≠ h₀ → N.faceVertex f (j + 2) ≠ h₀ →
        (N.adjB h₀ (N.faceVertex f (j + 1)) = false ∨ N.adjB h₀ (N.faceVertex f (j + 2)) = false) →
        N.angle q f j + N.angle q f' j' ≤ π - γ) ∧
      (∀ p, N.adjB h₀ p = true →
        γ ≤ cornerStar N (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q F j) p ∧
        cornerStar N (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q F j) p ≤ π - γ) ∧
      N.DualLe (Finset.univ.filter fun v => v ≠ h₀ ∧ N.adjB h₀ v = false) q (N.angleExcess q) ε := by
  obtain ⟨-, hsc2, -, hsc4⟩ := net_scale hs hw
  obtain ⟨o₁, h₀, ho₁, hh₀, hoh, hfar⟩ := exists_hub hP (by linarith) hsep
  obtain ⟨Z, f, hU⟩ := uniformizerTarget N hP h₀
  have hμτ : ∀ o, N.deg o ≠ 6 → μ ≤ μ := fun _ _ => le_rfl
  have hδ : ∀ o, N.deg o ≠ 6 → 109440 * (1088 * (2304 * Cs + 36) + 49152) ^ 2 / w ^ 18 ≤
      109440 * (1088 * (2304 * Cs + 36) + 49152) ^ 2 / w ^ 18 := fun _ _ => le_rfl
  have hδ' : ∀ o, N.deg o ≠ 6 → 97280 * (64 * (2304 * Cs + 36) + 24576) / w ^ 3 ≤
      97280 * (64 * (2304 * Cs + 36) + 24576) / w ^ 3 := fun _ _ => le_rfl
  have hB : (0 : ℝ) ≤ 64 * (2304 * Cs + 36) + 24576 := by linarith
  have hfree : ∀ v ∈ Finset.univ.filter (fun v => v ≠ h₀ ∧ N.adjB h₀ v = false), v ≠ h₀ ∧ N.adjB h₀ v = false :=
    fun v hv => (Finset.mem_filter.1 hv).2
  have hs24 : (24 : ℝ) ≤ s := by linarith
  have h3 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨h₀, hh₀, ?_⟩
  by_cases hex : ∃ x k t, ShortClosing hP x k t
  · obtain ⟨c, -, -, σ, L₀, L₁, -, hsℓ, hmin, hC, -, -, hS1⟩ := lemmaT_ii hP hsep (by linarith) hex
    by_cases hshort : √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) < ‖latZ c‖ * (13 + 2 * Real.log ‖latZ c‖)
    · -- a short cylinder: `pieceTrial`
      have hm := margins_short hP hV hU hsep hfar hrows hs hw (by linarith) hmin hμτ hμ3 hγ hγ2
      exact ⟨_, export_of_margins hP hs24 hsep hfar (pieceTrial_pins hP hfar hsc4 f qr) hm
        (dual_thin_le hP hV hU hsep hfar hrows hs hw hδ hδ' hB hD hwD hμ hε hfree hC hsℓ hmin hshort hS1 hm.1)⟩
    · -- a long cylinder: `tubeTrial`
      have hH : 2 * seamHt ‖latZ c‖ + ‖latZ c‖ ≤ √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) - 8 * ‖latZ c‖ := by
        have e : 2 * seamHt ‖latZ c‖ + ‖latZ c‖ =
            ‖latZ c‖ * (13 + 2 * Real.log ‖latZ c‖) - 8 * ‖latZ c‖ := by
          rw [seamHt]
          ring
        rw [e]
        linarith [not_lt.1 hshort]
      obtain ⟨t, htc, ht, hthin⟩ := exists_tube_thin hP hU hsep (by linarith) hC hH ho₁ hoh hS1
      have hmin' : ∀ x k u, ShortClosing hP x k u → ‖latZ t.c‖ ≤ ‖latZ u‖ := by rw [htc]; exact hmin
      have hthin' : ∀ W : Finset (Fin N.V), (∀ v ∈ W, v ∉ t.D ∧ ∃ k u, ShortClosing hP v k u) →
          (W.card : ℝ) ≤ 4 * ‖latZ t.c‖ ^ 2 * (1 + Real.log ‖latZ t.c‖) := by rw [htc]; exact hthin
      have hm := margins_long hV hU hsep hfar hrows hs hw ht hmin' hμτ hμ3 hγ hγ2
      exact ⟨_, export_of_margins hP hs24 hsep hfar (tubeTrial_pins hP hfar hs hw qr ht) hm
        (dual_tube_le hP hV hU hsep hfar hrows hs hw hδ hδ' hB hD hwD hμ hε hfree ht hmin' hthin' hm.1)⟩
  · -- no short closing: `pieceTrial`
    have hm := margins_short hP hV hU hsep hfar hrows hs hw le_rfl (fun x k t h => absurd ⟨x, k, t, h⟩ hex) hμτ hμ3
      hγ hγ2
    exact ⟨_, export_of_margins hP hs24 hsep hfar (pieceTrial_pins hP hfar hsc4 f qr) hm
      (dual_none_le hP hV hU hsep hfar hrows hs hw hδ hδ' hB hD hwD hμ hε hfree hex hm.1)⟩

/-- **The export (X)** (`notes/e4-rest/PLAN.md` lines 28–35): there are `τ` and `g` with `0 < τ ≤ 1` and `0 < g` such
that for every `ε > 0` some `s₀` has: every prime 6-net with `V ≥ 5` and `FlatConeSeparated s`, `s ≥ s₀`, has a vertex
`h₀` of degree six and a row `q`, zero at `h₀` and the pins, with `PinnedConnected` on `free` (every other vertex),
the sine margin `τ`, the gap `g` on every edge with neither end `h₀` and not both ends pins, the pin sectors in
`[g, π − g]`, and `DualLe free q (angleExcess q) ε`. `τ` and `g` come from the corner rows at degrees 4 and 5 alone;
`s₀ = 50w²⁴` with `w` chosen from `ε`. -/
theorem trial_export :
    ∃ τ g : ℝ, 0 < τ ∧ τ ≤ 1 ∧ 0 < g ∧ ∀ ε > 0, ∃ s₀ : ℝ, ∀ N : Net, N.IsPrimeSixNet → 5 ≤ N.V →
      ∀ s : ℝ, s₀ ≤ s → N.FlatConeSeparated s →
      ∃ h₀ : Fin N.V, N.deg h₀ = 6 ∧ ∃ q : Fin N.V → ℝ,
        (q h₀ = 0 ∧ ∀ p, N.adjB h₀ p = true → q p = 0) ∧
        N.PinnedConnected (Finset.univ.filter fun v => v ≠ h₀ ∧ N.adjB h₀ v = false) ∧
        N.SineMargin q τ ∧
        (∀ f ∈ N.faces, ∀ f' ∈ N.faces, ∀ j j' : Fin 3,
          N.faceVertex f' (j' + 1) = N.faceVertex f (j + 2) → N.faceVertex f' (j' + 2) = N.faceVertex f (j + 1) →
          N.faceVertex f (j + 1) ≠ h₀ → N.faceVertex f (j + 2) ≠ h₀ →
          (N.adjB h₀ (N.faceVertex f (j + 1)) = false ∨ N.adjB h₀ (N.faceVertex f (j + 2)) = false) →
          N.angle q f j + N.angle q f' j' ≤ π - g) ∧
        (∀ p, N.adjB h₀ p = true →
          g ≤ cornerStar N (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q F j) p ∧
          cornerStar N (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q F j) p ≤ π - g) ∧
        N.DualLe (Finset.univ.filter fun v => v ≠ h₀ ∧ N.adjB h₀ v = false) q (N.angleExcess q) ε := by
  obtain ⟨q₄, hq₄⟩ := cornerRowExists_four
  obtain ⟨q₅, hq₅⟩ := cornerRowExists_five
  obtain ⟨τ₄, hτ₄, hs₄⟩ := hq₄.sine
  obtain ⟨τ₅, hτ₅, hs₅⟩ := hq₅.sine
  obtain ⟨g₄, hg₄, hgap₄⟩ := hq₄.gap
  obtain ⟨g₅, hg₅, hgap₅⟩ := hq₅.gap
  obtain ⟨C₄, r₄, hr₄, ht₄⟩ := hq₄.tail
  obtain ⟨C₅, r₅, hr₅, ht₅⟩ := hq₅.tail
  obtain ⟨qr, hqr4, hqr5⟩ : ∃ qr : ℕ → ConeLabel → ℝ, qr 4 = q₄ ∧ qr 5 = q₅ :=
    ⟨fun d => if d = 4 then q₄ else q₅, by simp, by simp⟩
  obtain ⟨μ, hμ0, hμ3, hμ4, hμ5⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ 3 / 32 ∧ μ ≤ τ₄ ∧ μ ≤ τ₅ :=
    ⟨min (min τ₄ τ₅) (3 / 32), lt_min (lt_min hτ₄ hτ₅) (by norm_num), min_le_right _ _,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩
  obtain ⟨γ, hγ0, hγ2, hγ4, hγ5⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 2 ∧ γ ≤ g₄ ∧ γ ≤ g₅ :=
    ⟨min (min g₄ g₅) (1 / 2), lt_min (lt_min hg₄ hg₅) (by norm_num), min_le_right _ _,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩
  obtain ⟨Cs, hCs, hC4, hC5⟩ : ∃ Cs : ℝ, 0 ≤ Cs ∧ C₄ ≤ Cs ∧ C₅ ≤ Cs :=
    ⟨max (max C₄ C₅) 0, le_max_right _ _, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _)⟩
  obtain ⟨R, hR4, hR5⟩ : ∃ R : ℝ, r₄ ≤ R ∧ r₅ ≤ R := ⟨max r₄ r₅, le_max_left _ _, le_max_right _ _⟩
  refine ⟨μ, γ, hμ0, by linarith, hγ0, fun ε hε => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, 2 * √(1313280 * (1088 * (2304 * Cs + 36) + 49152) ^ 2 + 7 * 10 ^ 15 + 10156800000 +
      57982058496 * 4564) + 1167360 * (64 * (2304 * Cs + 36) + 24576) + 168600 ≤ D := ⟨_, le_rfl⟩
  obtain ⟨w, hw, hwD, hwR, hwC⟩ :
      ∃ w : ℝ, 2 ≤ w ∧ (D / (μ * ε)) ^ 2 ≤ w ∧ 2 * R ≤ w ∧ 32768 * (2304 * Cs + 36) ≤ w :=
    ⟨max (max 2 ((D / (μ * ε)) ^ 2)) (max (2 * R) (32768 * (2304 * Cs + 36))),
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨50 * w ^ 24, fun N hP hV s hs hsep => ?_⟩
  have hdeg : ∀ o, N.deg o ≠ 6 → N.deg o = 4 ∨ N.deg o = 5 := fun o ho => by
    rcases deg_mem hP hV o with h | h | h
    exacts [Or.inl h, Or.inr h, absurd h ho]
  have hrows : ConeRows N qr (fun _ => μ) (fun _ => Cs) (fun _ => R) w := fun o ho => by
    rcases hdeg o ho with h | h <;> rw [h]
    · rw [hqr4]
      exact coneRow_bounds hq₄ hs₄ ht₄ hμ0 hμ4 hCs hC4 hr₄ hR4 hwR hwC
    · rw [hqr5]
      exact coneRow_bounds hq₅ hs₅ ht₅ hμ0 hμ5 hCs hC5 hr₅ hR5 hwR hwC
  have hγg : ∀ o, N.deg o ≠ 6 → ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j : Fin 6,
      labAngle (qr (N.deg o)) (coneFace (N.deg o) P j) 2 +
        labAngle (qr (N.deg o)) (coneFace (N.deg o) P (j + 5)) 1 ≤ π - γ := fun o ho P hP1 j => by
    rcases hdeg o ho with h | h <;> rw [h]
    · rw [hqr4]
      linarith [hgap₄ P hP1 j]
    · rw [hqr5]
      linarith [hgap₅ P hP1 j]
  exact export_net hP hV hrows hw hμ0 hμ3 hCs hγg hγ2 hε hD hwD rfl (flatConeSeparated_anti hsep hs)

end

end FixedSep.TrialExport
