import FixedSep.Embed
import IdealPrime.AsmDevelop
import IdealPrime.AsmPolygon

/-!
# The assembly, packet A4: the embedding

Spec `notes/g1-specs/2026-11-06-idealprime-asm-embed.md` (parent `notes/g1-specs/2026-11-06-idealprime-assembly.md`,
A4): F's packet 5 (`FixedSep/Embed.lean`) for a hub of any degree `n ≥ 3` with boundary turns in `[0, π)`. The
polygon is `H k = z (lv ((n − 1) k))`, the pins backwards; `InPolyN` says a point is strictly left of all its edges.

* `poly_left`, `poly_inj`, `poly_inside`, `poly_outside`: A3 for the pin polygon;
* `disk_degree_one`, `face_unique`: (N), as F's;
* `face_near`: (L), generic points near a vertex all of whose faces are counterclockwise under positions `Z`, with
  corner arguments adding up to `2π`, lie in the open `Z`-triangle of a face at it; at a free vertex `Z = z`, at a pin
  `Z` puts the hub at a virtual position `w` outside (`pin_virtual`);
* `free_inside`, `pos_inj`, `closed_poly`, `corner_of_closed`, `development_embedsN`: (E);
* `Realizable.exists_embedding`: the instance, A2's development with (E).

Changes from F (G1 2026-11-06 17:26, APPROVE WITH FIXES): the pin case of `corner_of_closed` no longer uses strict
convexity at the pin (false for a zero turn) but (L) at the virtual hub, uniformly for every vertex; generic points
avoid the `Z`-lines as well as the disk lines (`exists_genericZ`, fix 1); `inPolyN_iff` and `closed_poly` are stated
over all link indices (fix 2).
-/

set_option autoImplicit false

namespace IdealPrime.AsmEmb

open FixedSep Net DualCocycle FixedSep.Develop FixedSep.ConvexTurn FixedSep.Embed IdealPrime.AsmDev
open Complex Finset
open scoped Real

noncomputable section

variable {N : Net}

/-- `y` lies strictly left of every edge of the polygon `H k = z (lv ((n − 1) k))`, `n = deg h₀`. -/
def InPolyN (N : Net) (h₀ : Fin N.V) (z : Fin N.V → ℂ) (y : ℂ) : Prop :=
  ∀ k < N.deg h₀, 0 < orient (z (N.lv h₀ ((N.deg h₀ - 1) * k))) (z (N.lv h₀ ((N.deg h₀ - 1) * (k + 1)))) y

instance (h₀ : Fin N.V) (z : Fin N.V → ℂ) (y : ℂ) : Decidable (InPolyN N h₀ z y) := by
  unfold InPolyN
  infer_instance

variable {h₀ : Fin N.V} {z : Fin N.V → ℂ} {θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ} {τ : Fin N.V → ℝ}

/-! ## The pin polygon -/

theorem mul_succ_eq (n k : ℕ) : (n - 1) * (k + 1) = (n - 1) * k + (n - 1) := by ring

/-- Reflection: for `F` of period `n`, the values at `(n − 1)(k + 1)`, `k < n`, are the values at `0, …, n − 1`. -/
theorem sum_reflect {n : ℕ} (hn : 0 < n) (F : ℕ → ℝ) (hF : ∀ m r, F (n * m + r) = F r) :
    ∑ k ∈ range n, F ((n - 1) * (k + 1)) = ∑ k ∈ range n, F k := by
  rw [← sum_range_reflect F n]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.1 hk
  have e1 : (n - 1) * (k + 1) = n * k + (n - 1 - k) := by
    have : n * k = (n - 1) * k + k := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      ring
    rw [mul_succ_eq, this]
    omega
  rw [e1, hF]

theorem poly_DF (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀) (k : ℕ) :
    DF N h₀ (N.lv h₀ ((N.deg h₀ - 1) * k)) (N.lv h₀ ((N.deg h₀ - 1) * (k + 1))) := by
  have e := DF_rev_arc hN hL h3 ((N.deg h₀ - 1) * (k + 1))
  rwa [show (N.deg h₀ - 1) * (k + 1) + 1 = (N.deg h₀ - 1) * k + N.deg h₀ by rw [mul_succ_eq]; omega,
    lv_add_deg hN hL] at e

theorem poly_period (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (k : ℕ) :
    z (N.lv h₀ ((N.deg h₀ - 1) * (k + N.deg h₀))) = z (N.lv h₀ ((N.deg h₀ - 1) * k)) := by
  rw [show (N.deg h₀ - 1) * (k + N.deg h₀) = N.deg h₀ * (N.deg h₀ - 1) + (N.deg h₀ - 1) * k by ring,
    lv_mul_add hN hL]

theorem poly_mod (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (k : ℕ) :
    z (N.lv h₀ ((N.deg h₀ - 1) * k)) = z (N.lv h₀ ((N.deg h₀ - 1) * (k % N.deg h₀))) := by
  conv_lhs => rw [← Nat.mod_add_div k (N.deg h₀)]
  rw [show (N.deg h₀ - 1) * (k % N.deg h₀ + N.deg h₀ * (k / N.deg h₀)) =
    N.deg h₀ * ((N.deg h₀ - 1) * (k / N.deg h₀)) + (N.deg h₀ - 1) * (k % N.deg h₀) by ring, lv_mul_add hN hL]

/-- The pin polygon's turns: the step `H (k+1) → H (k+2)` is the step `H k → H (k+1)` turned left by `τ` at
`H (k+1)` and scaled. -/
theorem poly_turns (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hT : TurningN N h₀ (N.deg h₀) z τ) :
    ∃ r : ℕ → ℝ, (∀ k, 0 < r k) ∧ ∀ k, z (N.lv h₀ ((N.deg h₀ - 1) * (k + 2))) -
      z (N.lv h₀ ((N.deg h₀ - 1) * (k + 1))) = r k * exp (τ (N.lv h₀ ((N.deg h₀ - 1) * (k + 1))) * I) *
        (z (N.lv h₀ ((N.deg h₀ - 1) * (k + 1))) - z (N.lv h₀ ((N.deg h₀ - 1) * k))) := by
  choose r hr hrT using fun i => (hT.1 i).2.2
  refine ⟨fun k => r ((N.deg h₀ - 1) * (k + 1)), fun k => hr _, fun k => ?_⟩
  have e := hrT ((N.deg h₀ - 1) * (k + 1))
  rw [show (N.deg h₀ - 1) * (k + 1) + N.deg h₀ - 1 = (N.deg h₀ - 1) * (k + 2) by
      rw [show (N.deg h₀ - 1) * (k + 2) = (N.deg h₀ - 1) * (k + 1) + (N.deg h₀ - 1) by ring]; omega,
    show (N.deg h₀ - 1) * (k + 1) + 1 = (N.deg h₀ - 1) * k + N.deg h₀ by rw [mul_succ_eq]; omega,
    lv_add_deg hN hL] at e
  exact e

theorem poly_tau_period (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (k : ℕ) :
    τ (N.lv h₀ ((N.deg h₀ - 1) * (k + N.deg h₀ + 1))) = τ (N.lv h₀ ((N.deg h₀ - 1) * (k + 1))) := by
  rw [show (N.deg h₀ - 1) * (k + N.deg h₀ + 1) = N.deg h₀ * (N.deg h₀ - 1) + (N.deg h₀ - 1) * (k + 1) by ring,
    lv_mul_add hN hL]

theorem poly_tau_sum (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hT : TurningN N h₀ (N.deg h₀) z τ) :
    ∑ k ∈ range (N.deg h₀), τ (N.lv h₀ ((N.deg h₀ - 1) * (k + 1))) = 2 * π :=
  (sum_reflect (by omega) (fun i => τ (N.lv h₀ i)) fun m r => congrArg τ (lv_mul_add hN hL m r)).trans hT.2

theorem poly_h01 (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hD : Developed N h₀ z θ) :
    z (N.lv h₀ ((N.deg h₀ - 1) * 1)) ≠ z (N.lv h₀ ((N.deg h₀ - 1) * 0)) := by
  have e := ne_of_DF hD (poly_DF hN hL h3 0)
  rw [zero_add] at e
  exact e.symm

/-- (CT≤) for the pin polygon. -/
theorem poly_left (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hD : Developed N h₀ z θ) (hT : TurningN N h₀ (N.deg h₀) z τ) (k j : ℕ) :
    0 ≤ orient (z (N.lv h₀ ((N.deg h₀ - 1) * k))) (z (N.lv h₀ ((N.deg h₀ - 1) * (k + 1))))
      (z (N.lv h₀ ((N.deg h₀ - 1) * j))) := by
  obtain ⟨r, hr, hturn⟩ := poly_turns hN hL h3 hT
  exact AsmPoly.left_of_turns (fun k => z (N.lv h₀ ((N.deg h₀ - 1) * k))) r
    (fun k => τ (N.lv h₀ ((N.deg h₀ - 1) * (k + 1)))) (poly_period hN hL) (poly_h01 hN hL h3 hD) hr hturn
    (fun k => (hT.1 _).1) (poly_tau_period hN hL) (poly_tau_sum hN hL h3 hT) k j

/-- (BI) for the pin polygon. -/
theorem poly_inj (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hD : Developed N h₀ z θ) (hT : TurningN N h₀ (N.deg h₀) z τ) {m m' : ℕ}
    (h : m % N.deg h₀ ≠ m' % N.deg h₀) :
    z (N.lv h₀ ((N.deg h₀ - 1) * m)) ≠ z (N.lv h₀ ((N.deg h₀ - 1) * m')) := by
  obtain ⟨r, hr, hturn⟩ := poly_turns hN hL h3 hT
  have hI := AsmPoly.inj_of_turns (fun k => z (N.lv h₀ ((N.deg h₀ - 1) * k))) r
    (fun k => τ (N.lv h₀ ((N.deg h₀ - 1) * (k + 1)))) (poly_period hN hL) (poly_h01 hN hL h3 hD) hr hturn
    (fun k => (hT.1 _).1) (fun k => (hT.1 _).2.1) (poly_tau_period hN hL) (poly_tau_sum hN hL h3 hT)
  have hn : 0 < N.deg h₀ := by omega
  rw [poly_mod (z := z) hN hL m, poly_mod (z := z) hN hL m']
  have ha := Nat.mod_lt m hn
  have hb := Nat.mod_lt m' hn
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have := hI (m % N.deg h₀) (d := m' % N.deg h₀ - m % N.deg h₀) (by omega) (by omega)
    rw [show m % N.deg h₀ + (m' % N.deg h₀ - m % N.deg h₀) = m' % N.deg h₀ by omega] at this
    exact fun e => this e.symm
  · have := hI (m' % N.deg h₀) (d := m % N.deg h₀ - m' % N.deg h₀) (by omega) (by omega)
    rw [show m' % N.deg h₀ + (m % N.deg h₀ - m' % N.deg h₀) = m % N.deg h₀ by omega] at this
    exact this

theorem poly_all (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀) {y : ℂ}
    (hy : InPolyN N h₀ z y) (k : ℕ) :
    0 < orient (z (N.lv h₀ ((N.deg h₀ - 1) * k))) (z (N.lv h₀ ((N.deg h₀ - 1) * (k + 1)))) y := by
  have hn : 0 < N.deg h₀ := by omega
  rw [poly_mod (z := z) hN hL k, poly_mod (z := z) hN hL (k + 1),
    (Nat.mod_add_mod k (N.deg h₀) 1).symm,
    ← poly_mod (z := z) hN hL (k % N.deg h₀ + 1)]
  exact hy _ (Nat.mod_lt _ hn)

/-- (WN≤) for the pin polygon, inside. -/
theorem poly_inside (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hT : TurningN N h₀ (N.deg h₀) z τ) {y : ℂ} (hy : InPolyN N h₀ z y) :
    ∑ j ∈ range (N.deg h₀), arg ((z (N.lv h₀ ((N.deg h₀ - 1) * (j + 1))) - y) /
      (z (N.lv h₀ ((N.deg h₀ - 1) * j)) - y)) = 2 * π := by
  obtain ⟨r, hr, hturn⟩ := poly_turns hN hL h3 hT
  exact AsmPoly.winding_turns_inside_le (fun k => z (N.lv h₀ ((N.deg h₀ - 1) * k))) r
    (fun k => τ (N.lv h₀ ((N.deg h₀ - 1) * (k + 1)))) (poly_period hN hL) hr hturn (fun k => (hT.1 _).1)
    (fun k => (hT.1 _).2.1) (poly_tau_sum hN hL h3 hT) (poly_all hN hL h3 hy)

/-- (WN≤) for the pin polygon, outside: a point strictly right of a polygon edge line. -/
theorem poly_outside (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hT : TurningN N h₀ (N.deg h₀) z τ) {y : ℂ} {k₀ : ℕ}
    (hy : orient (z (N.lv h₀ ((N.deg h₀ - 1) * k₀))) (z (N.lv h₀ ((N.deg h₀ - 1) * (k₀ + 1)))) y < 0) :
    ∑ j ∈ range (N.deg h₀), arg ((z (N.lv h₀ ((N.deg h₀ - 1) * (j + 1))) - y) /
      (z (N.lv h₀ ((N.deg h₀ - 1) * j)) - y)) = 0 := by
  obtain ⟨r, hr, hturn⟩ := poly_turns hN hL h3 hT
  exact AsmPoly.winding_turns_outside_le (fun k => z (N.lv h₀ ((N.deg h₀ - 1) * k))) r
    (fun k => τ (N.lv h₀ ((N.deg h₀ - 1) * (k + 1)))) (poly_period hN hL) hr hturn (fun k => (hT.1 _).1)
    (poly_tau_period hN hL) (poly_tau_sum hN hL h3 hT) hy

/-- A generic point is on no line `pₖ → pₖ₊₁`. -/
theorem poly_line (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀) {y : ℂ}
    (hy : ∀ x x', DF N h₀ x x' → orient (z x) (z x') y ≠ 0) (k : ℕ) :
    orient (z (N.lv h₀ k)) (z (N.lv h₀ (k + 1))) y ≠ 0 := by
  intro h0
  apply hy _ _ (DF_rev_arc hN hL h3 k)
  rw [orient_swap, h0, neg_zero]

theorem pred_mul_pred (n k : ℕ) (hn : 2 ≤ n) : (n - 1) * ((n - 1) * k) = n * ((n - 2) * k) + k := by
  obtain ⟨c, rfl⟩ : ∃ c, n = c + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show c + 2 - 1 = c + 1 by omega]
  ring

/-- `InPolyN` over all link indices: strictly left of every polygon edge `pₖ₊₁ → pₖ`. -/
theorem inPolyN_iff (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀) (y : ℂ) :
    InPolyN N h₀ z y ↔ ∀ k, 0 < orient (z (N.lv h₀ (k + 1))) (z (N.lv h₀ k)) y := by
  constructor
  · intro hy k
    have e := poly_all (z := z) hN hL h3 hy ((N.deg h₀ - 1) * (k + 1))
    rwa [pred_mul_pred _ _ (by omega), lv_mul_add hN hL, mul_succ_eq, pred_mul_pred _ _ (by omega),
      show N.deg h₀ * ((N.deg h₀ - 2) * (k + 1)) + (k + 1) + (N.deg h₀ - 1) =
        N.deg h₀ * ((N.deg h₀ - 2) * (k + 1)) + (k + N.deg h₀) by omega, lv_mul_add hN hL, lv_add_deg hN hL] at e
  · intro hy k _
    have e := hy ((N.deg h₀ - 1) * (k + 1))
    rwa [show (N.deg h₀ - 1) * (k + 1) + 1 = (N.deg h₀ - 1) * k + N.deg h₀ by rw [mul_succ_eq]; omega,
      lv_add_deg hN hL] at e

/-! ## (N) -/

theorem angAt_swapN (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀) {y : ℂ}
    (hy : ∀ x x', DF N h₀ x x' → orient (z x) (z x') y ≠ 0) {x x' : Fin N.V} (hd : (x, x') ∈ N.dedges) :
    angAt N h₀ z y x' x = -angAt N h₀ z y x x' := by
  by_cases hx : x = h₀
  · rw [hx, angAt_hub_left, angAt_hub_right, neg_zero]
  by_cases hx' : x' = h₀
  · rw [hx', angAt_hub_left, angAt_hub_right, neg_zero]
  rw [angAt_of_ne hx' hx, angAt_of_ne hx hx']
  rcases DF_or_hex hN hL hd hx hx' with h | ⟨k, rfl, rfl⟩
  · exact arg_div_swap (hy _ _ h)
  · exact arg_div_swap (poly_line hN hL h3 hy k)

/-- A face's angle sum: its winding if it is a disk face, plus the angle of the boundary edge it holds. -/
theorem face_splitN (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (y : ℂ)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    angAt N h₀ z y f.1 f.2.1 + angAt N h₀ z y f.2.1 f.2.2 + angAt N h₀ z y f.2.2 f.1 =
      (if ¬∃ a, N.faceVertex f a = h₀ then
        arg ((z f.2.1 - y) / (z f.1 - y)) + arg ((z f.2.2 - y) / (z f.2.1 - y)) + arg ((z f.1 - y) / (z f.2.2 - y))
        else 0) +
      ∑ k ∈ range (N.deg h₀), if (N.lv h₀ k, N.lv h₀ (k + 1)) ∈ fedges f then
        angAt N h₀ z y (N.lv h₀ k) (N.lv h₀ (k + 1)) else 0 := by
  by_cases hh : ∃ a, N.faceVertex f a = h₀
  · rw [if_neg (not_not.2 hh), zero_add]
    obtain ⟨a, ha⟩ := hh
    obtain ⟨k, hkn, hk1, hk2⟩ := hub_opposite hN hL hf ha
    rw [Finset.sum_eq_single k]
    · rw [if_pos, face_sum_rot (angAt N h₀ z y) f a, ha, angAt_hub_left, angAt_hub_right, zero_add, add_zero,
        ← hk1, ← hk2]
      have e := corner_mem_fedges f (a + 1)
      rwa [fin3_add_one_add_one, ← hk1, ← hk2] at e
    · intro k' hk' hne
      rw [if_neg]
      intro hmem
      obtain ⟨j, hj1, hj2⟩ := exists_corner_of_mem_fedges hmem
      have hl := lv_ne hN hL k'
      have hja : j ≠ a := fun e => hl.1 (by rw [← hj1, e, ha])
      have hj1a : j + 1 ≠ a := fun e => hl.2.2 (by rw [← hj2, e, ha])
      rw [fin3_eq_add_one hja hj1a, ← hk1] at hj1
      exact hne (lv_inj hN hL hkn (Finset.mem_range.1 hk') hj1).symm
    · intro hk
      exact absurd (Finset.mem_range.2 hkn) hk
  · rw [if_pos hh]
    have h1 : f.1 ≠ h₀ := fun e => hh ⟨0, e⟩
    have h2 : f.2.1 ≠ h₀ := fun e => hh ⟨1, e⟩
    have h3 : f.2.2 ≠ h₀ := fun e => hh ⟨2, e⟩
    rw [angAt_of_ne h1 h2, angAt_of_ne h2 h3, angAt_of_ne h3 h1, Finset.sum_eq_zero, add_zero]
    intro k _
    rw [if_neg]
    intro hm
    exact not_DF_hex hN hL k ⟨f, hf, hh, hm⟩

/-- The disk faces' windings and the boundary edges' angles sum to 0. -/
theorem disk_sumN (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀) {y : ℂ}
    (hy : ∀ x x', DF N h₀ x x' → orient (z x) (z x') y ≠ 0) :
    (N.faces.map fun f => if ¬∃ a, N.faceVertex f a = h₀ then
        arg ((z f.2.1 - y) / (z f.1 - y)) + arg ((z f.2.2 - y) / (z f.2.1 - y)) + arg ((z f.1 - y) / (z f.2.2 - y))
        else 0).sum + ∑ k ∈ range (N.deg h₀), angAt N h₀ z y (N.lv h₀ k) (N.lv h₀ (k + 1)) = 0 := by
  have e0 := sum_faces_eq_zero hN (angAt N h₀ z y) (fun x x' hd => angAt_swapN hN hL h3 hy hd)
  rw [List.map_congr_left (fun f hf => face_splitN hN hL y hf), List.sum_map_add, lsum_fsum] at e0
  refine Eq.trans ?_ e0
  congr 1
  exact Finset.sum_congr rfl fun k _ =>
    (sum_faces_ite hN (dedges_of_mem_linkArcs (lv_arc hN hL k)).2.1 _).symm

/-- The polygon's winding at a generic point is minus the sum of the angles of the edges `pₖ → pₖ₊₁`. -/
theorem poly_sum (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀) {y : ℂ}
    (hy : ∀ x x', DF N h₀ x x' → orient (z x) (z x') y ≠ 0) :
    ∑ j ∈ range (N.deg h₀), arg ((z (N.lv h₀ ((N.deg h₀ - 1) * (j + 1))) - y) /
      (z (N.lv h₀ ((N.deg h₀ - 1) * j)) - y)) =
      -∑ k ∈ range (N.deg h₀), angAt N h₀ z y (N.lv h₀ k) (N.lv h₀ (k + 1)) := by
  have e := sum_reflect (n := N.deg h₀) (by omega) (fun i => arg ((z (N.lv h₀ i) - y) / (z (N.lv h₀ (i + 1)) - y)))
    fun m r => by
      simp only
      rw [lv_mul_add hN hL, show N.deg h₀ * m + r + 1 = N.deg h₀ * m + (r + 1) by ring, lv_mul_add hN hL]
  calc ∑ j ∈ range (N.deg h₀), arg ((z (N.lv h₀ ((N.deg h₀ - 1) * (j + 1))) - y) /
        (z (N.lv h₀ ((N.deg h₀ - 1) * j)) - y))
      = ∑ j ∈ range (N.deg h₀), arg ((z (N.lv h₀ ((N.deg h₀ - 1) * (j + 1))) - y) /
          (z (N.lv h₀ ((N.deg h₀ - 1) * (j + 1) + 1)) - y)) :=
        Finset.sum_congr rfl fun j _ => by
          rw [show (N.deg h₀ - 1) * (j + 1) + 1 = (N.deg h₀ - 1) * j + N.deg h₀ by rw [mul_succ_eq]; omega,
            lv_add_deg hN hL]
    _ = ∑ k ∈ range (N.deg h₀), arg ((z (N.lv h₀ k) - y) / (z (N.lv h₀ (k + 1)) - y)) := e
    _ = ∑ k ∈ range (N.deg h₀), -angAt N h₀ z y (N.lv h₀ k) (N.lv h₀ (k + 1)) :=
        Finset.sum_congr rfl fun k _ => by
          obtain ⟨h1, -, h2⟩ := lv_ne hN hL k
          rw [angAt_of_ne (Ne.symm h1) h2, arg_div_swap (poly_line hN hL h3 hy k)]
    _ = -∑ k ∈ range (N.deg h₀), angAt N h₀ z y (N.lv h₀ k) (N.lv h₀ (k + 1)) := Finset.sum_neg_distrib _

/-- (N): at a point on no line through the ends of a disk edge, the number of disk faces whose open developed
triangle holds it is 1 inside the polygon and 0 outside. -/
theorem disk_degree_one (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hD : Developed N h₀ z θ) (hT : TurningN N h₀ (N.deg h₀) z τ) {y : ℂ}
    (hy : ∀ x x', DF N h₀ x x' → orient (z x) (z x') y ≠ 0) :
    (N.faces.filter fun f => (¬∃ a, N.faceVertex f a = h₀) ∧ InTri z y f).length =
      if InPolyN N h₀ z y then 1 else 0 := by
  have e : 2 * π * ((N.faces.filter fun f => (¬∃ a, N.faceVertex f a = h₀) ∧ InTri z y f).length : ℝ) =
      ∑ j ∈ range (N.deg h₀), arg ((z (N.lv h₀ ((N.deg h₀ - 1) * (j + 1))) - y) /
        (z (N.lv h₀ ((N.deg h₀ - 1) * j)) - y)) := by
    have e1 := disk_sumN hN hL h3 hy
    rw [sum_disk_winding hD hy] at e1
    rw [poly_sum hN hL h3 hy]
    linarith
  obtain ⟨L, hLe⟩ : ∃ L, (N.faces.filter fun f => (¬∃ a, N.faceVertex f a = h₀) ∧ InTri z y f).length = L :=
    ⟨_, rfl⟩
  rw [hLe] at e ⊢
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  split_ifs with hin
  · rw [poly_inside hN hL h3 hT hin] at e
    exact_mod_cast mul_left_cancel₀ hπ (e.trans (mul_one _).symm)
  · obtain ⟨k, -, hk⟩ : ∃ k < N.deg h₀, orient (z (N.lv h₀ ((N.deg h₀ - 1) * k)))
        (z (N.lv h₀ ((N.deg h₀ - 1) * (k + 1)))) y ≤ 0 := by
      unfold InPolyN at hin
      push Not at hin
      exact hin
    rw [poly_outside hN hL h3 hT (lt_of_le_of_ne hk (hy _ _ (poly_DF hN hL h3 k)))] at e
    exact_mod_cast (mul_eq_zero.1 e).resolve_left hπ

/-- At a generic point, at most one disk face's open developed triangle holds it. -/
theorem face_uniqueN (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hD : Developed N h₀ z θ) (hT : TurningN N h₀ (N.deg h₀) z τ) {y : ℂ}
    (hy : ∀ x x', DF N h₀ x x' → orient (z x) (z x') y ≠ 0) {f f' : Fin N.V × Fin N.V × Fin N.V}
    (hf : f ∈ N.faces) (hf' : f' ∈ N.faces) (hno : ¬∃ a, N.faceVertex f a = h₀)
    (hno' : ¬∃ a, N.faceVertex f' a = h₀) (hi : InTri z y f) (hi' : InTri z y f') : f = f' := by
  by_contra hne
  have hsub : [f, f'] ⊆ N.faces.filter fun g => (¬∃ a, N.faceVertex g a = h₀) ∧ InTri z y g := by
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact List.mem_filter.2 ⟨hf, decide_eq_true ⟨hno, hi⟩⟩
    · rw [List.mem_singleton] at hg
      subst hg
      exact List.mem_filter.2 ⟨hf', decide_eq_true ⟨hno', hi'⟩⟩
  have hle := (List.subperm_of_subset (List.nodup_cons.2 ⟨by simpa using hne, List.nodup_singleton _⟩)
    hsub).length_le
  rw [disk_degree_one hN hL h3 hD hT hy] at hle
  split_ifs at hle <;> simp at hle

/-! ## (L): covering near a vertex -/

theorem orient_rot (Z : Fin N.V → ℂ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    orient (Z (N.faceVertex f j)) (Z (N.faceVertex f (j + 1))) (Z (N.faceVertex f (j + 2))) =
      orient (Z f.1) (Z f.2.1) (Z f.2.2) := by
  obtain ⟨a, b, c⟩ := f
  fin_cases j
  · rfl
  · exact orient_cycle _ _ _
  · exact (orient_cycle _ _ _).symm

theorem inTri_edge {Z : Fin N.V → ℂ} {y : ℂ} {g : Fin N.V × Fin N.V × Fin N.V} (h : InTri Z y g) (j : Fin 3) :
    0 < orient (Z (N.faceVertex g j)) (Z (N.faceVertex g (j + 1))) y := by
  obtain ⟨a, b, c⟩ := g
  obtain ⟨h1, h2, h3⟩ := h
  fin_cases j
  · exact h1
  · exact h2
  · exact h3

/-- The unmasked angle is antisymmetric off the line, and when the two positions coincide. -/
theorem arg_swap_gen {a b y : ℂ} (h : a ≠ b → orient a b y ≠ 0) :
    arg ((a - y) / (b - y)) = -arg ((b - y) / (a - y)) := by
  by_cases hab : a = b
  · subst hab
    by_cases hay : a - y = 0
    · rw [hay, div_zero, Complex.arg_zero, neg_zero]
    · rw [div_self hay, Complex.arg_one, neg_zero]
  · exact arg_div_swap (h hab)

theorem ne_of_orient_pos {a b c : ℂ} (h : 0 < orient a b c) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [e, orient_same] at h; exact lt_irrefl _ h
  · rw [e, orient_self_right] at h; exact lt_irrefl _ h
  · rw [e, orient_self_left] at h; exact lt_irrefl _ h

/-- (WN) for a counterclockwise face under positions `Z` and a point off its edge lines. -/
theorem face_windingZ (Z : Fin N.V → ℂ) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (hpos : 0 < orient (Z f.1) (Z f.2.1) (Z f.2.2)) {y : ℂ}
    (hy : ∀ a b, (a, b) ∈ N.dedges → Z a ≠ Z b → orient (Z a) (Z b) y ≠ 0) :
    arg ((Z f.2.1 - y) / (Z f.1 - y)) + arg ((Z f.2.2 - y) / (Z f.2.1 - y)) + arg ((Z f.1 - y) / (Z f.2.2 - y)) =
      if InTri Z y f then 2 * π else 0 := by
  obtain ⟨n1, n2, n3⟩ := ne_of_orient_pos hpos
  split_ifs with hc
  · exact winding_triangle_inside hpos hc.1 hc.2.1 hc.2.2
  · apply winding_triangle_outside hpos
    have h1 : orient (Z f.1) (Z f.2.1) y ≠ 0 := hy _ _ (mem_dedges_of_mem hf (corner_mem_fedges f 0)) n1
    have h2 : orient (Z f.2.1) (Z f.2.2) y ≠ 0 := hy _ _ (mem_dedges_of_mem hf (corner_mem_fedges f 1)) n2
    have h3 : orient (Z f.2.2) (Z f.1) y ≠ 0 := hy _ _ (mem_dedges_of_mem hf (corner_mem_fedges f 2)) n3
    by_contra hc'
    push Not at hc'
    exact hc ⟨lt_of_le_of_ne hc'.1 h1.symm, lt_of_le_of_ne hc'.2.1 h2.symm, lt_of_le_of_ne hc'.2.2 h3.symm⟩

/-- At a corner at `x`, the angle subtended by the opposite edge is the face's winding less the angles of the two
edges at `x`. -/
theorem corner_splitZ (Z : Fin N.V → ℂ) {x : Fin N.V}
    (hpos : ∀ f ∈ N.faces, (∃ j, N.faceVertex f j = x) → 0 < orient (Z f.1) (Z f.2.1) (Z f.2.2)) {y : ℂ}
    (hy : ∀ a b, (a, b) ∈ N.dedges → Z a ≠ Z b → orient (Z a) (Z b) y ≠ 0)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (j : Fin 3) :
    (if N.faceVertex f j = x then arg ((Z (N.faceVertex f (j + 2)) - y) / (Z (N.faceVertex f (j + 1)) - y))
      else 0) =
      (if N.faceVertex f j = x then (if InTri Z y f then 2 * π else 0) else 0) -
        (if N.faceVertex f j = x then
          arg ((Z (N.faceVertex f (j + 1)) - y) / (Z x - y)) + arg ((Z x - y) / (Z (N.faceVertex f (j + 2)) - y))
          else 0) := by
  by_cases hj : N.faceVertex f j = x
  · rw [if_pos hj, if_pos hj, if_pos hj]
    have hW := face_windingZ Z hf (hpos f hf ⟨j, hj⟩) hy
    rw [face_sum_rot (fun a b => arg ((Z b - y) / (Z a - y))) f j, hj] at hW
    rw [← hW]
    ring
  · rw [if_neg hj, if_neg hj, if_neg hj, sub_zero]

/-- At a point off the `Z`-lines, the corner angles at `x` sum to `2π` times the number of faces at `x` holding it. -/
theorem starArg_eqZ (hN : N.ClosedOriented) (Z : Fin N.V → ℂ) {x : Fin N.V}
    (hpos : ∀ f ∈ N.faces, (∃ j, N.faceVertex f j = x) → 0 < orient (Z f.1) (Z f.2.1) (Z f.2.2)) {y : ℂ}
    (hy : ∀ a b, (a, b) ∈ N.dedges → Z a ≠ Z b → orient (Z a) (Z b) y ≠ 0) :
    starArg N Z x y = (N.faces.map fun f => ∑ j, if N.faceVertex f j = x then
      (if InTri Z y f then 2 * π else 0) else 0).sum := by
  have e0 := sum_corners_eq_zero hN (fun a b => arg ((Z b - y) / (Z a - y)))
    (fun a b hd => arg_swap_gen (hy a b hd)) x
  unfold starArg
  rw [List.map_congr_left fun f hf => Finset.sum_congr rfl fun j _ => corner_splitZ Z hpos hy hf j]
  simp only [Finset.sum_sub_distrib]
  rw [list_sum_map_sub, e0, sub_zero]

theorem continuousAt_starArgZ (Z : Fin N.V → ℂ) {x : Fin N.V}
    (hpos : ∀ f ∈ N.faces, (∃ j, N.faceVertex f j = x) → 0 < orient (Z f.1) (Z f.2.1) (Z f.2.2)) :
    ContinuousAt (starArg N Z x) (Z x) := by
  have term : ∀ f ∈ N.faces, ∀ j : Fin 3, ContinuousAt (fun y => if N.faceVertex f j = x then
      arg ((Z (N.faceVertex f (j + 2)) - y) / (Z (N.faceVertex f (j + 1)) - y)) else 0) (Z x) := by
    intro f hf j
    by_cases hj : N.faceVertex f j = x
    · simp only [if_pos hj]
      have hp := hpos f hf ⟨j, hj⟩
      rw [← orient_rot Z f j] at hp
      subst hj
      have hb : Z (N.faceVertex f (j + 1)) - Z (N.faceVertex f j) ≠ 0 :=
        sub_ne_zero.2 (ne_of_orient_pos hp).1.symm
      have him : ((Z (N.faceVertex f (j + 2)) - Z (N.faceVertex f j)) /
          (Z (N.faceVertex f (j + 1)) - Z (N.faceVertex f j))).im ≠ 0 := by
        rw [im_div_eq, orient_cycle]
        exact (div_pos hp (Complex.normSq_pos.2 hb)).ne'
      exact ContinuousAt.comp_of_eq (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr him)))
        ((continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id) hb) rfl
    · simp only [if_neg hj]
      exact continuousAt_const
  refine continuousAt_map_sum N.faces (fun f y => ∑ j, if N.faceVertex f j = x then
      arg ((Z (N.faceVertex f (j + 2)) - y) / (Z (N.faceVertex f (j + 1)) - y)) else 0) fun f hf => ?_
  simp only [Fin.sum_univ_three]
  exact ((term f hf 0).add (term f hf 1)).add (term f hf 2)

/-- (L): near a vertex all of whose faces are counterclockwise under `Z`, with corner arguments adding up to `2π`,
every point off the `Z`-lines lies in the open `Z`-triangle of a face at the vertex. -/
theorem face_near (hN : N.ClosedOriented) (Z : Fin N.V → ℂ) {x : Fin N.V}
    (hpos : ∀ f ∈ N.faces, (∃ j, N.faceVertex f j = x) → 0 < orient (Z f.1) (Z f.2.1) (Z f.2.2))
    (hS : starArg N Z x (Z x) = 2 * π) :
    ∃ δ > 0, ∀ y, dist y (Z x) < δ → (∀ a b, (a, b) ∈ N.dedges → Z a ≠ Z b → orient (Z a) (Z b) y ≠ 0) →
      ∃ f ∈ N.faces, (∃ j, N.faceVertex f j = x) ∧ InTri Z y f := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (continuousAt_starArgZ Z hpos) π Real.pi_pos
  refine ⟨δ, hδ, fun y hyd hy => ?_⟩
  have hclose := hball hyd
  rw [hS] at hclose
  by_contra hno
  push Not at hno
  have h0 : starArg N Z x y = 0 := by
    rw [starArg_eqZ hN Z hpos hy]
    refine List.sum_eq_zero fun s hs => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : N.faceVertex f j = x
    · rw [if_pos hj, if_neg (hno f hf ⟨j, hj⟩)]
    · rw [if_neg hj]
  rw [h0, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hclose
  linarith [Real.pi_pos]

/-- A nonempty open set holds a point off the lines of the `Z`-edges with distinct ends and off the disk-edge lines
under `z` (G1 fix 1). -/
theorem exists_genericZ (Z : Fin N.V → ℂ) (hz : ∀ x x', DF N h₀ x x' → z x ≠ z x') {U : Set ℂ} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ y ∈ U, (∀ a b, (a, b) ∈ N.dedges → Z a ≠ Z b → orient (Z a) (Z b) y ≠ 0) ∧
      ∀ x x', DF N h₀ x x' → orient (z x) (z x') y ≠ 0 := by
  obtain ⟨y, hyU, hy⟩ := exists_off_lines
    (((N.dedges.filter fun d => Z d.1 ≠ Z d.2).map fun d => (Z d.1, Z d.2)) ++
      ((N.dedges.filter fun d => DF N h₀ d.1 d.2).map fun d => (z d.1, z d.2))) U hU hne (fun p hp => by
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hp
        exact of_decide_eq_true (List.mem_filter.1 hd).2
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hp
        exact hz d.1 d.2 (of_decide_eq_true (List.mem_filter.1 hd).2))
  refine ⟨y, hyU, fun a b hd hab => hy (Z a, Z b) (List.mem_append_left _ (List.mem_map.2 ⟨(a, b),
    List.mem_filter.2 ⟨hd, decide_eq_true hab⟩, rfl⟩)), fun x x' h => hy (z x, z x') (List.mem_append_right _
    (List.mem_map.2 ⟨(x, x'), List.mem_filter.2 ⟨mem_dedges_of_DF h, decide_eq_true h⟩, rfl⟩))⟩

/-! ## The virtual hub at a pin -/

/-- The virtual hub: at a pin `a` with polygon neighbours `b1` before and `b2` after, turning by `t ∈ [0, π)`, the
point `w = a − i (a − b1)(1 + e^{it})` makes both hub triangles counterclockwise, with corner arguments at `a` adding
up to `π + t`. -/
theorem virtual_geom {a b1 b2 w : ℂ} {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (htπ : t < π) (hab : b1 ≠ a)
    (hturn : b2 - a = r * exp (t * I) * (a - b1)) (hw : w = a - I * (a - b1) * (1 + exp (t * I))) :
    0 < orient w a b1 ∧ 0 < orient w b2 a ∧
      arg ((w - a) / (b1 - a)) + arg ((b2 - a) / (w - a)) = π + t := by
  have hc : -1 < Real.cos t := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi ht0 le_rfl htπ
    rwa [Real.cos_pi] at this
  have hd : 0 < Complex.normSq (a - b1) := Complex.normSq_pos.2 (sub_ne_zero.2 hab.symm)
  have e1 : orient w a b1 = Complex.normSq (a - b1) * (1 + Real.cos t) := by
    subst hw
    simp only [orient, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  have hb2 : b2 = a + r * exp (t * I) * (a - b1) := by rw [← hturn]; ring
  have e2 : orient w b2 a = r * Complex.normSq (a - b1) * (1 + Real.cos t) := by
    subst hw hb2
    simp only [orient, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination r * ((a.re - b1.re) * (a.re - b1.re) + (a.im - b1.im) * (a.im - b1.im)) *
      Real.sin_sq_add_cos_sq t
  have o1 : 0 < orient w a b1 := by rw [e1]; exact mul_pos hd (by linarith)
  have o2 : 0 < orient w b2 a := by rw [e2]; exact mul_pos (mul_pos hr hd) (by linarith)
  refine ⟨o1, o2, ?_⟩
  have hwa : w ≠ a := (ne_of_orient_pos o1).1
  have hA : 0 < ((w - a) / (b1 - a)).im := by
    rw [im_div_eq, ← orient_cycle]
    exact div_pos o1 (Complex.normSq_pos.2 (sub_ne_zero.2 hab))
  have hB : 0 < ((b2 - a) / (w - a)).im := by
    rw [im_div_eq]
    exact div_pos o2 (Complex.normSq_pos.2 (sub_ne_zero.2 hwa))
  have hA0 : (w - a) / (b1 - a) ≠ 0 := fun h => by rw [h, Complex.zero_im] at hA; exact lt_irrefl _ hA
  have hB0 : (b2 - a) / (w - a) ≠ 0 := fun h => by rw [h, Complex.zero_im] at hB; exact lt_irrefl _ hB
  have mA := arg_mem_of_im_pos hA
  have mB := arg_mem_of_im_pos hB
  have hAB : (w - a) / (b1 - a) * ((b2 - a) / (w - a)) = -(r * exp (t * I)) := by
    rw [hturn]
    field_simp [sub_ne_zero.2 hab, sub_ne_zero.2 hab.symm, sub_ne_zero.2 hwa]
    ring
  refine eq_of_exp_mul_I_eq ?_ (by linarith) (by linarith)
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, exp_arg_mul_I hA0, exp_arg_mul_I hB0, Complex.ofReal_add,
    add_mul, Complex.exp_add, Complex.exp_pi_mul_I, div_mul_div_comm, ← Complex.ofReal_mul, ← norm_mul, hAB,
    norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

theorem fin3_ne_cases {j c : Fin 3} (h : c ≠ j) : c = j + 1 ∨ c = j + 2 := by
  revert j c
  decide

/-- A face at the pin `pₖ` holding the hub: the hub follows `pₖ` with `pₖ₋₁` after it, or precedes it with `pₖ₊₁`
before it. -/
theorem hub_at_pin (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀) {k : ℕ}
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) {j c : Fin 3} (hj : N.faceVertex f j = N.lv h₀ k)
    (hc : N.faceVertex f c = h₀) :
    (c = j + 1 ∧ N.faceVertex f (j + 2) = N.lv h₀ (k + (N.deg h₀ - 1))) ∨
      (c = j + 2 ∧ N.faceVertex f (j + 1) = N.lv h₀ (k + 1)) := by
  have hpos : 0 < N.deg h₀ := by omega
  have hcj : c ≠ j := fun e => (lv_ne hN hL k).1 (hc.symm.trans (by rw [e]; exact hj))
  rcases fin3_ne_cases hcj with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    obtain ⟨m, -, h1, h2⟩ := hub_opposite hN hL hf hc
    rw [fin3_add_one_add_one] at h1
    rw [fin3_add_one_add_two, hj] at h2
    have e := lv_add_congr hN hL hpos h2 (N.deg h₀ - 1)
    rw [show m + 1 + (N.deg h₀ - 1) = m + N.deg h₀ by omega, lv_add_deg hN hL] at e
    rw [← h1, e]
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨m, -, h1, h2⟩ := hub_opposite hN hL hf hc
    rw [fin3_add_two_add_one, hj] at h1
    rw [fin3_add_two_add_two] at h2
    rw [← h2]
    exact lv_add_congr hN hL hpos h1 1

/-- An indicator of one directed edge, summed over the directed edges in a filter holding it. -/
theorem sum_filter_single (hN : N.ClosedOriented) {e : Fin N.V × Fin N.V} (he : e ∈ N.dedges)
    (P : Fin N.V × Fin N.V → Prop) [DecidablePred P] (hP : P e) (c : ℝ) :
    ((N.dedges.filter fun d => P d).map fun d => if d = e then c else 0).sum = c := by
  obtain ⟨hnd, -, -⟩ := closedOriented_parts hN
  rw [List.sum_map_eq_nsmul_single e]
  · rw [if_pos rfl, @List.count_eq_one_of_mem _ instBEqOfDecidableEq _ _ _ (hnd.filter _)
      (List.mem_filter.2 ⟨he, by simpa using hP⟩), one_smul]
  · intro d hne _
    rw [if_neg hne]

/-- At a pin, with the hub moved to the virtual position, every face at the pin is counterclockwise and the corner
arguments add up to `2π`. -/
theorem pin_virtual (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hD : Developed N h₀ z θ) (hT : TurningN N h₀ (N.deg h₀) z τ)
    (hpin : ∀ k, BlendLoad.cornerStar N (fun f j => if ∃ a, N.faceVertex f a = h₀ then 0 else θ f j) (N.lv h₀ k) =
      π - τ (N.lv h₀ k)) (k : ℕ) :
    ∃ Z : Fin N.V → ℂ, (∀ v, v ≠ h₀ → Z v = z v) ∧
      (∀ f ∈ N.faces, (∃ j, N.faceVertex f j = N.lv h₀ k) → 0 < orient (Z f.1) (Z f.2.1) (Z f.2.2)) ∧
      starArg N Z (N.lv h₀ k) (Z (N.lv h₀ k)) = 2 * π := by
  obtain ⟨hτ0, hτπ, r, hr, hturn⟩ := hT.1 k
  rw [show k + N.deg h₀ - 1 = k + (N.deg h₀ - 1) by omega] at hturn
  have hab : z (N.lv h₀ (k + 1)) ≠ z (N.lv h₀ k) := ne_of_DF hD (DF_rev_arc hN hL h3 k)
  set a := z (N.lv h₀ k) with ha
  set b1 := z (N.lv h₀ (k + 1)) with hb1
  set b2 := z (N.lv h₀ (k + (N.deg h₀ - 1))) with hb2
  set w := a - I * (a - b1) * (1 + exp (τ (N.lv h₀ k) * I)) with hw
  obtain ⟨o1, o2, hsum⟩ := virtual_geom hr hτ0 hτπ hab hturn hw
  set Z := Function.update z h₀ w with hZdef
  have hZ : ∀ v, v ≠ h₀ → Z v = z v := fun v hv => Function.update_of_ne hv _ _
  have hZh : Z h₀ = w := Function.update_self _ _ _
  have hlv : ∀ i, Z (N.lv h₀ i) = z (N.lv h₀ i) := fun i => hZ _ (lv_ne hN hL i).1.symm
  have hfree : ∀ f ∈ N.faces, (¬∃ c, N.faceVertex f c = h₀) → ∀ i, Z (N.faceVertex f i) = z (N.faceVertex f i) :=
    fun f _ hno i => hZ _ fun e => hno ⟨i, e⟩
  refine ⟨Z, hZ, fun f hf ⟨j, hj⟩ => ?_, ?_⟩
  · by_cases hh : ∃ c, N.faceVertex f c = h₀
    · obtain ⟨c, hc⟩ := hh
      rw [← orient_rot Z f c]
      rcases hub_at_pin hN hL h3 hf hj hc with ⟨rfl, h2⟩ | ⟨rfl, h1⟩
      · rw [hc, hZh, fin3_add_one_add_one, h2, hlv, fin3_add_one_add_two, hj, hlv]
        exact o2
      · rw [hc, hZh, fin3_add_two_add_one, hj, hlv, fin3_add_two_add_two, h1, hlv]
        exact o1
    · have e := orient_face_pos hD hf hh
      rwa [show Z f.1 = z f.1 from hfree f hf hh 0, show Z f.2.1 = z f.2.1 from hfree f hf hh 1,
        show Z f.2.2 = z f.2.2 from hfree f hf hh 2]
  · have hpt : ∀ f ∈ N.faces, ∀ j : Fin 3,
        (if N.faceVertex f j = N.lv h₀ k then
          arg ((Z (N.faceVertex f (j + 2)) - Z (N.lv h₀ k)) / (Z (N.faceVertex f (j + 1)) - Z (N.lv h₀ k)))
          else 0) =
        ((if N.faceVertex f j = N.lv h₀ k then (if ∃ c, N.faceVertex f c = h₀ then 0 else θ f j) else 0) +
          (if N.faceVertex f j = N.lv h₀ k then
            (fun d : Fin N.V × Fin N.V => if d = (N.lv h₀ k, h₀) then arg ((b2 - a) / (w - a)) else 0)
              (N.lv h₀ k, N.faceVertex f (j + 1)) else 0)) +
          (if N.faceVertex f j = N.lv h₀ k then
            (fun d : Fin N.V × Fin N.V => if d = (h₀, N.lv h₀ k) then arg ((w - a) / (b1 - a)) else 0)
              (N.faceVertex f (j + 2), N.lv h₀ k) else 0) := by
      intro f hf j
      by_cases hj : N.faceVertex f j = N.lv h₀ k
      · simp only [if_pos hj, hlv]
        by_cases hh : ∃ c, N.faceVertex f c = h₀
        · rw [if_pos hh, zero_add]
          obtain ⟨c, hc⟩ := hh
          rcases hub_at_pin hN hL h3 hf hj hc with ⟨rfl, h2⟩ | ⟨rfl, h1⟩
          · have h2' : N.faceVertex f (j + 2) ≠ h₀ := by rw [h2]; exact (lv_ne hN hL _).1.symm
            rw [hc, hZh, h2, hlv, if_pos rfl, if_neg (fun e => h2' (by rw [h2]; exact (Prod.mk.inj e).1)), add_zero]
          · have h1' : N.faceVertex f (j + 1) ≠ h₀ := by rw [h1]; exact (lv_ne hN hL _).1.symm
            rw [hc, hZh, h1, hlv, if_pos rfl, if_neg (fun e => h1' (by rw [h1]; exact (Prod.mk.inj e).2)),
              zero_add]
        · rw [if_neg hh]
          have n1 : N.faceVertex f (j + 1) ≠ h₀ := fun e => hh ⟨_, e⟩
          have n2 : N.faceVertex f (j + 2) ≠ h₀ := fun e => hh ⟨_, e⟩
          rw [if_neg (fun e => n1 (Prod.mk.inj e).2), if_neg (fun e => n2 (Prod.mk.inj e).1), add_zero, add_zero,
            hfree f hf hh, hfree f hf hh, ← hj]
          obtain ⟨hne, h0, hπ, ρ, hρ, hrot⟩ := hD f hf hh j
          rw [hrot, mul_div_assoc, div_self (sub_ne_zero.2 hne), mul_one]
          exact arg_ofReal_mul_exp hρ (by linarith [Real.pi_pos]) hπ.le
      · simp only [if_neg hj, add_zero]
    unfold starArg
    rw [List.map_congr_left fun f hf => Finset.sum_congr rfl fun j _ => hpt f hf j]
    simp only [Finset.sum_add_distrib]
    rw [List.sum_map_add, List.sum_map_add]
    have hcs := hpin k
    unfold BlendLoad.cornerStar at hcs
    have e1 := sum_out_eq (N := N)
      (fun d : Fin N.V × Fin N.V => if d = (N.lv h₀ k, h₀) then arg ((b2 - a) / (w - a)) else 0) (N.lv h₀ k)
    have e2 := sum_in_eq (N := N)
      (fun d : Fin N.V × Fin N.V => if d = (h₀, N.lv h₀ k) then arg ((w - a) / (b1 - a)) else 0) (N.lv h₀ k)
    have hk1 : (N.lv h₀ k, h₀) ∈ N.dedges := by
      have := (dedges_of_mem_linkArcs (lv_arc hN hL (k + (N.deg h₀ - 1)))).2.2
      rwa [show k + (N.deg h₀ - 1) + 1 = k + N.deg h₀ by omega, lv_add_deg hN hL] at this
    rw [sum_filter_single hN hk1 (fun d => d.1 = N.lv h₀ k) rfl] at e1
    rw [sum_filter_single hN (dedges_of_mem_linkArcs (lv_arc hN hL k)).1 (fun d => d.2 = N.lv h₀ k) rfl] at e2
    rw [← e1, ← e2, hcs]
    linarith

/-! ## (E) -/

/-- The pins, `h₀`'s neighbours, are its link vertices `lv h₀ i`, `i < deg h₀`. -/
theorem adjB_hub_iffN (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (p : Fin N.V) :
    N.adjB h₀ p = true ↔ ∃ i < N.deg h₀, N.lv h₀ i = p := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := exists_linkArcs_of_adjB hN h
    obtain ⟨k, hk, h1, -⟩ := exists_lv_of_mem hN hL hy
    exact ⟨k, hk, h1⟩
  · rintro ⟨i, -, rfl⟩
    exact (adjB_of_dedge (dedges_of_mem_linkArcs (lv_arc hN hL i)).1).1

/-- (L)'s hypotheses at every vertex other than `h₀`: `Z = z` at a free vertex, the virtual hub at a pin. -/
theorem vertex_cover (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hD : Developed N h₀ z θ) (hT : TurningN N h₀ (N.deg h₀) z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π)
    (hpin : ∀ k, BlendLoad.cornerStar N (fun f j => if ∃ a, N.faceVertex f a = h₀ then 0 else θ f j) (N.lv h₀ k) =
      π - τ (N.lv h₀ k)) {x : Fin N.V} (hx : x ≠ h₀) :
    ∃ Z : Fin N.V → ℂ, (∀ v, v ≠ h₀ → Z v = z v) ∧
      (∀ f ∈ N.faces, (∃ j, N.faceVertex f j = x) → 0 < orient (Z f.1) (Z f.2.1) (Z f.2.2)) ∧
      starArg N Z x (Z x) = 2 * π := by
  cases hadj : N.adjB h₀ x
  · refine ⟨z, fun _ _ => rfl, fun f hf ⟨j, hj⟩ => orient_face_pos hD hf
      (disk_of_free_corner hN hf (a := j) (by rw [hj]; exact hx) (by rw [hj]; exact hadj)), ?_⟩
    rw [starArg_self hN hD hx hadj, hflat x hx hadj]
  · obtain ⟨i, -, rfl⟩ := (adjB_hub_iffN hN hL x).1 hadj
    exact pin_virtual hN hL h3 hD hT hpin i

/-- (E), first part: every free vertex lies strictly inside the polygon. -/
theorem free_inside (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hD : Developed N h₀ z θ) (hT : TurningN N h₀ (N.deg h₀) z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π)
    {x : Fin N.V} (hx : x ≠ h₀) (hadj : N.adjB h₀ x = false) : InPolyN N h₀ z (z x) := by
  intro k _
  by_contra hle
  push Not at hle
  have hpos : ∀ f ∈ N.faces, (∃ j, N.faceVertex f j = x) → 0 < orient (z f.1) (z f.2.1) (z f.2.2) :=
    fun f hf ⟨j, hj⟩ => orient_face_pos hD hf
      (disk_of_free_corner hN hf (a := j) (by rw [hj]; exact hx) (by rw [hj]; exact hadj))
  obtain ⟨δ, hδ, hnear⟩ := face_near hN z hpos (by rw [starArg_self hN hD hx hadj, hflat x hx hadj])
  obtain ⟨y, ⟨hyb, hyo⟩, hyZ, hy⟩ := exists_genericZ z (fun a b hab => ne_of_DF hD hab)
    (Metric.isOpen_ball.inter (isOpen_lt (continuous_orient _ _) continuous_const))
    (exists_near_right (ne_of_DF hD (poly_DF hN hL h3 k)) hle hδ)
  have hyo' : orient (z (N.lv h₀ ((N.deg h₀ - 1) * k))) (z (N.lv h₀ ((N.deg h₀ - 1) * (k + 1)))) y < 0 := hyo
  obtain ⟨f, hf, ⟨j, hj⟩, hin⟩ := hnear y (Metric.mem_ball.1 hyb) hyZ
  have hno := disk_of_free_corner hN hf (a := j) (by rw [hj]; exact hx) (by rw [hj]; exact hadj)
  have hmem : f ∈ N.faces.filter fun g => (¬∃ a, N.faceVertex g a = h₀) ∧ InTri z y g :=
    List.mem_filter.2 ⟨hf, decide_eq_true ⟨hno, hin⟩⟩
  have hlen := List.length_pos_of_mem hmem
  rw [disk_degree_one hN hL h3 hD hT hy] at hlen
  split_ifs at hlen with hin'
  · exact absurd (poly_all hN hL h3 hin' k) (not_lt.2 hyo'.le)
  · exact lt_irrefl 0 hlen

theorem lv_pred_pred (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀) (i : ℕ) :
    N.lv h₀ ((N.deg h₀ - 1) * ((N.deg h₀ - 1) * i)) = N.lv h₀ i := by
  rw [pred_mul_pred _ _ (by omega), lv_mul_add hN hL]

theorem lv_pred_pred_succ (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀) (k : ℕ) :
    N.lv h₀ ((N.deg h₀ - 1) * ((N.deg h₀ - 1) * (k + 1) + 1)) = N.lv h₀ k := by
  rw [mul_succ_eq, pred_mul_pred _ _ (by omega),
    show N.deg h₀ * ((N.deg h₀ - 2) * (k + 1)) + (k + 1) + (N.deg h₀ - 1) =
      N.deg h₀ * ((N.deg h₀ - 2) * (k + 1)) + (k + N.deg h₀) by omega, lv_mul_add hN hL, lv_add_deg hN hL]

/-- Pins with distinct link indices mod `n` have distinct positions (BI). -/
theorem pin_ne (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hD : Developed N h₀ z θ) (hT : TurningN N h₀ (N.deg h₀) z τ) {i i' : ℕ} (h : i % N.deg h₀ ≠ i' % N.deg h₀) :
    z (N.lv h₀ i) ≠ z (N.lv h₀ i') := by
  rw [← lv_pred_pred hN hL h3 i, ← lv_pred_pred hN hL h3 i']
  refine poly_inj hN hL h3 hD hT fun e => h ?_
  have e' := Nat.ModEq.mul_left (N.deg h₀ - 1) e
  unfold Nat.ModEq at e'
  rw [pred_mul_pred _ _ (by omega), pred_mul_pred _ _ (by omega), Nat.mul_add_mod, Nat.mul_add_mod] at e'
  exact e'

theorem free_ne_pin (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hD : Developed N h₀ z θ) (hT : TurningN N h₀ (N.deg h₀) z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π)
    {x : Fin N.V} (hx : x ≠ h₀) (hadj : N.adjB h₀ x = false) (i : ℕ) : z x ≠ z (N.lv h₀ i) := by
  intro e
  have h1 := (inPolyN_iff hN hL h3 _).1 (free_inside hN hL h3 hD hT hflat hx hadj) i
  rw [e, orient_self_right] at h1
  exact lt_irrefl 0 h1

/-- (E), second part: distinct vertices other than `h₀` have distinct positions. -/
theorem pos_inj (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hD : Developed N h₀ z θ) (hT : TurningN N h₀ (N.deg h₀) z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π)
    {x x' : Fin N.V} (hx : x ≠ h₀) (hx' : x' ≠ h₀) (h : z x = z x') : x = x' := by
  by_contra hne
  cases hax : N.adjB h₀ x <;> cases hax' : N.adjB h₀ x'
  · have hpos : ∀ v, v ≠ h₀ → N.adjB h₀ v = false →
        ∀ f ∈ N.faces, (∃ j, N.faceVertex f j = v) → 0 < orient (z f.1) (z f.2.1) (z f.2.2) :=
      fun v hv hav f hf ⟨j, hj⟩ => orient_face_pos hD hf
        (disk_of_free_corner hN hf (a := j) (by rw [hj]; exact hv) (by rw [hj]; exact hav))
    obtain ⟨δ, hδ, hn⟩ := face_near hN z (hpos x hx hax) (by rw [starArg_self hN hD hx hax, hflat x hx hax])
    obtain ⟨δ', hδ', hn'⟩ := face_near hN z (hpos x' hx' hax')
      (by rw [starArg_self hN hD hx' hax', hflat x' hx' hax'])
    obtain ⟨y, hyU, hyZ, hy⟩ := exists_genericZ z (fun a b hab => ne_of_DF hD hab) Metric.isOpen_ball
      ⟨z x, Metric.mem_ball_self (lt_min hδ hδ')⟩
    have hyd : dist y (z x) < min δ δ' := Metric.mem_ball.1 hyU
    obtain ⟨f, hf, ⟨j, hj⟩, hin⟩ := hn y (lt_of_lt_of_le hyd (min_le_left _ _)) hyZ
    obtain ⟨f', hf', ⟨j', hj'⟩, hin'⟩ := hn' y (by rw [← h]; exact lt_of_lt_of_le hyd (min_le_right _ _)) hyZ
    have hno := disk_of_free_corner hN hf (a := j) (by rw [hj]; exact hx) (by rw [hj]; exact hax)
    have hno' := disk_of_free_corner hN hf' (a := j') (by rw [hj']; exact hx') (by rw [hj']; exact hax')
    obtain rfl := face_uniqueN hN hL h3 hD hT hy hf hf' hno hno' hin hin'
    have hjj : j ≠ j' := fun e => hne (by rw [← hj, ← hj', e])
    exact corner_pos_ne hD hf hno hjj (by rw [hj, hj', h])
  · obtain ⟨i', -, rfl⟩ := (adjB_hub_iffN hN hL x').1 hax'
    exact free_ne_pin hN hL h3 hD hT hflat hx hax i' h
  · obtain ⟨i, -, rfl⟩ := (adjB_hub_iffN hN hL x).1 hax
    exact free_ne_pin hN hL h3 hD hT hflat hx' hax' i h.symm
  · obtain ⟨i, hi, rfl⟩ := (adjB_hub_iffN hN hL x).1 hax
    obtain ⟨i', hi', rfl⟩ := (adjB_hub_iffN hN hL x').1 hax'
    have hii : i ≠ i' := fun e => hne (by rw [e])
    exact pin_ne hN hL h3 hD hT (by rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi']; exact hii) h

/-- Every vertex other than `h₀` lies on the closed left of every polygon edge line `pₖ₊₁ → pₖ`. -/
theorem closed_poly (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hD : Developed N h₀ z θ) (hT : TurningN N h₀ (N.deg h₀) z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π)
    {v : Fin N.V} (hv : v ≠ h₀) (k : ℕ) : 0 ≤ orient (z (N.lv h₀ (k + 1))) (z (N.lv h₀ k)) (z v) := by
  cases hadj : N.adjB h₀ v
  · exact ((inPolyN_iff hN hL h3 _).1 (free_inside hN hL h3 hD hT hflat hv hadj) k).le
  · obtain ⟨i, -, rfl⟩ := (adjB_hub_iffN hN hL v).1 hadj
    have e := poly_left hN hL h3 hD hT ((N.deg h₀ - 1) * (k + 1)) ((N.deg h₀ - 1) * i)
    rwa [lv_pred_pred hN hL h3, lv_pred_pred_succ hN hL h3, lv_pred_pred hN hL h3] at e

/-- (E), third part: a vertex other than `h₀` in the closed developed triangle of a disk face is a corner of it. -/
theorem corner_of_closed (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hD : Developed N h₀ z θ) (hT : TurningN N h₀ (N.deg h₀) z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π)
    (hpin : ∀ k, BlendLoad.cornerStar N (fun f j => if ∃ a, N.faceVertex f a = h₀ then 0 else θ f j) (N.lv h₀ k) =
      π - τ (N.lv h₀ k))
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hno : ¬∃ a, N.faceVertex f a = h₀) {x : Fin N.V}
    (hx : x ≠ h₀) (h1 : 0 ≤ orient (z f.1) (z f.2.1) (z x)) (h2 : 0 ≤ orient (z f.2.1) (z f.2.2) (z x))
    (h3' : 0 ≤ orient (z f.2.2) (z f.1) (z x)) : ∃ j, N.faceVertex f j = x := by
  have hpos := orient_face_pos hD hf hno
  obtain ⟨Z, hZ, hposZ, hSZ⟩ := vertex_cover hN hL h3 hD hT hflat hpin hx
  obtain ⟨δ, hδ, hnear⟩ := face_near hN Z hposZ hSZ
  rw [hZ x hx] at hnear
  obtain ⟨y, ⟨hyb, hyin⟩, hyZ, hy⟩ := exists_genericZ Z (fun a b hab => ne_of_DF hD hab)
    (Metric.isOpen_ball.inter (isOpen_tri _ _ _)) (exists_near_inside hpos h1 h2 h3' hδ)
  obtain ⟨g, hg, ⟨j, hj⟩, hin⟩ := hnear y (Metric.mem_ball.1 hyb) hyZ
  obtain ⟨y1, y2, y3⟩ : 0 < orient (z f.1) (z f.2.1) y ∧ 0 < orient (z f.2.1) (z f.2.2) y ∧
      0 < orient (z f.2.2) (z f.1) y := hyin
  by_cases hh : ∃ c, N.faceVertex g c = h₀
  · exfalso
    obtain ⟨c, hc⟩ := hh
    obtain ⟨m, -, hm1, hm2⟩ := hub_opposite hN hL hg hc
    have e := inTri_edge hin (c + 1)
    rw [fin3_add_one_add_one, ← hm1, ← hm2, hZ _ (lv_ne hN hL m).1.symm, hZ _ (lv_ne hN hL (m + 1)).1.symm] at e
    have hA0 : f.1 ≠ h₀ := fun e => hno ⟨0, e⟩
    have hB0 : f.2.1 ≠ h₀ := fun e => hno ⟨1, e⟩
    have hC0 : f.2.2 ≠ h₀ := fun e => hno ⟨2, e⟩
    have cA := closed_poly hN hL h3 hD hT hflat hA0 m
    have cB := closed_poly hN hL h3 hD hT hflat hB0 m
    have cC := closed_poly hN hL h3 hD hT hflat hC0 m
    have b := bary_orient (z f.1) (z f.2.1) (z f.2.2) y (z (N.lv h₀ (m + 1))) (z (N.lv h₀ m))
    rw [orient_swap (z (N.lv h₀ m)) (z (N.lv h₀ (m + 1))) y, mul_neg] at b
    have := mul_nonneg y2.le cA
    have := mul_nonneg y3.le cB
    have := mul_nonneg y1.le cC
    linarith [mul_pos hpos e]
  · have hfree : ∀ i, Z (N.faceVertex g i) = z (N.faceVertex g i) := fun i => hZ _ fun e => hh ⟨i, e⟩
    have hin' : InTri z y g := by
      obtain ⟨i1, i2, i3⟩ := hin
      refine ⟨?_, ?_, ?_⟩
      · rwa [show Z g.1 = z g.1 from hfree 0, show Z g.2.1 = z g.2.1 from hfree 1] at i1
      · rwa [show Z g.2.1 = z g.2.1 from hfree 1, show Z g.2.2 = z g.2.2 from hfree 2] at i2
      · rwa [show Z g.2.2 = z g.2.2 from hfree 2, show Z g.1 = z g.1 from hfree 0] at i3
    obtain rfl := face_uniqueN hN hL h3 hD hT hy hg hf hh hno hin' ⟨y1, y2, y3⟩
    exact ⟨j, hj⟩

/-- (E): every free vertex lies strictly inside the polygon; distinct vertices other than `h₀` have distinct
positions; a vertex other than `h₀` in the closed developed triangle of a disk face is a corner of it; and every
vertex other than `h₀` lies on the closed left of every polygon edge line. -/
theorem development_embedsN (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (hD : Developed N h₀ z θ) (hT : TurningN N h₀ (N.deg h₀) z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π)
    (hpin : ∀ k, BlendLoad.cornerStar N (fun f j => if ∃ a, N.faceVertex f a = h₀ then 0 else θ f j) (N.lv h₀ k) =
      π - τ (N.lv h₀ k)) :
    (∀ x, x ≠ h₀ → N.adjB h₀ x = false → InPolyN N h₀ z (z x)) ∧
      (∀ x x', x ≠ h₀ → x' ≠ h₀ → z x = z x' → x = x') ∧
      (∀ f ∈ N.faces, (¬∃ a, N.faceVertex f a = h₀) → ∀ x, x ≠ h₀ → 0 ≤ orient (z f.1) (z f.2.1) (z x) →
        0 ≤ orient (z f.2.1) (z f.2.2) (z x) → 0 ≤ orient (z f.2.2) (z f.1) (z x) → ∃ j, N.faceVertex f j = x) ∧
      ∀ v, v ≠ h₀ → ∀ k, 0 ≤ orient (z (N.lv h₀ (k + 1))) (z (N.lv h₀ k)) (z v) :=
  ⟨fun _ hx hadj => free_inside hN hL h3 hD hT hflat hx hadj,
    fun _ _ hx hx' h => pos_inj hN hL h3 hD hT hflat hx hx' h,
    fun _ hf hno _ hx h1 h2 h3' => corner_of_closed hN hL h3 hD hT hflat hpin hf hno hx h1 h2 h3',
    fun _ hv k => closed_poly hN hL h3 hD hT hflat hv k⟩

end

end IdealPrime.AsmEmb


namespace IdealPrime.Realizable

open FixedSep FixedSep.Develop FixedSep.ConvexTurn AsmDev AsmEmb
open scoped Real

variable {N : Net} (R : Realizable N)

/-- `R.ang` at the free vertices adds up to `2π` (`flat_Lx`; their faces are disk faces, where `angleL = R.ang`). -/
theorem flat_ang (x : Fin N.V) (hx : x ≠ R.vinf) (hadj : R.M.adjB R.vinf x = false) :
    BlendLoad.cornerStar R.M R.ang x = 2 * π := by
  rw [← R.flat_Lx x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, hadj⟩)]
  unfold BlendLoad.cornerStar
  refine congrArg List.sum (List.map_congr_left fun f hf => Finset.sum_congr rfl fun j _ => ?_)
  by_cases h1 : R.M.faceVertex f j = x
  · have hno := disk_of_free_corner (N := R.M) R.closed hf (a := j) (by rw [h1]; exact hx) (by rw [h1]; exact hadj)
    rw [if_pos h1, if_pos h1, R.angleL_disk hf (R.offInf_of_not hno)]
  · rw [if_neg h1, if_neg h1]

/-- The disk corners of `R.ang` at a vertex add up to `angSum` (`cornerStar_masked`). -/
theorem masked_ang (p : Fin N.V) :
    BlendLoad.cornerStar R.M (fun f j => if ∃ a, R.M.faceVertex f a = R.vinf then 0 else R.ang f j) p =
      angSum R.T R.u R.lift R.vinf p := by
  rw [← R.cornerStar_masked]
  unfold BlendLoad.cornerStar
  refine congrArg List.sum (List.map_congr_left fun f hf => Finset.sum_congr rfl fun j _ => ?_)
  by_cases hh : ∃ a, R.M.faceVertex f a = R.vinf
  · simp only [if_pos hh]
  · simp only [if_neg hh, R.angleL_disk hf (R.offInf_of_not hh)]

/-- **A4, the embedding.** The development of A2 embeds the disk: every free vertex lies strictly inside the pin
polygon, distinct vertices other than `vinf` have distinct positions, a vertex other than `vinf` in the closed
triangle of a disk face is a corner of it, and every vertex other than `vinf` lies on the closed left of every
boundary edge line `pₖ₊₁ → pₖ`. -/
theorem exists_embedding :
    ∃ z : Fin N.V → ℂ, Embed.Developed R.M R.vinf z R.ang ∧
      (∀ t ∈ R.T, OffInf R.vinf t → ∀ j : Fin 3,
        ‖z (R.M.faceVertex t (j + 1)) - z (R.M.faceVertex t j)‖ =
          R.len (R.M.faceVertex t j) (R.M.faceVertex t (j + 1))) ∧
      TurningN R.M R.vinf (R.M.deg R.vinf) z (fun p => π - angSum R.T R.u R.lift R.vinf p) ∧
      (∀ x, x ≠ R.vinf → R.M.adjB R.vinf x = false → InPolyN R.M R.vinf z (z x)) ∧
      (∀ x x', x ≠ R.vinf → x' ≠ R.vinf → z x = z x' → x = x') ∧
      (∀ f ∈ R.M.faces, (¬∃ a, R.M.faceVertex f a = R.vinf) → ∀ x, x ≠ R.vinf →
        0 ≤ orient (z f.1) (z f.2.1) (z x) → 0 ≤ orient (z f.2.1) (z f.2.2) (z x) →
        0 ≤ orient (z f.2.2) (z f.1) (z x) → ∃ j, R.M.faceVertex f j = x) ∧
      ∀ v, v ≠ R.vinf → ∀ k, 0 ≤ orient (z (R.M.lv R.vinf (k + 1))) (z (R.M.lv R.vinf k)) (z v) := by
  obtain ⟨z, hD, hlen, hT⟩ := R.exists_development
  have h3 := three_le_deg (N := R.M) R.closed R.connectedM R.linkCycleM R.vinf
  exact ⟨z, hD, hlen, hT, development_embedsN R.closed (R.linkCycleM R.vinf) h3 hD hT R.flat_ang
    fun k => by rw [R.masked_ang, sub_sub_cancel]⟩

end IdealPrime.Realizable
