import FixedSep.NetTrialLong

/-!
# E4 packet 9: the sum

Part 9 of the E4-rest plan (`notes/e4-rest/PLAN.md` lines 90–95 and 171–179): (Σ). The faces split five ways: a
corner within `3R + 1` of a cone point (`cone_assembly`'s sum, at most `δ` per cone point, at most 12 cone points);
a corner within `(134 + √3)/3` of `h₀` (the hub's (H3)); the images of two-sided deep band faces at the seams
(`tube_net`'s bound); the other such images (no error); the rest (`bulk_sum_le` with `D₀ = 3R + 1` and the count of
thin corners). The references' defect is the cones' loads and, when `C*` is long, the seams' loads; with the trial's
sine margin `μ`, `dualLe_angleExcess_of_balance` gives the dual bound of the trial's angle excess.

* `dualLe_sum`, `dualLe_congr`, `exists_faceVertex`: three helpers;
* `sum_le_pieces`: the five classes;
* `sum_short`, `sum_short_none`, `sum_short_thin`: the sum when `C*` is not long;
* `netRef_image`, `image_sum_le`, `sum_long`: the sum when `C*` is long;
* `cones_dual`, `dual_short`, `dual_long`: the dual bounds;
* `exists_tube_thin`: the tube with the count.
-/

set_option autoImplicit false

namespace FixedSep.NetSum

noncomputable section

open FixedSep Net Complex Set Fin.NatCast BlendLoad NetDiscs CornerRow ConeLab ConeAssembly HubNet FlatStars NetTrial
  NetTrialLong Seam LatChart LatDev LatBand FixedSep.EdgeForm FixedSep.SeamBand SeamLoad SeamAssembly LongCyl BulkSum
  ThinCyl CylCount Topo
open scoped Real

variable {N : Net}

/-! ## Dual bounds -/

/-- Dual sizes add over a finite sum of loads. -/
theorem dualLe_sum {ι : Type*} (S : Finset ι) {free : Finset (Fin N.V)} {q : Fin N.V → ℝ} {x : ι → Fin N.V → ℝ}
    {M : ι → ℝ} (h : ∀ i ∈ S, N.DualLe free q (x i) (M i)) :
    N.DualLe free q (fun v => ∑ i ∈ S, x i v) (∑ i ∈ S, M i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro φ _
    simp
  | insert a S ha ih =>
    have e : (fun v => ∑ i ∈ insert a S, x i v) = x a + fun v => ∑ i ∈ S, x i v := by
      funext v
      rw [Finset.sum_insert ha]
      rfl
    rw [e, Finset.sum_insert ha]
    exact dualLe_add (h a (Finset.mem_insert_self a S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A dual bound reads only the free values of the load. -/
theorem dualLe_congr {free : Finset (Fin N.V)} {q x y : Fin N.V → ℝ} {M : ℝ} (h : ∀ v ∈ free, x v = y v)
    (hx : N.DualLe free q x M) : N.DualLe free q y M := by
  intro φ hφ
  have e : ∑ v, y v * φ v = ∑ v, x v * φ v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ free
    · rw [h v hv]
    · rw [hφ v hv, mul_zero, mul_zero]
  rw [e]
  exact hx φ hφ

/-- A corner of a face is one of its three vertices. -/
theorem exists_faceVertex {g : Fin N.V × Fin N.V × Fin N.V} {v : Fin N.V} (h : IsCornerOf v g) :
    ∃ j, N.faceVertex g j = v := by
  rcases h with h | h | h
  · exact ⟨0, by simp [Net.faceVertex, h]⟩
  · exact ⟨1, by simp [Net.faceVertex, h]⟩
  · exact ⟨2, by simp [Net.faceVertex, h]⟩

/-! ## The five classes -/

open Classical in
/-- **(Σ), the classes.** For a row `q` and references `θ` on the net that are, on each face of the first, second and
last classes, the piece's (`net_pieces_short`, `net_pieces_long`), and whose squared angle errors on the faces of
an exceptional class `X` sum to at most `E`: the squared angle errors on all faces sum to at most
`12δ + 7·10¹⁵/K⁴ + E + 57982058496 (4560/(3R + 1)² + κ/ℓ⁴)`, `K = s/50`, `R = √K`, `δ` a bound for
`cone_assembly`'s sum at each cone point and `κ` a bound for the number of thin corners of faces outside `X`. -/
theorem sum_le_pieces (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {δ : ℝ}
    (hδ : ∀ o, N.deg o ≠ 6 → 109440 * (1088 * (2304 * C (N.deg o) + 36) + 49152) ^ 2 / w ^ 18 ≤ δ)
    {ℓ : ℝ} (hℓ : 300 + 2 * √3 / 3 ≤ ℓ) (hmin : ∀ x k t, ShortClosing hP x k t → ℓ ≤ ‖latZ t‖)
    {κ : ℝ} {q : Fin N.V → ℝ} {θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ} (X : Fin N.V × Fin N.V × Fin N.V → Prop)
    [DecidablePred X] {E : ℝ}
    (hcone : ∀ o, N.deg o ≠ 6 → ∀ g ∈ N.faces,
      (∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)) →
      ∀ j, N.angle q g j = N.angle (coneTrial N hP.1 f o (qr (N.deg o)) s) g j ∧
        θ g j = coneRef N hP.1 f o (qr (N.deg o)) s g j)
    (hhub : ∀ g ∈ N.faces, (∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal 199) →
      ∀ j, N.angle q g j = N.angle (hubTrial N hP.1 f h₀) g j ∧ θ g j = hubRef N hP.1 f h₀ g j)
    (hX : (N.faces.map fun g => if X g then ∑ j, (N.angle q g j - θ g j) ^ 2 else 0).sum ≤ E)
    (hrest : ∀ g ∈ N.faces, ¬X g → (∀ a, N.faceVertex g a ≠ h₀ ∧ N.adjB h₀ (N.faceVertex g a) = false) →
      (∀ o, N.deg o ≠ 6 → ∀ a,
        ENNReal.ofReal (3 * √(s / 50) + 1) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a))) →
      ∀ j, N.angle q g j = N.angle (DiscBound.qOut hP.1 f) g j ∧
        θ g j = chordAngle (fun v => f (N.vtxPt hP.1 v)) g j)
    (hκ : ∀ W : Finset (Fin N.V), (∀ v ∈ W, (∃ g ∈ N.faces, ¬X g ∧ IsCornerOf v g) ∧ ∃ k t, ShortClosing hP v k t) →
      (W.card : ℝ) ≤ κ) :
    (N.faces.map fun g => ∑ j, (N.angle q g j - θ g j) ^ 2).sum ≤
      12 * δ + 7 * 10 ^ 15 / (s / 50) ^ 4 + E + 57982058496 * (4560 / (3 * √(s / 50) + 1) ^ 2 + κ / ℓ ^ 4) := by
  obtain ⟨hR, hs2, -, -⟩ := net_scale hs hw
  have hN := hP.1
  have h32 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h30 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have hsq : ∀ u v : Fin 3 → ℝ, 0 ≤ ∑ j, (u j - v j) ^ 2 := fun u v => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsum : ∀ G : Fin N.V × Fin N.V × Fin N.V → ℝ, (N.faces.map G).sum = ∑ g ∈ N.faces.toFinset, G g :=
    fun G => (List.sum_toFinset G (faces_nodup hN)).symm
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (Fin N.V × Fin N.V × Fin N.V), S = N.faces.toFinset.filter fun g =>
      (∀ o, N.deg o ≠ 6 → ¬∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤
        ENNReal.ofReal (3 * √(s / 50) + 1)) ∧
      (¬∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal ((134 + √3) / 3)) ∧ ¬X g :=
    ⟨_, rfl⟩
  -- each face's error is at most the sum of its classes' errors
  have hpt : ∀ g ∈ N.faces.toFinset, ∑ j, (N.angle q g j - θ g j) ^ 2 ≤
      (∑ o ∈ Finset.univ.filter (fun o : Fin N.V => N.deg o ≠ 6),
        if ∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)
        then ∑ j, (N.angle (coneTrial N hP.1 f o (qr (N.deg o)) s) g j - coneRef N hP.1 f o (qr (N.deg o)) s g j) ^ 2
        else 0) +
      (if ∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal ((134 + √3) / 3)
        then ∑ j, (N.angle (hubTrial N hP.1 f h₀) g j - hubRef N hP.1 f h₀ g j) ^ 2 else 0) +
      (if X g then ∑ j, (N.angle q g j - θ g j) ^ 2 else 0) +
      (if g ∈ S then ∑ j, (N.angle (DiscBound.qOut hP.1 f) g j - chordAngle (fun v => f (N.vtxPt hP.1 v)) g j) ^ 2
        else 0) := by
    intro g hgF
    have hg : g ∈ N.faces := List.mem_toFinset.1 hgF
    have n1 : 0 ≤ ∑ o ∈ Finset.univ.filter (fun o : Fin N.V => N.deg o ≠ 6),
        (if ∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤
        ENNReal.ofReal (3 * √(s / 50) + 1) then ∑ j, (N.angle (coneTrial N hP.1 f o (qr (N.deg o)) s) g j -
          coneRef N hP.1 f o (qr (N.deg o)) s g j) ^ 2 else 0) :=
      Finset.sum_nonneg fun o _ => by split_ifs <;> first | exact hsq _ _ | exact le_rfl
    have n2 : 0 ≤ (if ∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤
        ENNReal.ofReal ((134 + √3) / 3) then ∑ j, (N.angle (hubTrial N hP.1 f h₀) g j - hubRef N hP.1 f h₀ g j) ^ 2
        else 0) := by split_ifs <;> first | exact hsq _ _ | exact le_rfl
    have n3 : 0 ≤ (if X g then ∑ j, (N.angle q g j - θ g j) ^ 2 else 0) := by
      split_ifs <;> first | exact hsq _ _ | exact le_rfl
    have n4 : 0 ≤ (if g ∈ S then ∑ j, (N.angle (DiscBound.qOut hP.1 f) g j -
        chordAngle (fun v => f (N.vtxPt hP.1 v)) g j) ^ 2 else 0) := by
      split_ifs <;> first | exact hsq _ _ | exact le_rfl
    by_cases hc : ∃ o, N.deg o ≠ 6 ∧
        ∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)
    · -- (i) near a cone point
      obtain ⟨o, ho, hoa⟩ := hc
      have e : ∑ j, (N.angle q g j - θ g j) ^ 2 = ∑ j, (N.angle (coneTrial N hP.1 f o (qr (N.deg o)) s) g j -
          coneRef N hP.1 f o (qr (N.deg o)) s g j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [(hcone o ho g hg hoa j).1, (hcone o ho g hg hoa j).2]
      have h1 := Finset.single_le_sum (f := fun o' => if ∃ a, edist (N.vtxPt hP.1 o') (N.vtxPt hP.1 (N.faceVertex g a))
          ≤ ENNReal.ofReal (3 * √(s / 50) + 1) then ∑ j, (N.angle (coneTrial N hP.1 f o' (qr (N.deg o')) s) g j -
            coneRef N hP.1 f o' (qr (N.deg o')) s g j) ^ 2 else 0)
        (fun o' _ => by dsimp only; split_ifs <;> first | exact hsq _ _ | exact le_rfl)
        (Finset.mem_filter.2 ⟨Finset.mem_univ o, ho⟩ :
          o ∈ Finset.univ.filter (fun o : Fin N.V => N.deg o ≠ 6))
      simp only [if_pos hoa] at h1
      linarith
    by_cases hh : ∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal ((134 + √3) / 3)
    · -- (ii) near `h₀`
      have hh' : ∃ a, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal 199 := by
        obtain ⟨a, ha⟩ := hh
        exact ⟨a, ha.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
      have e : ∑ j, (N.angle q g j - θ g j) ^ 2 =
          ∑ j, (N.angle (hubTrial N hP.1 f h₀) g j - hubRef N hP.1 f h₀ g j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [(hhub g hg hh' j).1, (hhub g hg hh' j).2]
      rw [if_pos hh]
      linarith
    by_cases hx : X g
    · rw [if_pos hx]
      linarith
    -- (v) the rest
    have hgS : g ∈ S := hSdef ▸ Finset.mem_filter.2 ⟨hgF, fun o ho hoa => hc ⟨o, ho, hoa⟩, hh, hx⟩
    have hp : ∀ a, N.faceVertex g a ≠ h₀ ∧ N.adjB h₀ (N.faceVertex g a) = false := by
      intro a
      refine ⟨fun e => hh ⟨a, by rw [e, edist_self]; exact zero_le _⟩, ?_⟩
      cases hb : N.adjB h₀ (N.faceVertex g a)
      · rfl
      · exact absurd ⟨a, (edist_pin_le hP hb).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩ hh
    have hfc : ∀ o, N.deg o ≠ 6 → ∀ a,
        ENNReal.ofReal (3 * √(s / 50) + 1) < edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) :=
      fun o ho a => not_le.1 fun h => hc ⟨o, ho, a, h⟩
    have e : ∑ j, (N.angle q g j - θ g j) ^ 2 = ∑ j, (N.angle (DiscBound.qOut hP.1 f) g j -
        chordAngle (fun v => f (N.vtxPt hP.1 v)) g j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [(hrest g hg hx hp hfc j).1, (hrest g hg hx hp hfc j).2]
    rw [if_pos hgS]
    linarith
  have htot := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib] at htot
  -- (i): at most `δ` per cone point, at most 12 cone points
  have hδ0 : 0 ≤ δ := by
    obtain ⟨o, ho⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (card_cone hP hV).1)
    exact le_trans (by positivity) (hδ o (Finset.mem_filter.1 ho).2)
  have hA : ∑ g ∈ N.faces.toFinset, ∑ o ∈ Finset.univ.filter (fun o : Fin N.V => N.deg o ≠ 6),
      (if ∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤
      ENNReal.ofReal (3 * √(s / 50) + 1) then ∑ j, (N.angle (coneTrial N hP.1 f o (qr (N.deg o)) s) g j -
        coneRef N hP.1 f o (qr (N.deg o)) s g j) ^ 2 else 0) ≤ 12 * δ := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ o ∈ Finset.univ.filter (fun o : Fin N.V => N.deg o ≠ 6), δ := Finset.sum_le_sum fun o ho => by
          have ho6 := (Finset.mem_filter.1 ho).2
          obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hrows o ho6
          have h4 := (cone_assembly hP hV hU hsep hfar ho6 k1 k2 k3 k4 k5 hs hw k6 k7).2.2.2.1
          rw [hsum] at h4
          exact h4.trans (hδ o ho6)
      _ = (Finset.univ.filter (fun o : Fin N.V => N.deg o ≠ 6)).card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 12 * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast (card_cone hP hV).2) hδ0
  -- (ii): the hub's (H3)
  have hB := (hub_assembly hP hU hs2 hsep hfar).2.2.2.2.2.2
  rw [hsum] at hB hX
  -- (v): the bulk
  have h6 : N.deg h₀ = 6 := (net_discs hP hs2 hsep hfar).1
  have hD₀ : 452 + √3 ≤ 3 * √(s / 50) + 1 := by linarith
  have hbulk := bulk_sum_le (S := S) hU h6 hV hsep (by linarith) hℓ hmin hD₀ (hSdef ▸ Finset.filter_subset _ _)
    (fun T hT j c hc => by
      have h := (Finset.mem_filter.1 (hSdef ▸ hT)).2.1 c hc
      rw [edist_comm]
      exact (not_le.1 fun h' => h ⟨j, h'⟩).le)
    (fun T hT j => by
      have h := (Finset.mem_filter.1 (hSdef ▸ hT)).2.2.1
      rw [edist_comm]
      exact (not_le.1 fun h' => h ⟨j, h'⟩).le)
  have hD : ∑ g ∈ N.faces.toFinset, (if g ∈ S then ∑ j, (N.angle (DiscBound.qOut hP.1 f) g j -
      chordAngle (fun v => f (N.vtxPt hP.1 v)) g j) ^ 2 else 0) =
      ∑ g ∈ S, ∑ j, (N.angle (DiscBound.qOut hP.1 f) g j - chordAngle (fun v => f (N.vtxPt hP.1 v)) g j) ^ 2 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (hSdef ▸ Finset.filter_subset _ _)]
  have hcard := hκ (Finset.univ.filter fun v => (∃ T ∈ S, IsCornerOf v T) ∧ ∃ k t, ShortClosing hP v k t)
    fun v hv => by
      obtain ⟨-, ⟨T, hT, hvT⟩, hth⟩ := Finset.mem_filter.1 hv
      have hT' := Finset.mem_filter.1 (hSdef ▸ hT)
      exact ⟨⟨T, List.mem_toFinset.1 hT'.1, hT'.2.2.2, hvT⟩, hth⟩
  have hℓ4 : 0 < ℓ ^ 4 := pow_pos (by linarith) 4
  have hdiv := div_le_div_of_nonneg_right hcard hℓ4.le
  rw [hsum]
  linarith [htot, hA, hB, hX, hD, hbulk, hdiv]

/-! ## (Σ) when `C*` is not long -/

open Classical in
/-- **(Σ) when `C*` is not long**: the trial `pieceTrial` against `netRef` with `f`'s chord angles, for any
`ℓ ≥ 300 + 2√3/3` below every short closing vector's length and any bound `κ` on the number of thin vertices. -/
theorem sum_short (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {δ : ℝ}
    (hδ : ∀ o, N.deg o ≠ 6 → 109440 * (1088 * (2304 * C (N.deg o) + 36) + 49152) ^ 2 / w ^ 18 ≤ δ)
    {ℓ : ℝ} (hℓ : 300 + 2 * √3 / 3 ≤ ℓ) (hmin : ∀ x k t, ShortClosing hP x k t → ℓ ≤ ‖latZ t‖) {κ : ℝ}
    (hκ : ∀ W : Finset (Fin N.V), (∀ v ∈ W, ∃ k t, ShortClosing hP v k t) → (W.card : ℝ) ≤ κ) :
    (N.faces.map fun g => ∑ j, (N.angle (pieceTrial N hP.1 f h₀ qr s) g j -
        netRef N hP.1 f h₀ qr s (chordAngle fun v => f (N.vtxPt hP.1 v)) g j) ^ 2).sum ≤
      12 * δ + 7 * 10 ^ 15 / (s / 50) ^ 4 + 57982058496 * (4560 / (3 * √(s / 50) + 1) ^ 2 + κ / ℓ ^ 4) := by
  obtain ⟨hc, hh, hr⟩ := net_pieces_short hP hV hU hsep hfar hrows hs hw
  have h := sum_le_pieces hP hV hU hsep hfar hrows hs hw hδ hℓ hmin (fun _ => False) (E := 0) hc hh (by simp)
    (fun g hg _ => hr g hg) fun W hW => hκ W fun v hv => (hW v hv).2
  linarith

/-- **(Σ) without a thin vertex**: no count term (the desk's first remark on the plan). -/
theorem sum_short_none (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {δ : ℝ}
    (hδ : ∀ o, N.deg o ≠ 6 → 109440 * (1088 * (2304 * C (N.deg o) + 36) + 49152) ^ 2 / w ^ 18 ≤ δ)
    (hnone : ¬∃ x k t, ShortClosing hP x k t) :
    (N.faces.map fun g => ∑ j, (N.angle (pieceTrial N hP.1 f h₀ qr s) g j -
        netRef N hP.1 f h₀ qr s (chordAngle fun v => f (N.vtxPt hP.1 v)) g j) ^ 2).sum ≤
      12 * δ + 7 * 10 ^ 15 / (s / 50) ^ 4 + 57982058496 * (4560 / (3 * √(s / 50) + 1) ^ 2) := by
  have h := sum_short hP hV hU hsep hfar hrows hs hw hδ le_rfl (fun x k t ht => absurd ⟨x, k, t, ht⟩ hnone)
    (κ := 0) fun W hW => by
      rw [Finset.eq_empty_of_forall_notMem fun v hv => hnone (let ⟨k, t, ht⟩ := hW v hv; ⟨v, k, t, ht⟩),
        Finset.card_empty, Nat.cast_zero]
  rwa [zero_div, add_zero] at h

/-- **(Σ) with a thin vertex, `C*` not long**: `ℓ = |c|` for `lemmaT_ii`'s cylinder `C* = (σ, c, L₀, L₁)` with
`H* < ℓ(13 + 2 log ℓ)`, and the count term `4(1 + log ℓ)/ℓ²` (`card_thin_le_short`). -/
theorem sum_short_thin (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {δ : ℝ}
    (hδ : ∀ o, N.deg o ≠ 6 → 109440 * (1088 * (2304 * C (N.deg o) + 36) + 49152) ^ 2 / w ^ 18 ≤ δ)
    {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ} (hC : IsCyl N σ c L₀ L₁) (hsℓ : s ≤ ‖latZ c‖)
    (hmin : ∀ x k t, ShortClosing hP x k t → ‖latZ c‖ ≤ ‖latZ t‖)
    (hshort : √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) < ‖latZ c‖ * (13 + 2 * Real.log ‖latZ c‖))
    (hS1 : ∀ y k t, ShortClosing hP y k t → ∃ Y, σ Y = y ∧ cylIn c L₀ L₁ 2 Y ∧
      ‖latZ c‖ + √3 < √3 * ((cH c Y : ℝ) - L₀) / (2 * ‖latZ c‖) ∧
      ‖latZ c‖ + √3 < √3 * ((L₁ : ℝ) - cH c Y) / (2 * ‖latZ c‖)) :
    (N.faces.map fun g => ∑ j, (N.angle (pieceTrial N hP.1 f h₀ qr s) g j -
        netRef N hP.1 f h₀ qr s (chordAngle fun v => f (N.vtxPt hP.1 v)) g j) ^ 2).sum ≤
      12 * δ + 7 * 10 ^ 15 / (s / 50) ^ 4 +
        57982058496 * (4560 / (3 * √(s / 50) + 1) ^ 2 + 4 * (1 + Real.log ‖latZ c‖) / ‖latZ c‖ ^ 2) := by
  obtain ⟨-, hs2, -, -⟩ := net_scale hs hw
  have h32 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hc0 : 0 < ‖latZ c‖ := by linarith
  have h := sum_short hP hV hU hsep hfar hrows hs hw hδ (by linarith) hmin
    fun W hW => card_thin_le_short hP hC (by linarith) hshort hS1 hW
  have e : 4 * ‖latZ c‖ ^ 2 * (1 + Real.log ‖latZ c‖) / ‖latZ c‖ ^ 4 =
      4 * (1 + Real.log ‖latZ c‖) / ‖latZ c‖ ^ 2 := by
    field_simp
  rwa [e] at h

/-! ## (Σ) when `C*` is long -/

open Classical in
/-- On the image of a two-sided deep band face the references are `tube_net`'s: its corners are farther than `3ℓ`
from `h₀` and from every cone point (`far_images`), and `3R + 1 < 3ℓ` (`three_R_lt`). -/
theorem netRef_image {hP : N.IsPrimeSixNet} {f : N.FlatPt → ℂ} {h₀ : Fin N.V} {s : ℝ} {t : TubeData N}
    (ht : IsTube hP f h₀ s t) (qr : ℕ → ConeLabel → ℝ) {g : Fin N.V × Fin N.V × Fin N.V}
    (him : ∃ F ∈ bandFaces t.c t.Y, Deep2 t.c t.T t.Tf F ∧ ∃ r : Fin 3,
      ∀ i, N.faceVertex g (i + r) = bandLabel N t.x₀ t.k₀ t.c (corner F i)) (j : Fin 3) :
    netRef N hP.1 f h₀ qr s t.θ g j = t.θ g j := by
  have hl := three_R_lt ht
  have hfi := ht.far_images g him
  have h0 : ¬∃ a, N.faceVertex g a = h₀ := by
    rintro ⟨a, ha⟩
    have h1 := (hfi a).1
    rw [ha, edist_self] at h1
    exact ENNReal.not_lt_zero h1
  have hc : ¬∃ o, N.deg o ≠ 6 ∧ ∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤
      ENNReal.ofReal (3 * √(s / 50) + 1) := by
    rintro ⟨o, ho, a, ha⟩
    have h2 := lt_of_lt_of_le ((hfi a).2 o ho) ha
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h2
    linarith
  simp only [netRef]
  rw [if_neg h0, dif_neg hc]

open Classical in
/-- (iii) and (iv): on the images of two-sided deep band faces the trial's squared angle errors sum to at most
`10156800000/ℓ⁵`: at the seams' labels `tube_net`'s bound (`tubeTrial_seam_bounds`), elsewhere `0`
(`net_pieces_long`). -/
theorem image_sum_le (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {t : TubeData N} (ht : IsTube hP f h₀ s t) :
    (N.faces.map fun g => if ∃ F ∈ bandFaces t.c t.Y, Deep2 t.c t.T t.Tf F ∧ ∃ r : Fin 3,
        ∀ i, N.faceVertex g (i + r) = bandLabel N t.x₀ t.k₀ t.c (corner F i)
      then ∑ j, (N.angle (tubeTrial N hP.1 f h₀ qr s t) g j - netRef N hP.1 f h₀ qr s t.θ g j) ^ 2 else 0).sum ≤
      10156800000 / ‖latZ t.c‖ ^ 5 := by
  obtain ⟨-, -, hdeep, -⟩ := net_pieces_long hV hU hsep hfar hrows hs hw ht
  refine le_trans (List.sum_le_sum fun g hg => ?_) (tubeTrial_seam_bounds ht qr).2
  by_cases him : ∃ F ∈ bandFaces t.c t.Y, Deep2 t.c t.T t.Tf F ∧ ∃ r : Fin 3,
      ∀ i, N.faceVertex g (i + r) = bandLabel N t.x₀ t.k₀ t.c (corner F i)
  · rw [if_pos him]
    by_cases hseam : ∃ j, N.faceVertex g j ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) t.c t.T ∨
        N.faceVertex g j ∈ seamSet (bandLabel N t.x₀ t.k₀ t.c) (-t.c.1, -t.c.2) (1 - t.Tf)
    · rw [if_pos ⟨hseam, him⟩]
      exact le_of_eq (Finset.sum_congr rfl fun j _ => by rw [netRef_image ht qr him j])
    · rw [if_neg fun h => hseam h.1]
      obtain ⟨F, hF, hd, r, hr⟩ := him
      have e := hdeep g hg (fun j => ⟨fun h => hseam ⟨j, Or.inl h⟩, fun h => hseam ⟨j, Or.inr h⟩⟩) F hF hd r hr
      rw [← Equiv.sum_comp (Equiv.addRight r)]
      refine le_of_eq (Finset.sum_eq_zero fun j _ => ?_)
      simp only [Equiv.coe_addRight]
      rw [(e j).1, (e j).2]
      ring
  · rw [if_neg him, if_neg fun h => him h.2]

open Classical in
/-- **(Σ) when `C*` is long**: the trial `tubeTrial` against `netRef` with `tube_net`'s references, `ℓ = |c|`, given
`(C)` for the tube's sides: the thin vertices that are not deep number at most `4ℓ²(1 + log ℓ)`
(`exists_tube_thin`). -/
theorem sum_long (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {δ : ℝ}
    (hδ : ∀ o, N.deg o ≠ 6 → 109440 * (1088 * (2304 * C (N.deg o) + 36) + 49152) ^ 2 / w ^ 18 ≤ δ)
    {t : TubeData N} (ht : IsTube hP f h₀ s t) (hmin : ∀ x k u, ShortClosing hP x k u → ‖latZ t.c‖ ≤ ‖latZ u‖)
    (hthin : ∀ W : Finset (Fin N.V), (∀ v ∈ W, v ∉ t.D ∧ ∃ k u, ShortClosing hP v k u) →
      (W.card : ℝ) ≤ 4 * ‖latZ t.c‖ ^ 2 * (1 + Real.log ‖latZ t.c‖)) :
    (N.faces.map fun g => ∑ j, (N.angle (tubeTrial N hP.1 f h₀ qr s t) g j -
        netRef N hP.1 f h₀ qr s t.θ g j) ^ 2).sum ≤
      12 * δ + 7 * 10 ^ 15 / (s / 50) ^ 4 + 10156800000 / ‖latZ t.c‖ ^ 5 +
        57982058496 * (4560 / (3 * √(s / 50) + 1) ^ 2 + 4 * (1 + Real.log ‖latZ t.c‖) / ‖latZ t.c‖ ^ 2) := by
  obtain ⟨hc, hh, -, hr⟩ := net_pieces_long hV hU hsep hfar hrows hs hw ht
  have hℓ := ht.ell
  have h32 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hc0 : 0 < ‖latZ t.c‖ := by linarith
  have h := sum_le_pieces hP hV hU hsep hfar hrows hs hw hδ (ℓ := ‖latZ t.c‖) (by linarith) hmin
    (fun g => ∃ F ∈ bandFaces t.c t.Y, Deep2 t.c t.T t.Tf F ∧ ∃ r : Fin 3,
      ∀ i, N.faceVertex g (i + r) = bandLabel N t.x₀ t.k₀ t.c (corner F i))
    hc hh (image_sum_le hP hV hU hsep hfar hrows hs hw ht) (fun g hg hx => hr g hg hx) fun W hW => hthin W
      fun v hv => by
        obtain ⟨⟨g, hg, him, hvg⟩, hth⟩ := hW v hv
        refine ⟨fun hvD => ?_, hth⟩
        obtain ⟨j, rfl⟩ := exists_faceVertex hvg
        rcases ht.faces g hg with h' | h' | h'
        · exact him h'
        · exact Finset.disjoint_left.1 ht.disj_near hvD (h' j)
        · exact Finset.disjoint_left.1 ht.disj_far hvD (h' j)
  have e : 4 * ‖latZ t.c‖ ^ 2 * (1 + Real.log ‖latZ t.c‖) / ‖latZ t.c‖ ^ 4 =
      4 * (1 + Real.log ‖latZ t.c‖) / ‖latZ t.c‖ ^ 2 := by
    field_simp
  rw [e] at h
  linarith

/-! ## The dual bounds -/

/-- The cones' loads have dual size at most `12δ/μ` against a row of sine margin `μ`, `δ` a bound for
`cone_assembly`'s dual constant at each cone point. -/
theorem cones_dual (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {δ : ℝ} (hδ : ∀ o, N.deg o ≠ 6 → 97280 * (64 * (2304 * C (N.deg o) + 36) + 24576) / w ^ 3 ≤ δ)
    (free : Finset (Fin N.V)) {q : Fin N.V → ℝ} {μ : ℝ} (hμ : 0 < μ) (hq : N.SineMargin q μ) :
    N.DualLe free q (fun v => ∑ o ∈ Finset.univ.filter (fun o => N.deg o ≠ 6), coneLoad N hP.1 f o (qr (N.deg o)) s v)
      (12 * δ / μ) := by
  have hδ0 : 0 ≤ δ := by
    obtain ⟨o, ho⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (card_cone hP hV).1)
    have ho6 := (Finset.mem_filter.1 ho).2
    have hC0 := (hrows o ho6).2.2.2.1
    exact le_trans (div_nonneg (by linarith) (pow_nonneg (by linarith) 3)) (hδ o ho6)
  refine dualLe_mono (dualLe_sum (M := fun _ => δ / μ) _ fun o ho => ?_) ?_
  · have ho6 := (Finset.mem_filter.1 ho).2
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hrows o ho6
    refine dualLe_mono ((cone_assembly hP hV hU hsep hfar ho6 k1 k2 k3 k4 k5 hs hw k6 k7).2.2.2.2.2.2 q free μ hμ hq) ?_
    rw [← div_div]
    exact div_le_div_of_nonneg_right (hδ o ho6) hμ.le
  · rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_cone hP hV).2) (div_nonneg hδ0 hμ.le)

/-- **(Σ), the dual bound, when `C*` is not long**: for the free vertices (neither `h₀` nor a pin) and a sine margin
`μ` of the trial, the trial's angle excess has dual size at most `(2/μ)√(Σd²) + 12δ/μ`. -/
theorem dual_short (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {δ : ℝ} (hδ : ∀ o, N.deg o ≠ 6 → 97280 * (64 * (2304 * C (N.deg o) + 36) + 24576) / w ^ 3 ≤ δ)
    {free : Finset (Fin N.V)} (hfree : ∀ v ∈ free, v ≠ h₀ ∧ N.adjB h₀ v = false) {μ : ℝ} (hμ : 0 < μ)
    (hq : N.SineMargin (pieceTrial N hP.1 f h₀ qr s) μ) :
    N.DualLe free (pieceTrial N hP.1 f h₀ qr s) (N.angleExcess (pieceTrial N hP.1 f h₀ qr s))
      (2 / μ * √((N.faces.map fun g => ∑ j, (N.angle (pieceTrial N hP.1 f h₀ qr s) g j -
        netRef N hP.1 f h₀ qr s (chordAngle fun v => f (N.vtxPt hP.1 v)) g j) ^ 2).sum) + 12 * δ / μ) :=
  dualLe_angleExcess_of_balance _ (fun _ hg => netRef_sum_short hP hV hU hsep hfar hrows hs hw hg) hμ hq
    (dualLe_congr (fun v hv => (netRef_defect_short hP hV hU hsep hfar hrows hs hw (hfree v hv).1
      (hfree v hv).2).symm) (cones_dual hP hV hU hsep hfar hrows hs hw hδ free hμ hq))

/-- **(Σ), the dual bound, when `C*` is long**: as `dual_short`, with the two seams' loads,
`84300/(√ℓ μ)` each (`seam_loads_dual`). -/
theorem dual_long (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {qr : ℕ → ConeLabel → ℝ} {τ C r₁ : ℕ → ℝ} {w : ℝ} (hrows : ConeRows N qr τ C r₁ w) (hs : s = 50 * w ^ 24)
    (hw : 2 ≤ w) {δ : ℝ} (hδ : ∀ o, N.deg o ≠ 6 → 97280 * (64 * (2304 * C (N.deg o) + 36) + 24576) / w ^ 3 ≤ δ)
    {t : TubeData N} (ht : IsTube hP f h₀ s t) {free : Finset (Fin N.V)}
    (hfree : ∀ v ∈ free, v ≠ h₀ ∧ N.adjB h₀ v = false) {μ : ℝ} (hμ : 0 < μ)
    (hq : N.SineMargin (tubeTrial N hP.1 f h₀ qr s t) μ) :
    N.DualLe free (tubeTrial N hP.1 f h₀ qr s t) (N.angleExcess (tubeTrial N hP.1 f h₀ qr s t))
      (2 / μ * √((N.faces.map fun g => ∑ j, (N.angle (tubeTrial N hP.1 f h₀ qr s t) g j -
        netRef N hP.1 f h₀ qr s t.θ g j) ^ 2).sum) + (12 * δ / μ + 168600 / √‖latZ t.c‖ / μ)) := by
  obtain ⟨hsn, hsf⟩ := seam_loads_dual ht free (tubeTrial N hP.1 f h₀ qr s t) hμ hq
  refine dualLe_angleExcess_of_balance _ (fun g hg => netRef_sum_long hV hU hsep hfar hrows hs hw ht hg) hμ hq ?_
  refine dualLe_congr (fun v hv => (netRef_defect_long hV hU hsep hfar hrows hs hw ht (hfree v hv).1
    (hfree v hv).2).symm) ?_
  refine dualLe_mono (dualLe_add (cones_dual hP hV hU hsep hfar hrows hs hw hδ free hμ hq) (dualLe_add hsn hsf))
    (le_of_eq ?_)
  ring

/-! ## The tube with the count -/

/-- **The tube and the count** when `C*` is long: `exists_tube`'s construction, which also gives (C) on the tube's
sides: the thin vertices that are not deep number at most `4ℓ²(1 + log ℓ)` (`card_thin_le_ends`), since by S1 a thin
vertex is `σ Y` with both heights above `ℓ + √3`, and one of them is at most `X + 2` unless the six sector faces of
`Y`'s band point are two-sided deep. -/
theorem exists_tube_thin (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ}
    (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s) (hs : 4644 ≤ s)
    {σ : ℤ × ℤ → Fin N.V} {c : ℤ × ℤ} {L₀ L₁ : ℤ} (hC : IsCyl N σ c L₀ L₁)
    (hH : 2 * seamHt ‖latZ c‖ + ‖latZ c‖ ≤ √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) - 8 * ‖latZ c‖)
    {o₁ : Fin N.V} (ho₁ : N.deg o₁ ≠ 6)
    (hoh : edist (N.vtxPt hP.1 o₁) (N.vtxPt hP.1 h₀) ≤ ENNReal.ofReal (s / 4))
    (hS1 : ∀ y k t, ShortClosing hP y k t → ∃ Y, σ Y = y ∧ cylIn c L₀ L₁ 2 Y ∧
      ‖latZ c‖ + √3 < √3 * ((cH c Y : ℝ) - L₀) / (2 * ‖latZ c‖) ∧
      ‖latZ c‖ + √3 < √3 * ((L₁ : ℝ) - cH c Y) / (2 * ‖latZ c‖)) :
    ∃ t : TubeData N, t.c = c ∧ IsTube hP f h₀ s t ∧
      ∀ W : Finset (Fin N.V), (∀ v ∈ W, v ∉ t.D ∧ ∃ k u, ShortClosing hP v k u) →
        (W.card : ℝ) ≤ 4 * ‖latZ c‖ ^ 2 * (1 + Real.log ‖latZ c‖) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  obtain ⟨hsℓ, hℓ, -, P₀, k₀, R, Y, z₀, h6, hcone, hcR, hclose, hband, hembc, hpole, hz₀, hz₀H, -, hblab, hht⟩ :=
    CylCount.band_of_long hP hsep hs hC hH ho₁ hoh
  obtain ⟨ε, hε, A, B, hwind, hM, hS, hcl, T, Tf, -, -, t2, t3, t4, t5, -, hD, hdisj, -, -, -, -, -, -, -, -,
    hdual, a, b, hnear, hfar⟩ := Tube.tube_placed hU h6 hcone hℓ hcR hclose hband hembc hpole hz₀ hz₀H hH
  obtain ⟨hcnt, hcntf, θ, hθD, hθZ, hθdef, htrial⟩ :=
    TubeNet.tube_net h h6 hcone (by linarith) hcR hclose hband hembc hz₀ hz₀H hH t2 t3 t4 t5 hnear hfar
  obtain ⟨D, near, far, hdi, hdb, hDn, hDf, hnf, hcov, hfaces, hsn, hsf, hoff, hfarD, hfarI, hfarS, hpn, hpf⟩ :=
    TubeSides.tube_sides hP hC hℓ hsℓ ho₁ hoh rfl hH h6 hcone hcR hclose hband hembc hz₀ hz₀H hblab hht t2 t3 t4 t5 hD
  have hc : 0 < ‖latZ c‖ := by linarith
  have hlog : 0 ≤ Real.log ‖latZ c‖ := Real.log_nonneg (by linarith)
  have hsh : 2 * ‖latZ c‖ ≤ seamHt ‖latZ c‖ := by
    rw [seamHt]
    nlinarith
  have h30 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have hmod := hmod_band hc (by linarith [norm_nonneg (latZ c)]) hband hembc
  refine ⟨⟨σ P₀, k₀, c, Y, T, Tf, ε, A, B, a, b, D, near, far, θ⟩, rfl, ?_, ?_⟩
  · refine
      { ell := hℓ, s_le := hsℓ, eps := hε, winding := hwind, modulus := hM, sinh_pos := hS, close := hcl,
        deep_iff := hdi, deep_band := hdb, disj_near := hDn, disj_far := hDf, disj_sides := hnf, cover := hcov,
        faces := hfaces, seam_near := hsn, seam_far := hsf, deep_off_seams := hoff, far_D := hfarD,
        far_images := hfarI, far_seam := hfarS, pins_near := hpn, pins_far := hpf, θ_deep := hθD, θ_rest := hθZ,
        θ_defect := hθdef, trial := htrial, count_near := hcnt, count_far := hcntf, seams_disj := hdisj,
        dual := hdual, band_mod := hmod, seam_band := ?_, deep_corners := ?_ }
    · intro F hF i₀ hi₀ i
      rw [bandY_latZ_eq hc z₀ (corner F i)]
      rcases hi₀ with hi₀ | hi₀
      · have e := abs_le.1 (Tube.abs_im_corner_sub_near hc z₀ t2 t3 hF hi₀ i)
        have : |bandY c z₀ + (stripPt c z₀ (corner F i)).im| < Y - 1 := abs_lt.2 ⟨by linarith, by linarith⟩
        linarith
      · have e := abs_le.1 (Tube.abs_im_corner_sub_far hc z₀ t4 t5 hF hi₀ i)
        have : |bandY c z₀ + (stripPt c z₀ (corner F i)).im| < Y - 1 := abs_lt.2 ⟨by linarith, by linarith⟩
        linarith
    · intro F hF hd i
      rw [bandY_latZ_eq hc z₀ (corner F i)]
      obtain ⟨e1, e2⟩ := TubeSides.im_corner_of_deep2 hc hD hF hd i
      have : |bandY c z₀ + (stripPt c z₀ (corner F i)).im| < Y - 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
  · intro W hW
    refine card_thin_le_ends hC (by linarith) fun v hv => ?_
    obtain ⟨hvD, k, u, hu⟩ := hW v hv
    obtain ⟨Yv, hYv, -, h1, h2⟩ := hS1 v k u hu
    refine ⟨Yv, hYv, h1, h2, ?_⟩
    by_contra hX
    push Not at hX
    obtain ⟨h3, h4⟩ := hX
    have e := hht (Yv - P₀)
    rw [show P₀ + (Yv - P₀) = Yv by abel] at e
    have e' : √3 * ((L₁ : ℝ) - cH c Yv) / (2 * ‖latZ c‖) =
        √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) - √3 * ((cH c Yv : ℝ) - L₀) / (2 * ‖latZ c‖) := by ring
    have i1 : seamHt ‖latZ c‖ + 1 ≤ (stripPt c z₀ (Yv - P₀)).im := by linarith
    have i2 : (stripPt c z₀ (Yv - P₀)).im ≤
        √3 * ((L₁ : ℝ) - L₀) / (2 * ‖latZ c‖) - 8 * ‖latZ c‖ - seamHt ‖latZ c‖ - 1 := by linarith
    have hb := TubeSides.band_of_im hc hz₀ hz₀H (by linarith) (by linarith)
    exact hvD ((hdi v).2 ⟨Yv - P₀, hb, fun k => TubeSides.deep_of_im hc hD i1 i2 k, by
      rw [hblab _ (by linarith), show P₀ + (Yv - P₀) = Yv by abel, hYv]⟩)

end

end FixedSep.NetSum
