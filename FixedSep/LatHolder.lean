import FixedSep.LatDisc

/-!
# E1b part 3, packet 9: Hölder decay and the mean-value bound

The second packet of step 5 of `notes/e1-trial/PLAN.md` §3 (nw113 §4, (17)–(21)), by the two-dimensional substitute
for Delmotte's estimates of `E1B3-PLAN.md`, which the math desk accepted (its check of 10-31 19:14,
`neoconvex-archive/math-desk/audits/e1b3-plan-2026-10-31/CHECK.md`). On packet 8 (`LatDisc`): `E_x(ρ)` is
`discEnergy w u x ρ`, `E_ring(s)` is `ringEnergy w u x s`, and `κ = Λ/λ`.

Rings at different levels have disjoint edges (`sum_ringEnergy_add_le`, `sum_ring_le_sum_latBall`), so among the rings
at the levels `a ≤ s < b` one has at most the average energy (`exists_ringEnergy_le`). (M) and (R) on one ring bound
`u` about the ring's middle value on its disc (`exists_sq_sub_le_ringEnergy`, `sq_sub_le_ringEnergy_disc`). With (C),
hole filling: `E_x(ρ) ≤ 1800κ (E_x(4ρ) − E_x(ρ))` for `ρ ≥ 1` (`discEnergy_le_hole`), so `E_x(ρ) ≤ θ E_x(4ρ)` with
`θ = 1800κ/(1 + 1800κ)` (`discEnergy_le_theta`) and `E_x(ρ) ≤ θ^k E_x(4^k ρ)` (`discEnergy_le_pow`). With
`E_x(r) ≤ 600ΛM²` when `|u| ≤ M` on `D(x, 2r)` (`discEnergy_le_sq_bound`) and a good ring in `[ρ, 2ρ)`
(`sq_sub_le_discEnergy`), (17): for symmetric weights with `λ ≤ w ≤ Λ` on `D(x, R)`, `u` harmonic on `B(x, R)`,
`|u| ≤ M` on `D(x, R)`, `1 ≤ ρ` and `4^{k+1} ρ ≤ R`, every two points of `D(x, ρ)` have
`(u z − u z′)² ≤ 7200κ θ^k M²` (`sq_sub_le_holder`), so `|u z − u z′| ≤ 85 √κ (√θ)^k M` (`abs_sub_le_holder`); in
nw113's form, `|u(y) − u(x)| ≤ 85 √κ 16^γ (N(y − x)/R)^γ M` on `D(x, R)` with `γ = log(1/θ)/log 16`
(`abs_sub_le_holder_rpow`). (18): for `R ≥ 2`, symmetric weights with `λ ≤ w ≤ Λ` on `D(x, 2R)` and `u` harmonic on
`B(x, 2R)`, `u(y)² ≤ (4/3 + 20736κ) R^{−2} Σ_{D(x, 2R)} u²` on `D(x, R)` (`sq_le_meanValue`; `abs_le_meanValue` with
the square root). `θ` and `γ` enter as hypotheses `θ = …` and `γ = …`; the packet makes no definitions.

Note 1: E1c's departures from fixed-base §4 make the cones' share of `e` `O(K^{−1/4} log³K)`, not the proof's
`K^{−1/2} log³K`, so the Lean proof gives `e → 0`, not the proof's rate.
-/

set_option autoImplicit false

namespace FixedSep.LatHolder

noncomputable section

open FixedSep Seam LatDev CornerRow LatLift AvgOp LatGreen LatDisc Fin.NatCast

/-- `N(y − x) = 0` only at `y = x`. -/
theorem eq_of_latNorm_sub_eq_zero {x y : ℤ × ℤ} (h : latNorm (y - x) = 0) : y = x := by
  have h1 := latNorm_ge (y - x)
  rw [h] at h1
  simp only [Nat.cast_zero, Prod.fst_sub, Prod.snd_sub] at h1
  have h2 : y.1 - x.1 = 0 := abs_nonpos_iff.1 h1.1
  have h3 : y.2 - x.2 = 0 := abs_nonpos_iff.1 h1.2.1
  exact Prod.ext (by linarith) (by linarith)

/-- A ring's energy is nonnegative where its weights are. -/
theorem ringEnergy_nonneg {w : ℤ × ℤ → Fin 6 → ℝ} (u : ℤ × ℤ → ℝ) {x : ℤ × ℤ} {s : ℕ}
    (hw : ∀ i < 6 * s, 0 ≤ w (x + latRingPt s i) (ringDir s i)) : 0 ≤ ringEnergy w u x s := by
  unfold ringEnergy
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i (Finset.mem_range.1 hi)) (sq_nonneg _)

/-- A disc's energy is nonnegative where the weights are. -/
theorem discEnergy_nonneg {w : ℤ × ℤ → Fin 6 → ℝ} (u : ℤ × ℤ → ℝ) {x : ℤ × ℤ} {ρ : ℕ}
    (hw : ∀ y, latNorm (y - x) ≤ ρ → ∀ j, 0 ≤ w y j) : 0 ≤ discEnergy w u x ρ := by
  unfold discEnergy
  refine Finset.sum_nonneg fun y hy => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact mul_nonneg (hw y (mem_latBall.1 hy) j) (sq_nonneg _)
  · exact le_rfl

/-- The rings at the levels `a ≤ s < b` and the disc `D(x, ρ)`, for `ρ < a ≤ b ≤ ρ'' + 1`, have disjoint sets of
directed edges, all with both ends in `D(x, ρ'')`: their energies add up to at most `E_x(ρ'')`. -/
theorem sum_ringEnergy_add_le {w : ℤ × ℤ → Fin 6 → ℝ} (u : ℤ × ℤ → ℝ) {x : ℤ × ℤ} {ρ a b ρ'' : ℕ}
    (ha : ρ < a) (hab : a ≤ b) (hb : b ≤ ρ'' + 1) (hw : ∀ y, latNorm (y - x) ≤ ρ'' → ∀ j, 0 ≤ w y j) :
    ∑ s ∈ Finset.Ico a b, ringEnergy w u x s + discEnergy w u x ρ ≤ discEnergy w u x ρ'' := by
  -- the energy of a directed edge, and the same on the edges ending in `D(x, r)`
  let F : (ℤ × ℤ) × Fin 6 → ℝ := fun p => w p.1 p.2 * (u p.1 - u (p.1 + ustep p.2)) ^ 2
  let f : ℕ → (ℤ × ℤ) × Fin 6 → ℝ := fun r p => if latNorm (p.1 + ustep p.2 - x) ≤ r then F p else 0
  have hE : ∀ r, discEnergy w u x r = ∑ p ∈ latBall x r ×ˢ (Finset.univ : Finset (Fin 6)), f r p := by
    intro r
    rw [Finset.sum_product]
    rfl
  have hF : ∀ p : (ℤ × ℤ) × Fin 6, latNorm (p.1 - x) ≤ ρ'' → 0 ≤ F p := fun p hp =>
    mul_nonneg (hw p.1 hp p.2) (sq_nonneg _)
  have hf : ∀ r (p : (ℤ × ℤ) × Fin 6), latNorm (p.1 - x) ≤ ρ'' → 0 ≤ f r p := by
    intro r p hp
    show 0 ≤ if latNorm (p.1 + ustep p.2 - x) ≤ r then F p else 0
    split_ifs
    · exact hF p hp
    · exact le_rfl
  -- the ring edges, indexed by the level `s` and the step `i`
  let φ : (Σ _ : ℕ, ℕ) → (ℤ × ℤ) × Fin 6 := fun q => (x + latRingPt q.1 q.2, ringDir q.1 q.2)
  have hmem : ∀ q ∈ (Finset.Ico a b).sigma (fun s => Finset.range (6 * s)),
      a ≤ q.1 ∧ q.1 < b ∧ q.2 < 6 * q.1 := by
    intro q hq
    rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hq
    exact ⟨hq.1.1, hq.1.2, hq.2⟩
  have hnorm : ∀ q ∈ (Finset.Ico a b).sigma (fun s => Finset.range (6 * s)), latNorm ((φ q).1 - x) = q.1 := by
    intro q hq
    have h1 : 1 ≤ q.1 := by have := hmem q hq; omega
    show latNorm (x + latRingPt q.1 q.2 - x) = q.1
    rw [add_sub_cancel_left]
    exact latNorm_latRingPt h1 q.2
  have hinj : Set.InjOn φ ((Finset.Ico a b).sigma (fun s => Finset.range (6 * s)) : Set (Σ _ : ℕ, ℕ)) := by
    intro q hq q' hq' h
    have hs : q.1 = q'.1 := by
      have e1 := hnorm q hq
      have e2 := hnorm q' hq'
      rw [h] at e1
      exact e1.symm.trans e2
    have h1 := hmem q hq
    have h2 := hmem q' hq'
    have h' : x + latRingPt q.1 q.2 = x + latRingPt q'.1 q'.2 := congrArg Prod.fst h
    have hpt : latRingPt q.1 q.2 = latRingPt q'.1 q'.2 := add_left_cancel h'
    rw [← hs] at hpt h2
    exact Sigma.ext hs (heq_of_eq (latRingPt_inj (by omega) h1.2.2 h2.2.2 hpt))
  have hring : ∑ s ∈ Finset.Ico a b, ringEnergy w u x s =
      ∑ p ∈ ((Finset.Ico a b).sigma (fun s => Finset.range (6 * s))).image φ, F p := by
    rw [Finset.sum_image hinj, Finset.sum_sigma]
    rfl
  have hsub : ((Finset.Ico a b).sigma (fun s => Finset.range (6 * s))).image φ ⊆
      latBall x ρ'' ×ˢ (Finset.univ : Finset (Fin 6)) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    have h1 := hnorm q hq
    have h2 := hmem q hq
    rw [Finset.mem_product, mem_latBall]
    exact ⟨by omega, Finset.mem_univ _⟩
  have hdisj : Disjoint (((Finset.Ico a b).sigma (fun s => Finset.range (6 * s))).image φ)
      (latBall x ρ ×ˢ (Finset.univ : Finset (Fin 6))) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    have h1 := hnorm q hq
    have h2 := hmem q hq
    have h3 := mem_latBall.1 (Finset.mem_product.1 hp').1
    omega
  have hon : ∀ p ∈ ((Finset.Ico a b).sigma (fun s => Finset.range (6 * s))).image φ, f ρ'' p = F p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    have h2 := hmem q hq
    have h1 : 1 ≤ q.1 := by omega
    have hend : x + latRingPt q.1 q.2 + ustep (ringDir q.1 q.2) - x = latRingPt q.1 (q.2 + 1) := by
      rw [latRingPt_succ h1]
      unfold ringDir
      abel
    show (if latNorm (x + latRingPt q.1 q.2 + ustep (ringDir q.1 q.2) - x) ≤ ρ'' then F (φ q) else 0) = F (φ q)
    rw [hend, latNorm_latRingPt h1, if_pos (show q.1 ≤ ρ'' by omega)]
  have hle : ∀ p ∈ latBall x ρ ×ˢ (Finset.univ : Finset (Fin 6)), f ρ p ≤ f ρ'' p := by
    intro p hp
    have hp1 := mem_latBall.1 (Finset.mem_product.1 hp).1
    show (if latNorm (p.1 + ustep p.2 - x) ≤ ρ then F p else 0) ≤
      (if latNorm (p.1 + ustep p.2 - x) ≤ ρ'' then F p else 0)
    by_cases h1 : latNorm (p.1 + ustep p.2 - x) ≤ ρ
    · rw [if_pos h1, if_pos (h1.trans (show ρ ≤ ρ'' by omega))]
    · rw [if_neg h1]
      split_ifs
      · exact hF p (by omega)
      · exact le_rfl
  have hsubρ : latBall x ρ ×ˢ (Finset.univ : Finset (Fin 6)) ⊆ latBall x ρ'' ×ˢ (Finset.univ : Finset (Fin 6)) :=
    Finset.product_subset_product (fun y hy => mem_latBall.2 ((mem_latBall.1 hy).trans (by omega)))
      (Finset.Subset.refl _)
  rw [hring, hE ρ, hE ρ'', ← Finset.sum_congr rfl hon]
  calc ∑ p ∈ ((Finset.Ico a b).sigma (fun s => Finset.range (6 * s))).image φ, f ρ'' p +
        ∑ p ∈ latBall x ρ ×ˢ (Finset.univ : Finset (Fin 6)), f ρ p
      ≤ ∑ p ∈ ((Finset.Ico a b).sigma (fun s => Finset.range (6 * s))).image φ, f ρ'' p +
        ∑ p ∈ latBall x ρ ×ˢ (Finset.univ : Finset (Fin 6)), f ρ'' p :=
        add_le_add le_rfl (Finset.sum_le_sum hle)
    _ = ∑ p ∈ ((Finset.Ico a b).sigma (fun s => Finset.range (6 * s))).image φ ∪
          latBall x ρ ×ˢ (Finset.univ : Finset (Fin 6)), f ρ'' p := (Finset.sum_union hdisj).symm
    _ ≤ ∑ p ∈ latBall x ρ'' ×ˢ (Finset.univ : Finset (Fin 6)), f ρ'' p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub hsubρ)
          fun p hp _ => hf ρ'' p (mem_latBall.1 (Finset.mem_product.1 hp).1)

/-- Among the rings at the levels `a ≤ s < b`, one has at most the average energy. -/
theorem exists_ringEnergy_le (w : ℤ × ℤ → Fin 6 → ℝ) (u : ℤ × ℤ → ℝ) (x : ℤ × ℤ) {a b : ℕ} (hab : a < b) :
    ∃ s ∈ Finset.Ico a b, ((b - a : ℕ) : ℝ) * ringEnergy w u x s ≤ ∑ t ∈ Finset.Ico a b, ringEnergy w u x t := by
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image (Finset.Ico a b) (ringEnergy w u x)
    ⟨a, Finset.mem_Ico.2 ⟨le_rfl, hab⟩⟩
  refine ⟨s, hs, ?_⟩
  have h := Finset.card_nsmul_le_sum (Finset.Ico a b) (ringEnergy w u x) (ringEnergy w u x s) hmin
  rwa [Nat.card_Ico, nsmul_eq_mul] at h

/-- The rings at the levels `1 ≤ a ≤ s < b ≤ ρ + 1` are disjoint and lie in `D(x, ρ)`: a nonnegative function's sum
over their points is at most its sum over the disc. -/
theorem sum_ring_le_sum_latBall (g : ℤ × ℤ → ℝ) (hg : ∀ z, 0 ≤ g z) (x : ℤ × ℤ) {a b ρ : ℕ} (ha : 1 ≤ a)
    (hb : b ≤ ρ + 1) :
    ∑ s ∈ Finset.Ico a b, ∑ i ∈ Finset.range (6 * s), g (x + latRingPt s i) ≤ ∑ z ∈ latBall x ρ, g z := by
  have hmem : ∀ q ∈ (Finset.Ico a b).sigma (fun s => Finset.range (6 * s)),
      a ≤ q.1 ∧ q.1 < b ∧ q.2 < 6 * q.1 := by
    intro q hq
    rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hq
    exact ⟨hq.1.1, hq.1.2, hq.2⟩
  have hinj : Set.InjOn (fun q : (Σ _ : ℕ, ℕ) => x + latRingPt q.1 q.2)
      ((Finset.Ico a b).sigma (fun s => Finset.range (6 * s)) : Set (Σ _ : ℕ, ℕ)) := by
    intro q hq q' hq' h
    have h1 := hmem q hq
    have h2 := hmem q' hq'
    have h' : x + latRingPt q.1 q.2 = x + latRingPt q'.1 q'.2 := h
    have hpt : latRingPt q.1 q.2 = latRingPt q'.1 q'.2 := add_left_cancel h'
    have hs : q.1 = q'.1 := by
      have e1 := latNorm_latRingPt (show 1 ≤ q.1 by omega) q.2
      have e2 := latNorm_latRingPt (show 1 ≤ q'.1 by omega) q'.2
      rw [hpt] at e1
      exact e1.symm.trans e2
    rw [← hs] at hpt h2
    exact Sigma.ext hs (heq_of_eq (latRingPt_inj (by omega) h1.2.2 h2.2.2 hpt))
  have hsig : ∑ s ∈ Finset.Ico a b, ∑ i ∈ Finset.range (6 * s), g (x + latRingPt s i) =
      ∑ q ∈ (Finset.Ico a b).sigma (fun s => Finset.range (6 * s)), g (x + latRingPt q.1 q.2) :=
    (Finset.sum_sigma _ _ (fun q : (Σ _ : ℕ, ℕ) => g (x + latRingPt q.1 q.2))).symm
  have himg : ∑ q ∈ (Finset.Ico a b).sigma (fun s => Finset.range (6 * s)), g (x + latRingPt q.1 q.2) =
      ∑ z ∈ ((Finset.Ico a b).sigma (fun s => Finset.range (6 * s))).image
        (fun q : (Σ _ : ℕ, ℕ) => x + latRingPt q.1 q.2), g z :=
    (Finset.sum_image hinj).symm
  rw [hsig, himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => hg z
  intro z hz
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
  have h1 := hmem q hq
  show x + latRingPt q.1 q.2 ∈ latBall x ρ
  rw [mem_latBall, add_sub_cancel_left, latNorm_latRingPt (show 1 ≤ q.1 by omega)]
  omega

/-- (M) and (R) on one ring: for `s ≥ 1`, `w > 0` on `B(x, s)`, `u` harmonic there and `w ≥ λ` on the ring's steps,
the ring's middle value `c` has `(u z − c)² ≤ (6s/λ) E_ring(s) / 4` at every point `z` of `D(x, s)`. -/
theorem exists_sq_sub_le_ringEnergy {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ} {x : ℤ × ℤ} {s : ℕ} (hs : 1 ≤ s)
    {lam : ℝ} (hlam : 0 < lam) (hw : ∀ y, latNorm (y - x) < s → ∀ j, 0 < w y j)
    (hu : ∀ y, latNorm (y - x) < s → latLap w u y = 0)
    (hring : ∀ i < 6 * s, lam ≤ w (x + latRingPt s i) (ringDir s i)) :
    ∃ c : ℝ, ∀ z, latNorm (z - x) ≤ s → (u z - c) ^ 2 ≤ 6 * s / lam * ringEnergy w u x s / 4 := by
  have hne : (Finset.range (6 * s)).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
  obtain ⟨i1, -, hmin⟩ := Finset.exists_min_image (Finset.range (6 * s)) (fun i => u (x + latRingPt s i)) hne
  obtain ⟨i2, -, hmax⟩ := Finset.exists_max_image (Finset.range (6 * s)) (fun i => u (x + latRingPt s i)) hne
  have hpt : ∀ i, latNorm (x + latRingPt s i - x) = s := fun i => by
    rw [add_sub_cancel_left]
    exact latNorm_latRingPt hs i
  have hlo : ∀ y, latNorm (y - x) = s → u (x + latRingPt s i1) ≤ u y := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := exists_latRingPt hs hy
    have h : u (x + latRingPt s i1) ≤ u (x + latRingPt s i) := hmin i (Finset.mem_range.2 hi)
    have e : x + latRingPt s i = y := by rw [hiy]; abel
    rwa [e] at h
  have hhi : ∀ y, latNorm (y - x) = s → u y ≤ u (x + latRingPt s i2) := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := exists_latRingPt hs hy
    have h : u (x + latRingPt s i) ≤ u (x + latRingPt s i2) := hmax i (Finset.mem_range.2 hi)
    have e : x + latRingPt s i = y := by rw [hiy]; abel
    rwa [e] at h
  have hR := sq_sub_le_ringEnergy u hs hlam hring (hpt i2) (hpt i1)
  refine ⟨(u (x + latRingPt s i1) + u (x + latRingPt s i2)) / 2, fun z hz => ?_⟩
  have h1 := ge_of_ge_ring hw hu hlo hz
  have h2 := le_of_le_ring hw hu hhi hz
  have h3 : (u z - (u (x + latRingPt s i1) + u (x + latRingPt s i2)) / 2) ^ 2 ≤
      ((u (x + latRingPt s i2) - u (x + latRingPt s i1)) / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  nlinarith

/-- (M) and (R) on one ring, for two points: under the hypotheses of `exists_sq_sub_le_ringEnergy`, every two points
`z`, `z′` of `D(x, s)` have `(u z − u z′)² ≤ (6s/λ) E_ring(s)`. -/
theorem sq_sub_le_ringEnergy_disc {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ} {x : ℤ × ℤ} {s : ℕ} (hs : 1 ≤ s)
    {lam : ℝ} (hlam : 0 < lam) (hw : ∀ y, latNorm (y - x) < s → ∀ j, 0 < w y j)
    (hu : ∀ y, latNorm (y - x) < s → latLap w u y = 0)
    (hring : ∀ i < 6 * s, lam ≤ w (x + latRingPt s i) (ringDir s i)) {z z' : ℤ × ℤ}
    (hz : latNorm (z - x) ≤ s) (hz' : latNorm (z' - x) ≤ s) :
    (u z - u z') ^ 2 ≤ 6 * s / lam * ringEnergy w u x s := by
  obtain ⟨c, hc⟩ := exists_sq_sub_le_ringEnergy hs hlam hw hu hring
  have h1 := hc z hz
  have h2 := hc z' hz'
  nlinarith [sq_nonneg (u z + u z' - 2 * c)]

/-- Hole filling: for `ρ ≥ 1`, symmetric weights with `λ ≤ w ≤ Λ` on `D(x, 4ρ)` and `u` harmonic on `B(x, 4ρ)`,
`E_x(ρ) ≤ 1800κ (E_x(4ρ) − E_x(ρ))`. -/
theorem discEnergy_le_hole {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ} {x : ℤ × ℤ} {ρ : ℕ} (hρ : 1 ≤ ρ)
    {lam Λ : ℝ} (hlam : 0 < lam) (hsymm : ∀ y j, w (y + ustep j) (j + 3) = w y j)
    (hw : ∀ y, latNorm (y - x) ≤ 4 * ρ → ∀ j, lam ≤ w y j ∧ w y j ≤ Λ)
    (hu : ∀ y, latNorm (y - x) < 4 * ρ → latLap w u y = 0) :
    discEnergy w u x ρ ≤ 1800 * (Λ / lam) * (discEnergy w u x (4 * ρ) - discEnergy w u x ρ) := by
  have hx : latNorm (x - x) ≤ 4 * ρ := by rw [sub_self, latNorm_zero]; omega
  have hΛ : 0 ≤ Λ := hlam.le.trans ((hw x hx 0).1.trans (hw x hx 0).2)
  have hκ : 0 ≤ Λ / lam := div_nonneg hΛ hlam.le
  have hw0 : ∀ y, latNorm (y - x) ≤ 4 * ρ → ∀ j, 0 ≤ w y j := fun y hy j => hlam.le.trans (hw y hy j).1
  -- a ring of least energy among the levels `2ρ ≤ s < 4ρ`
  have hsum := sum_ringEnergy_add_le u (ρ := ρ) (a := 2 * ρ) (b := 4 * ρ) (ρ'' := 4 * ρ) (by omega) (by omega)
    (by omega) hw0
  obtain ⟨s, hs, hEs⟩ := exists_ringEnergy_le w u x (a := 2 * ρ) (b := 4 * ρ) (by omega)
  rw [Finset.mem_Ico] at hs
  have hs1 : 1 ≤ s := by omega
  have hring : ∀ i < 6 * s, lam ≤ w (x + latRingPt s i) (ringDir s i) := by
    intro i _
    refine (hw _ ?_ _).1
    rw [add_sub_cancel_left, latNorm_latRingPt hs1]
    omega
  have hEr : 0 ≤ ringEnergy w u x s := ringEnergy_nonneg u fun i hi => hlam.le.trans (hring i hi)
  -- (M) on the ring's disc, about the ring's middle value `c`
  obtain ⟨c, hc⟩ := exists_sq_sub_le_ringEnergy hs1 hlam (fun y hy j => hlam.trans_le (hw y (by omega) j).1)
    (fun y hy => hu y (by omega)) hring
  -- (C) from `ρ` to `2ρ`
  have hC := discEnergy_le (x := x) (ρ := ρ) (ρ' := 2 * ρ) (by omega) hsymm
    (fun y hy j => ⟨hw0 y (by omega) j, (hw y (by omega) j).2⟩) (fun y hy => hu y (by omega)) c
  have hcast : ((2 * ρ : ℕ) : ℝ) - ρ = ρ := by push_cast; ring
  rw [hcast] at hC
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hρne : (ρ : ℝ) ≠ 0 := hρ0.ne'
  have hlamne : lam ≠ 0 := hlam.ne'
  -- the layer has at most `25ρ²` points, each with `(u − c)² ≤ (6s/λ) E_ring(s) / 4`
  have hcard : ((latLayer x ρ (2 * ρ)).card : ℝ) ≤ 25 * (ρ : ℝ) ^ 2 := by
    have h1 : (latLayer x ρ (2 * ρ)).card ≤ (2 * (2 * ρ) + 1) ^ 2 :=
      (Finset.card_filter_le _ _).trans (card_latBall_le x (2 * ρ))
    have h2 : (2 * (2 * ρ) + 1) ^ 2 ≤ 25 * ρ ^ 2 := by nlinarith
    exact_mod_cast h1.trans h2
  have hB0 : 0 ≤ 6 * (s : ℝ) / lam * ringEnergy w u x s / 4 :=
    div_nonneg (mul_nonneg (div_nonneg (by positivity) hlam.le) hEr) (by norm_num)
  have hlayer : ∑ y ∈ latLayer x ρ (2 * ρ), (u y - c) ^ 2 ≤
      25 * (ρ : ℝ) ^ 2 * (6 * (s : ℝ) / lam * ringEnergy w u x s / 4) := by
    have h1 := Finset.sum_le_card_nsmul (latLayer x ρ (2 * ρ)) (fun y => (u y - c) ^ 2)
      (6 * (s : ℝ) / lam * ringEnergy w u x s / 4) fun y hy => hc y (by rw [mem_latLayer] at hy; omega)
    rw [nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hcard hB0)
  -- the ring's energy is at most the average over the `2ρ` levels
  have hsub : ((4 * ρ - 2 * ρ : ℕ) : ℝ) = 2 * ρ := by
    rw [show 4 * ρ - 2 * ρ = 2 * ρ by omega]
    push_cast
    ring
  rw [hsub] at hEs
  have hsR : (s : ℝ) ≤ 4 * ρ := by exact_mod_cast (by omega : s ≤ 4 * ρ)
  calc discEnergy w u x ρ
      ≤ 24 * Λ / (ρ : ℝ) ^ 2 * (25 * (ρ : ℝ) ^ 2 * (6 * (s : ℝ) / lam * ringEnergy w u x s / 4)) :=
        hC.trans (mul_le_mul_of_nonneg_left hlayer (div_nonneg (by linarith) (by positivity)))
    _ = 900 * (Λ / lam) * ((s : ℝ) * ringEnergy w u x s) := by field_simp; ring
    _ ≤ 900 * (Λ / lam) * (4 * ρ * ringEnergy w u x s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsR hEr) (by linarith)
    _ = 1800 * (Λ / lam) * (2 * ρ * ringEnergy w u x s) := by ring
    _ ≤ 1800 * (Λ / lam) * (discEnergy w u x (4 * ρ) - discEnergy w u x ρ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- Hole filling as a decay: `E_x(ρ) ≤ θ E_x(4ρ)`, `θ = 1800κ/(1 + 1800κ)`. -/
theorem discEnergy_le_theta {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ} {x : ℤ × ℤ} {ρ : ℕ} (hρ : 1 ≤ ρ)
    {lam Λ θ : ℝ} (hlam : 0 < lam) (hθ : θ = 1800 * (Λ / lam) / (1 + 1800 * (Λ / lam)))
    (hsymm : ∀ y j, w (y + ustep j) (j + 3) = w y j)
    (hw : ∀ y, latNorm (y - x) ≤ 4 * ρ → ∀ j, lam ≤ w y j ∧ w y j ≤ Λ)
    (hu : ∀ y, latNorm (y - x) < 4 * ρ → latLap w u y = 0) :
    discEnergy w u x ρ ≤ θ * discEnergy w u x (4 * ρ) := by
  have h := discEnergy_le_hole hρ hlam hsymm hw hu
  have hx : latNorm (x - x) ≤ 4 * ρ := by rw [sub_self, latNorm_zero]; omega
  have hκ : 0 ≤ Λ / lam := div_nonneg (hlam.le.trans ((hw x hx 0).1.trans (hw x hx 0).2)) hlam.le
  have hpos : (0 : ℝ) < 1 + 1800 * (Λ / lam) := by linarith
  rw [hθ, div_mul_eq_mul_div, le_div_iff₀ hpos]
  nlinarith

/-- The iteration: `E_x(ρ) ≤ θ^k E_x(4^k ρ)` for symmetric weights with `λ ≤ w ≤ Λ` on `D(x, 4^k ρ)` and `u`
harmonic on `B(x, 4^k ρ)`. -/
theorem discEnergy_le_pow {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ} {x : ℤ × ℤ} {ρ : ℕ} (hρ : 1 ≤ ρ)
    {lam Λ θ : ℝ} (hlam : 0 < lam) (hθ : θ = 1800 * (Λ / lam) / (1 + 1800 * (Λ / lam)))
    (hsymm : ∀ y j, w (y + ustep j) (j + 3) = w y j) (k : ℕ)
    (hw : ∀ y, latNorm (y - x) ≤ 4 ^ k * ρ → ∀ j, lam ≤ w y j ∧ w y j ≤ Λ)
    (hu : ∀ y, latNorm (y - x) < 4 ^ k * ρ → latLap w u y = 0) :
    discEnergy w u x ρ ≤ θ ^ k * discEnergy w u x (4 ^ k * ρ) := by
  revert hw hu
  induction k with
  | zero =>
    intro _ _
    simp
  | succ k ih =>
    intro hw hu
    have hk : 4 ^ k * ρ ≤ 4 ^ (k + 1) * ρ :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h1 := ih (fun y hy j => hw y (hy.trans hk) j) (fun y hy => hu y (hy.trans_le hk))
    have h4 : 4 * (4 ^ k * ρ) = 4 ^ (k + 1) * ρ := by ring
    have hρk : 1 ≤ 4 ^ k * ρ := hρ.trans (Nat.le_mul_of_pos_left ρ (by positivity))
    have h2 := discEnergy_le_theta (ρ := 4 ^ k * ρ) hρk hlam hθ hsymm (fun y hy j => hw y (hy.trans h4.le) j)
      (fun y hy => hu y (hy.trans_le h4.le))
    rw [h4] at h2
    have hx : latNorm (x - x) ≤ 4 ^ (k + 1) * ρ := by rw [sub_self, latNorm_zero]; omega
    have hκ : 0 ≤ Λ / lam := div_nonneg (hlam.le.trans ((hw x hx 0).1.trans (hw x hx 0).2)) hlam.le
    have hθ0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg (by linarith) (by linarith)
    calc discEnergy w u x ρ ≤ θ ^ k * discEnergy w u x (4 ^ k * ρ) := h1
      _ ≤ θ ^ k * (θ * discEnergy w u x (4 ^ (k + 1) * ρ)) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hθ0 k)
      _ = θ ^ (k + 1) * discEnergy w u x (4 ^ (k + 1) * ρ) := by ring

/-- (C) with `c = 0`: `E_x(r) ≤ 600 Λ M²` for `r ≥ 1`, symmetric weights in `[0, Λ]` on `B(x, 2r)`, `u` harmonic
there and `|u| ≤ M` on `D(x, 2r)`. -/
theorem discEnergy_le_sq_bound {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ} {x : ℤ × ℤ} {r : ℕ} (hr : 1 ≤ r)
    {Λ M : ℝ} (hsymm : ∀ y j, w (y + ustep j) (j + 3) = w y j)
    (hw : ∀ y, latNorm (y - x) < 2 * r → ∀ j, 0 ≤ w y j ∧ w y j ≤ Λ)
    (hu : ∀ y, latNorm (y - x) < 2 * r → latLap w u y = 0) (hM : ∀ y, latNorm (y - x) ≤ 2 * r → |u y| ≤ M) :
    discEnergy w u x r ≤ 600 * Λ * M ^ 2 := by
  have hx : latNorm (x - x) < 2 * r := by rw [sub_self, latNorm_zero]; omega
  have hΛ : 0 ≤ Λ := (hw x hx 0).1.trans (hw x hx 0).2
  have hC := discEnergy_le (ρ := r) (ρ' := 2 * r) (by omega) hsymm hw hu 0
  have hcast : ((2 * r : ℕ) : ℝ) - r = r := by push_cast; ring
  rw [hcast] at hC
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hrne : (r : ℝ) ≠ 0 := hr0.ne'
  have hcard : ((latLayer x r (2 * r)).card : ℝ) ≤ 25 * (r : ℝ) ^ 2 := by
    have h1 : (latLayer x r (2 * r)).card ≤ (2 * (2 * r) + 1) ^ 2 :=
      (Finset.card_filter_le _ _).trans (card_latBall_le x (2 * r))
    have h2 : (2 * (2 * r) + 1) ^ 2 ≤ 25 * r ^ 2 := by nlinarith
    exact_mod_cast h1.trans h2
  have hlayer : ∑ y ∈ latLayer x r (2 * r), (u y - 0) ^ 2 ≤ 25 * (r : ℝ) ^ 2 * M ^ 2 := by
    have h1 := Finset.sum_le_card_nsmul (latLayer x r (2 * r)) (fun y => (u y - 0) ^ 2) (M ^ 2) fun y hy => by
      have h := abs_le.1 (hM y (mem_latLayer.1 hy).2)
      show (u y - 0) ^ 2 ≤ M ^ 2
      rw [sub_zero]
      exact sq_le_sq' h.1 h.2
    rw [nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg M))
  calc discEnergy w u x r ≤ 24 * Λ / (r : ℝ) ^ 2 * (25 * (r : ℝ) ^ 2 * M ^ 2) :=
        hC.trans (mul_le_mul_of_nonneg_left hlayer (div_nonneg (by linarith) (by positivity)))
    _ = 600 * Λ * M ^ 2 := by field_simp; ring

/-- A good ring in `[ρ, 2ρ)`: for `ρ ≥ 1`, `w ≥ λ` on `D(x, 2ρ)` and `u` harmonic on `B(x, 2ρ)`, every two points of
`D(x, ρ)` have `(u z − u z′)² ≤ (12/λ) E_x(2ρ)`. -/
theorem sq_sub_le_discEnergy {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ} {x : ℤ × ℤ} {ρ : ℕ} (hρ : 1 ≤ ρ) {lam : ℝ}
    (hlam : 0 < lam) (hw : ∀ y, latNorm (y - x) ≤ 2 * ρ → ∀ j, lam ≤ w y j)
    (hu : ∀ y, latNorm (y - x) < 2 * ρ → latLap w u y = 0) {z z' : ℤ × ℤ} (hz : latNorm (z - x) ≤ ρ)
    (hz' : latNorm (z' - x) ≤ ρ) : (u z - u z') ^ 2 ≤ 12 / lam * discEnergy w u x (2 * ρ) := by
  have hw0 : ∀ y, latNorm (y - x) ≤ 2 * ρ → ∀ j, 0 ≤ w y j := fun y hy j => hlam.le.trans (hw y hy j)
  have hsum := sum_ringEnergy_add_le u (ρ := ρ - 1) (a := ρ) (b := 2 * ρ) (ρ'' := 2 * ρ) (by omega) (by omega)
    (by omega) hw0
  have hE0 := discEnergy_nonneg u (x := x) (ρ := ρ - 1) fun y hy j => hw0 y (by omega) j
  obtain ⟨s, hs, hEs⟩ := exists_ringEnergy_le w u x (a := ρ) (b := 2 * ρ) (by omega)
  rw [Finset.mem_Ico] at hs
  have hs1 : 1 ≤ s := by omega
  have hring : ∀ i < 6 * s, lam ≤ w (x + latRingPt s i) (ringDir s i) := by
    intro i _
    refine hw _ ?_ _
    rw [add_sub_cancel_left, latNorm_latRingPt hs1]
    omega
  have hEr : 0 ≤ ringEnergy w u x s := ringEnergy_nonneg u fun i hi => hlam.le.trans (hring i hi)
  have h := sq_sub_le_ringEnergy_disc hs1 hlam (fun y hy j => hlam.trans_le (hw y (by omega) j))
    (fun y hy => hu y (by omega)) hring (by omega : latNorm (z - x) ≤ s) (by omega : latNorm (z' - x) ≤ s)
  have hsub : ((2 * ρ - ρ : ℕ) : ℝ) = ρ := by rw [show 2 * ρ - ρ = ρ by omega]
  rw [hsub] at hEs
  have hsR : (s : ℝ) ≤ 2 * ρ := by exact_mod_cast (by omega : s ≤ 2 * ρ)
  have h12 : 6 * (s : ℝ) * ringEnergy w u x s ≤ 12 * (ρ * ringEnergy w u x s) := by nlinarith
  calc (u z - u z') ^ 2 ≤ 6 * s / lam * ringEnergy w u x s := h
    _ = 6 * s * ringEnergy w u x s / lam := by ring
    _ ≤ 12 * (ρ * ringEnergy w u x s) / lam := div_le_div_of_nonneg_right h12 hlam.le
    _ ≤ 12 * discEnergy w u x (2 * ρ) / lam := div_le_div_of_nonneg_right (by linarith) hlam.le
    _ = 12 / lam * discEnergy w u x (2 * ρ) := by ring

/-- (17), the decay of the oscillation, squared: for symmetric weights with `λ ≤ w ≤ Λ` on `D(x, R)`, `u` harmonic on
`B(x, R)`, `|u| ≤ M` on `D(x, R)`, `1 ≤ ρ` and `4^{k+1} ρ ≤ R`, every two points of `D(x, ρ)` have
`(u z − u z′)² ≤ 7200κ θ^k M²`. -/
theorem sq_sub_le_holder {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ} {x : ℤ × ℤ} {ρ R k : ℕ} (hρ : 1 ≤ ρ)
    (hR : 4 ^ (k + 1) * ρ ≤ R) {lam Λ M θ : ℝ} (hlam : 0 < lam)
    (hθ : θ = 1800 * (Λ / lam) / (1 + 1800 * (Λ / lam))) (hsymm : ∀ y j, w (y + ustep j) (j + 3) = w y j)
    (hw : ∀ y, latNorm (y - x) ≤ R → ∀ j, lam ≤ w y j ∧ w y j ≤ Λ)
    (hu : ∀ y, latNorm (y - x) < R → latLap w u y = 0) (hM : ∀ y, latNorm (y - x) ≤ R → |u y| ≤ M)
    {z z' : ℤ × ℤ} (hz : latNorm (z - x) ≤ ρ) (hz' : latNorm (z' - x) ≤ ρ) :
    (u z - u z') ^ 2 ≤ 7200 * (Λ / lam) * θ ^ k * M ^ 2 := by
  have hx : latNorm (x - x) ≤ R := by rw [sub_self, latNorm_zero]; omega
  have hΛ : 0 ≤ Λ := hlam.le.trans ((hw x hx 0).1.trans (hw x hx 0).2)
  have hκ : 0 ≤ Λ / lam := div_nonneg hΛ hlam.le
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg (by linarith) (by linarith)
  have hlamne : lam ≠ 0 := hlam.ne'
  -- the radii: `2ρ ≤ 4^k · 2ρ` and `2 · (4^k · 2ρ) = 4^(k+1) ρ ≤ R`
  have e : 2 * (4 ^ k * (2 * ρ)) = 4 ^ (k + 1) * ρ := by ring
  have h1 : 2 * ρ ≤ 4 ^ k * (2 * ρ) := Nat.le_mul_of_pos_left _ (by positivity)
  have h2 : 4 ^ k * (2 * ρ) ≤ R := by omega
  have hF := sq_sub_le_discEnergy hρ hlam (fun y hy j => (hw y (by omega) j).1) (fun y hy => hu y (by omega)) hz hz'
  have hP := discEnergy_le_pow (ρ := 2 * ρ) (by omega) hlam hθ hsymm k (fun y hy j => hw y (hy.trans h2) j)
    (fun y hy => hu y (hy.trans_le h2))
  have hB := discEnergy_le_sq_bound (x := x) (r := 4 ^ k * (2 * ρ)) (by omega) hsymm
    (fun y hy j => ⟨hlam.le.trans (hw y (by omega) j).1, (hw y (by omega) j).2⟩) (fun y hy => hu y (by omega))
    (fun y hy => hM y (by omega))
  calc (u z - u z') ^ 2 ≤ 12 / lam * discEnergy w u x (2 * ρ) := hF
    _ ≤ 12 / lam * (θ ^ k * (600 * Λ * M ^ 2)) :=
        mul_le_mul_of_nonneg_left (hP.trans (mul_le_mul_of_nonneg_left hB (pow_nonneg hθ0 k)))
          (div_nonneg (by norm_num) hlam.le)
    _ = 7200 * (Λ / lam) * θ ^ k * M ^ 2 := by field_simp; ring

/-- (17), the decay of the oscillation: under the hypotheses of `sq_sub_le_holder`, every two points of `D(x, ρ)` have
`|u z − u z′| ≤ 85 √κ (√θ)^k M`. -/
theorem abs_sub_le_holder {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ} {x : ℤ × ℤ} {ρ R k : ℕ} (hρ : 1 ≤ ρ)
    (hR : 4 ^ (k + 1) * ρ ≤ R) {lam Λ M θ : ℝ} (hlam : 0 < lam)
    (hθ : θ = 1800 * (Λ / lam) / (1 + 1800 * (Λ / lam))) (hsymm : ∀ y j, w (y + ustep j) (j + 3) = w y j)
    (hw : ∀ y, latNorm (y - x) ≤ R → ∀ j, lam ≤ w y j ∧ w y j ≤ Λ)
    (hu : ∀ y, latNorm (y - x) < R → latLap w u y = 0) (hM : ∀ y, latNorm (y - x) ≤ R → |u y| ≤ M)
    {z z' : ℤ × ℤ} (hz : latNorm (z - x) ≤ ρ) (hz' : latNorm (z' - x) ≤ ρ) :
    |u z - u z'| ≤ 85 * Real.sqrt (Λ / lam) * Real.sqrt θ ^ k * M := by
  have h := sq_sub_le_holder hρ hR hlam hθ hsymm hw hu hM hz hz'
  have hx : latNorm (x - x) ≤ R := by rw [sub_self, latNorm_zero]; omega
  have hΛ : 0 ≤ Λ := hlam.le.trans ((hw x hx 0).1.trans (hw x hx 0).2)
  have hκ : 0 ≤ Λ / lam := div_nonneg hΛ hlam.le
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg (by linarith) (by linarith)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  have hrhs : 0 ≤ 85 * Real.sqrt (Λ / lam) * Real.sqrt θ ^ k * M := mul_nonneg (by positivity) hM0
  have e1 : Real.sqrt (Λ / lam) ^ 2 = Λ / lam := Real.sq_sqrt hκ
  have e2 : (Real.sqrt θ ^ k) ^ 2 = θ ^ k := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hθ0]
  have hsq : (u z - u z') ^ 2 ≤ (85 * Real.sqrt (Λ / lam) * Real.sqrt θ ^ k * M) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, e1, e2]
    have : 0 ≤ Λ / lam * θ ^ k * M ^ 2 := mul_nonneg (mul_nonneg hκ (pow_nonneg hθ0 k)) (sq_nonneg M)
    nlinarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs]
  exact Real.sqrt_le_sqrt hsq

/-- (17) in nw113's form: for symmetric weights with `λ ≤ w ≤ Λ` on `D(x, R)`, `u` harmonic on `B(x, R)` and
`|u| ≤ M` on `D(x, R)`, every `y` of `D(x, R)` has `|u(y) − u(x)| ≤ 85 √κ 16^γ (N(y − x)/R)^γ M`, where
`θ = 1800κ/(1 + 1800κ)` and `γ = log(1/θ)/log 16`. -/
theorem abs_sub_le_holder_rpow {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ} {x : ℤ × ℤ} {R : ℕ}
    {lam Λ M θ γ : ℝ} (hlam : 0 < lam) (hθ : θ = 1800 * (Λ / lam) / (1 + 1800 * (Λ / lam)))
    (hγ : γ = Real.log (1 / θ) / Real.log 16) (hsymm : ∀ y j, w (y + ustep j) (j + 3) = w y j)
    (hw : ∀ y, latNorm (y - x) ≤ R → ∀ j, lam ≤ w y j ∧ w y j ≤ Λ)
    (hu : ∀ y, latNorm (y - x) < R → latLap w u y = 0) (hM : ∀ y, latNorm (y - x) ≤ R → |u y| ≤ M)
    {y : ℤ × ℤ} (hy : latNorm (y - x) ≤ R) :
    |u y - u x| ≤ 85 * Real.sqrt (Λ / lam) * 16 ^ γ * ((latNorm (y - x) : ℝ) / R) ^ γ * M := by
  have hx : latNorm (x - x) ≤ R := by rw [sub_self, latNorm_zero]; omega
  have hΛ : lam ≤ Λ := (hw x hx 0).1.trans (hw x hx 0).2
  have hκ1 : 1 ≤ Λ / lam := (one_le_div hlam).2 hΛ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  have hK : 0 < 1800 * (Λ / lam) := by linarith
  have hθ0 : 0 < θ := by rw [hθ]; exact div_pos hK (by linarith)
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  have hl16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hγ0 : 0 < γ := by
    rw [hγ]
    refine div_pos (Real.log_pos ?_) hl16
    rw [one_div]
    exact (one_lt_inv₀ hθ0).2 hθ1
  have hsq1 : 1 ≤ Real.sqrt (Λ / lam) := by
    have := Real.sqrt_le_sqrt hκ1
    rwa [Real.sqrt_one] at this
  have hrhs0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ 85 * Real.sqrt (Λ / lam) * 16 ^ γ * t ^ γ * M := fun t ht =>
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg ht _)) hM0
  by_cases hy0 : latNorm (y - x) = 0
  · have hyx := eq_of_latNorm_sub_eq_zero hy0
    have h0 : u y - u x = 0 := by rw [hyx, sub_self]
    rw [h0, abs_zero]
    exact hrhs0 _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hρ1 : 1 ≤ latNorm (y - x) := Nat.one_le_iff_ne_zero.2 hy0
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hxρ : latNorm (x - x) ≤ latNorm (y - x) := by rw [sub_self, latNorm_zero]; omega
  have hq0 : 0 ≤ (latNorm (y - x) : ℝ) / R := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  by_cases hsmall : R < 4 * latNorm (y - x)
  · -- near the edge of the disc: `|u y − u x| ≤ 2M`
    have h2M : |u y - u x| ≤ 2 * M := by
      have h1 := abs_le.1 (hM y hy)
      have h2 := abs_le.1 (hM x hx)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hbase : 1 ≤ 16 * ((latNorm (y - x) : ℝ) / R) := by
      rw [← mul_div_assoc, one_le_div hR0]
      have : (R : ℝ) < 4 * latNorm (y - x) := by exact_mod_cast hsmall
      linarith
    have hge : 1 ≤ (16 : ℝ) ^ γ * ((latNorm (y - x) : ℝ) / R) ^ γ := by
      rw [← Real.mul_rpow (by norm_num) hq0]
      exact Real.one_le_rpow hbase hγ0.le
    have h85 : 85 ≤ 85 * Real.sqrt (Λ / lam) * ((16 : ℝ) ^ γ * ((latNorm (y - x) : ℝ) / R) ^ γ) := by
      nlinarith
    calc |u y - u x| ≤ 2 * M := h2M
      _ ≤ 85 * Real.sqrt (Λ / lam) * ((16 : ℝ) ^ γ * ((latNorm (y - x) : ℝ) / R) ^ γ) * M := by nlinarith
      _ = 85 * Real.sqrt (Λ / lam) * 16 ^ γ * ((latNorm (y - x) : ℝ) / R) ^ γ * M := by ring
  -- `k` with `4^(k+1) N(y − x) ≤ R < 4^(k+2) N(y − x)`
  push Not at hsmall
  have hpow : ∀ n : ℕ, n < 4 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; omega
  have hex : ∃ k : ℕ, R < 4 ^ (k + 2) * latNorm (y - x) := by
    refine ⟨R, ?_⟩
    have h1 := hpow (R + 2)
    have h2 : 4 ^ (R + 2) ≤ 4 ^ (R + 2) * latNorm (y - x) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.find hex := ⟨_, rfl⟩
  have hk2 : R < 4 ^ (k + 2) * latNorm (y - x) := hk ▸ Nat.find_spec hex
  have hk1 : 4 ^ (k + 1) * latNorm (y - x) ≤ R := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]
      simpa using hsmall
    · have h := Nat.find_min hex (show k - 1 < Nat.find hex by omega)
      push Not at h
      rwa [show k - 1 + 2 = k + 1 by omega] at h
  have h17 := abs_sub_le_holder hρ1 hk1 hlam hθ hsymm hw hu hM (z := y) (z' := x) le_rfl hxρ
  -- `(√θ)^k ≤ 16^γ (N(y − x)/R)^γ`
  have hkey : Real.sqrt θ ^ k ≤ (16 : ℝ) ^ γ * ((latNorm (y - x) : ℝ) / R) ^ γ := by
    have ht : 0 < 16 * ((latNorm (y - x) : ℝ) / R) := by
      have : (0 : ℝ) < latNorm (y - x) := by exact_mod_cast hρ1
      positivity
    rw [← Real.mul_rpow (by norm_num) hq0, Real.rpow_def_of_pos ht]
    have hs : Real.sqrt θ ^ k = Real.exp (k * Real.log (Real.sqrt θ)) := by
      rw [Real.exp_nat_mul, Real.exp_log (Real.sqrt_pos.2 hθ0)]
    have hlogθ : Real.log θ = -(γ * Real.log 16) := by
      rw [hγ, div_mul_cancel₀ _ hl16.ne', one_div, Real.log_inv, neg_neg]
    have hl4 : Real.log 16 = 2 * Real.log 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [hs, Real.log_sqrt hθ0.le, hlogθ, hl4, Real.exp_le_exp]
    -- `−k log 4 ≤ log(16 N(y − x)/R)`, as `16 N(y − x) 4^k > R`
    have h4k : 1 ≤ 16 * ((latNorm (y - x) : ℝ) / R) * 4 ^ k := by
      have h1 : (R : ℝ) < 4 ^ (k + 2) * latNorm (y - x) := by exact_mod_cast hk2
      have h2 : (4 : ℝ) ^ (k + 2) = 16 * 4 ^ k := by rw [pow_add]; norm_num; ring
      rw [show 16 * ((latNorm (y - x) : ℝ) / R) * 4 ^ k = 16 * latNorm (y - x) * 4 ^ k / R by ring,
        one_le_div hR0]
      rw [h2] at h1
      linarith
    have hlog : -(k * Real.log 4) ≤ Real.log (16 * ((latNorm (y - x) : ℝ) / R)) := by
      have h := Real.log_nonneg h4k
      rw [Real.log_mul ht.ne' (by positivity), Real.log_pow] at h
      linarith
    have h := mul_le_mul_of_nonneg_left hlog hγ0.le
    linarith
  calc |u y - u x| ≤ 85 * Real.sqrt (Λ / lam) * Real.sqrt θ ^ k * M := h17
    _ ≤ 85 * Real.sqrt (Λ / lam) * ((16 : ℝ) ^ γ * ((latNorm (y - x) : ℝ) / R) ^ γ) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkey (by positivity)) hM0
    _ = 85 * Real.sqrt (Λ / lam) * 16 ^ γ * ((latNorm (y - x) : ℝ) / R) ^ γ * M := by ring

/-- (18), the mean-value bound: for `R ≥ 2`, symmetric weights with `λ ≤ w ≤ Λ` on `D(x, 2R)` and `u` harmonic on
`B(x, 2R)`, every `y` of `D(x, R)` has `u(y)² ≤ (4/3 + 20736κ) R^{−2} Σ_{D(x, 2R)} u²`. -/
theorem sq_le_meanValue {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ} {x : ℤ × ℤ} {R : ℕ} (hR : 2 ≤ R) {lam Λ : ℝ}
    (hlam : 0 < lam) (hsymm : ∀ y j, w (y + ustep j) (j + 3) = w y j)
    (hw : ∀ y, latNorm (y - x) ≤ 2 * R → ∀ j, lam ≤ w y j ∧ w y j ≤ Λ)
    (hu : ∀ y, latNorm (y - x) < 2 * R → latLap w u y = 0) {y : ℤ × ℤ} (hy : latNorm (y - x) ≤ R) :
    u y ^ 2 ≤ (4 / 3 + 20736 * (Λ / lam)) / (R : ℝ) ^ 2 * ∑ z ∈ latBall x (2 * R), u z ^ 2 := by
  have hx : latNorm (x - x) ≤ 2 * R := by rw [sub_self, latNorm_zero]; omega
  have hΛ : 0 ≤ Λ := hlam.le.trans ((hw x hx 0).1.trans (hw x hx 0).2)
  have hw0 : ∀ y, latNorm (y - x) ≤ 2 * R → ∀ j, 0 ≤ w y j := fun y hy j => hlam.le.trans (hw y hy j).1
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hlamne : lam ≠ 0 := hlam.ne'
  have hRne : (R : ℝ) ≠ 0 := hR0.ne'
  -- `m = ⌈R/2⌉` levels `R ≤ s < R + m`
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ : ∃ m : ℕ, 1 ≤ m ∧ R ≤ 2 * m ∧ R + m < 2 * R ∧ R ≤ 3 * (2 * R - (R + m)) :=
    ⟨R - R / 2, by omega, by omega, by omega, by omega⟩
  have hS0 : 0 ≤ ∑ z ∈ latBall x (2 * R), u z ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
  have hringE : ∀ t, R ≤ t → t < R + m → 0 ≤ ringEnergy w u x t := by
    intro t ht1 ht2
    refine ringEnergy_nonneg u fun i _ => hw0 _ ?_ _
    rw [add_sub_cancel_left, latNorm_latRingPt (show 1 ≤ t by omega)]
    omega
  -- the first part of the selected quantity: `Σ_t (Σ_{S(x, t)} u²)/(6t) ≤ Σ_{D(x, 2R)} u² / (6R)`
  have hA : ∑ t ∈ Finset.Ico R (R + m), (∑ i ∈ Finset.range (6 * t), u (x + latRingPt t i) ^ 2) / (6 * t) ≤
      (∑ z ∈ latBall x (2 * R), u z ^ 2) / (6 * R) := by
    calc ∑ t ∈ Finset.Ico R (R + m), (∑ i ∈ Finset.range (6 * t), u (x + latRingPt t i) ^ 2) / (6 * t)
        ≤ ∑ t ∈ Finset.Ico R (R + m), (∑ i ∈ Finset.range (6 * t), u (x + latRingPt t i) ^ 2) / (6 * R) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [Finset.mem_Ico] at ht
          refine div_le_div_of_nonneg_left (Finset.sum_nonneg fun i _ => sq_nonneg _) (mul_pos (by norm_num) hR0) ?_
          exact_mod_cast (by omega : 6 * R ≤ 6 * t)
      _ = (∑ t ∈ Finset.Ico R (R + m), ∑ i ∈ Finset.range (6 * t), u (x + latRingPt t i) ^ 2) / (6 * R) :=
          (Finset.sum_div _ _ _).symm
      _ ≤ (∑ z ∈ latBall x (2 * R), u z ^ 2) / (6 * R) :=
          div_le_div_of_nonneg_right (sum_ring_le_sum_latBall (fun z => u z ^ 2) (fun z => sq_nonneg _) x
            (by omega) (by omega)) (by positivity)
  -- the second part: `Σ_t (6t/λ) E_ring(t) ≤ (12R/λ) E_x(R + m) ≤ (12R/λ) · 216Λ R^{−2} Σ_{D(x, 2R)} u²`
  have hB : ∑ t ∈ Finset.Ico R (R + m), 6 * (t : ℝ) / lam * ringEnergy w u x t ≤
      12 * R / lam * (216 * Λ / (R : ℝ) ^ 2 * ∑ z ∈ latBall x (2 * R), u z ^ 2) := by
    have hsum := sum_ringEnergy_add_le u (x := x) (ρ := R - 1) (a := R) (b := R + m) (ρ'' := R + m) (by omega)
      (by omega) (by omega) fun y hy j => hw0 y (by omega) j
    have hE0 := discEnergy_nonneg u (x := x) (ρ := R - 1) fun y hy j => hw0 y (by omega) j
    have hC := discEnergy_le (x := x) (ρ := R + m) (ρ' := 2 * R) hm3 hsymm
      (fun y hy j => ⟨hw0 y hy.le j, (hw y hy.le j).2⟩) (fun y hy => hu y hy) 0
    have hgap : (R : ℝ) / 3 ≤ ((2 * R : ℕ) : ℝ) - ((R + m : ℕ) : ℝ) := by
      have e : ((2 * R - (R + m) : ℕ) : ℝ) = ((2 * R : ℕ) : ℝ) - ((R + m : ℕ) : ℝ) := Nat.cast_sub hm3.le
      rw [← e]
      have h3 : (R : ℝ) ≤ 3 * ((2 * R - (R + m) : ℕ) : ℝ) := by exact_mod_cast hm4
      linarith
    have hpos : (0 : ℝ) < (R : ℝ) / 3 := by positivity
    have hlayer : ∑ z ∈ latLayer x (R + m) (2 * R), (u z - 0) ^ 2 ≤ ∑ z ∈ latBall x (2 * R), u z ^ 2 := by
      simp only [sub_zero]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ => sq_nonneg _
    have hC' : discEnergy w u x (R + m) ≤ 216 * Λ / (R : ℝ) ^ 2 * ∑ z ∈ latBall x (2 * R), u z ^ 2 := by
      calc discEnergy w u x (R + m)
          ≤ 24 * Λ / (((2 * R : ℕ) : ℝ) - ((R + m : ℕ) : ℝ)) ^ 2 * ∑ z ∈ latBall x (2 * R), u z ^ 2 :=
            hC.trans (mul_le_mul_of_nonneg_left hlayer (div_nonneg (by linarith) (sq_nonneg _)))
        _ ≤ 24 * Λ / ((R : ℝ) / 3) ^ 2 * ∑ z ∈ latBall x (2 * R), u z ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ hS0
            exact div_le_div_of_nonneg_left (by linarith) (by positivity) (sq_le_sq' (by linarith) hgap)
        _ = 216 * Λ / (R : ℝ) ^ 2 * ∑ z ∈ latBall x (2 * R), u z ^ 2 := by field_simp; ring
    have h12 : (0 : ℝ) ≤ 12 * R / lam := div_nonneg (by positivity) hlam.le
    calc ∑ t ∈ Finset.Ico R (R + m), 6 * (t : ℝ) / lam * ringEnergy w u x t
        ≤ ∑ t ∈ Finset.Ico R (R + m), 12 * R / lam * ringEnergy w u x t := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [Finset.mem_Ico] at ht
          refine mul_le_mul_of_nonneg_right ?_ (hringE t ht.1 ht.2)
          refine div_le_div_of_nonneg_right ?_ hlam.le
          exact_mod_cast (by omega : 6 * t ≤ 12 * R)
      _ = 12 * R / lam * ∑ t ∈ Finset.Ico R (R + m), ringEnergy w u x t := (Finset.mul_sum _ _ _).symm
      _ ≤ 12 * R / lam * discEnergy w u x (R + m) := mul_le_mul_of_nonneg_left (by linarith) h12
      _ ≤ 12 * R / lam * (216 * Λ / (R : ℝ) ^ 2 * ∑ z ∈ latBall x (2 * R), u z ^ 2) :=
          mul_le_mul_of_nonneg_left hC' h12
  -- the selected level `s`, where `g(s) = (Σ_{S(x, s)} u²)/(6s) + (6s/λ) E_ring(s)` is least
  let g : ℕ → ℝ := fun s => (∑ i ∈ Finset.range (6 * s), u (x + latRingPt s i) ^ 2) / (6 * s) +
    6 * s / lam * ringEnergy w u x s
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image (Finset.Ico R (R + m)) g
    ⟨R, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
  have hcard : (m : ℝ) * g s ≤
      ∑ t ∈ Finset.Ico R (R + m), (∑ i ∈ Finset.range (6 * t), u (x + latRingPt t i) ^ 2) / (6 * t) +
        ∑ t ∈ Finset.Ico R (R + m), 6 * (t : ℝ) / lam * ringEnergy w u x t := by
    have h := Finset.card_nsmul_le_sum (Finset.Ico R (R + m)) g (g s) hmin
    rw [Nat.card_Ico, nsmul_eq_mul, show R + m - R = m by omega] at h
    rw [← Finset.sum_add_distrib]
    exact h
  rw [Finset.mem_Ico] at hs
  have hs1 : 1 ≤ s := by omega
  have hs6 : (0 : ℝ) < 6 * s := by
    have : (0 : ℝ) < s := by exact_mod_cast hs1
    positivity
  have hEs0 : 0 ≤ ringEnergy w u x s := hringE s hs.1 hs.2
  have hT1 : 0 ≤ (∑ i ∈ Finset.range (6 * s), u (x + latRingPt s i) ^ 2) / (6 * s) :=
    div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hs6.le
  have hT2 : 0 ≤ 6 * (s : ℝ) / lam * ringEnergy w u x s := mul_nonneg (div_nonneg hs6.le hlam.le) hEs0
  have hgs0 : 0 ≤ g s := add_nonneg hT1 hT2
  have hgs : g s ≤ (1 / 3 + 5184 * (Λ / lam)) / (R : ℝ) ^ 2 * ∑ z ∈ latBall x (2 * R), u z ^ 2 := by
    have hmR : (R : ℝ) ≤ 2 * m := by exact_mod_cast hm2
    have h1 : (R : ℝ) * g s ≤ 2 * ((m : ℝ) * g s) := by nlinarith
    have h2 := hcard.trans (add_le_add hA hB)
    rw [show (1 / 3 + 5184 * (Λ / lam)) / (R : ℝ) ^ 2 * ∑ z ∈ latBall x (2 * R), u z ^ 2 =
      2 * ((∑ z ∈ latBall x (2 * R), u z ^ 2) / (6 * R) +
        12 * R / lam * (216 * Λ / (R : ℝ) ^ 2 * ∑ z ∈ latBall x (2 * R), u z ^ 2)) / R by field_simp; ring,
      le_div_iff₀ hR0]
    linarith
  -- on the selected ring: a point `y₀` with `u(y₀)²` at most the ring's mean of `u²`
  have hne : (Finset.range (6 * s)).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image (Finset.range (6 * s)) (fun i => u (x + latRingPt s i) ^ 2) hne
  have hmean : ((6 * s : ℕ) : ℝ) * u (x + latRingPt s i0) ^ 2 ≤
      ∑ i ∈ Finset.range (6 * s), u (x + latRingPt s i) ^ 2 := by
    have h := Finset.card_nsmul_le_sum (Finset.range (6 * s)) (fun i => u (x + latRingPt s i) ^ 2)
      (u (x + latRingPt s i0) ^ 2) hi0
    rwa [Finset.card_range, nsmul_eq_mul] at h
  push_cast at hmean
  have hy0 : u (x + latRingPt s i0) ^ 2 ≤ g s := by
    have h : u (x + latRingPt s i0) ^ 2 ≤ (∑ i ∈ Finset.range (6 * s), u (x + latRingPt s i) ^ 2) / (6 * s) := by
      rw [le_div_iff₀ hs6]
      linarith
    show _ ≤ (∑ i ∈ Finset.range (6 * s), u (x + latRingPt s i) ^ 2) / (6 * s) + 6 * s / lam * ringEnergy w u x s
    linarith
  -- (M) and (R) on the selected ring
  have hring : ∀ i < 6 * s, lam ≤ w (x + latRingPt s i) (ringDir s i) := by
    intro i _
    refine (hw _ ?_ _).1
    rw [add_sub_cancel_left, latNorm_latRingPt hs1]
    omega
  have h2 := sq_sub_le_ringEnergy_disc hs1 hlam (fun z hz j => hlam.trans_le (hw z (by omega) j).1)
    (fun z hz => hu z (by omega)) hring (z := y) (z' := x + latRingPt s i0) (by omega)
    (le_of_eq (by rw [add_sub_cancel_left, latNorm_latRingPt hs1]))
  have h3 : 6 * (s : ℝ) / lam * ringEnergy w u x s ≤ g s := by
    show _ ≤ (∑ i ∈ Finset.range (6 * s), u (x + latRingPt s i) ^ 2) / (6 * s) + 6 * s / lam * ringEnergy w u x s
    linarith
  -- `u(y)² ≤ 2 (u y − u y₀)² + 2 u(y₀)² ≤ 4 g(s)`
  calc u y ^ 2 ≤ 2 * (u y - u (x + latRingPt s i0)) ^ 2 + 2 * u (x + latRingPt s i0) ^ 2 := by
        nlinarith [sq_nonneg (u y - 2 * u (x + latRingPt s i0))]
    _ ≤ 4 * g s := by linarith
    _ ≤ 4 * ((1 / 3 + 5184 * (Λ / lam)) / (R : ℝ) ^ 2 * ∑ z ∈ latBall x (2 * R), u z ^ 2) := by linarith
    _ = (4 / 3 + 20736 * (Λ / lam)) / (R : ℝ) ^ 2 * ∑ z ∈ latBall x (2 * R), u z ^ 2 := by ring

/-- (18) with the square root: `|u(y)| ≤ C₁₈ (R^{−2} Σ_{D(x, 2R)} u²)^{1/2}`, `C₁₈² = 4/3 + 20736κ`. -/
theorem abs_le_meanValue {w : ℤ × ℤ → Fin 6 → ℝ} {u : ℤ × ℤ → ℝ} {x : ℤ × ℤ} {R : ℕ} (hR : 2 ≤ R) {lam Λ : ℝ}
    (hlam : 0 < lam) (hsymm : ∀ y j, w (y + ustep j) (j + 3) = w y j)
    (hw : ∀ y, latNorm (y - x) ≤ 2 * R → ∀ j, lam ≤ w y j ∧ w y j ≤ Λ)
    (hu : ∀ y, latNorm (y - x) < 2 * R → latLap w u y = 0) {y : ℤ × ℤ} (hy : latNorm (y - x) ≤ R) :
    |u y| ≤ Real.sqrt ((4 / 3 + 20736 * (Λ / lam)) / (R : ℝ) ^ 2 * ∑ z ∈ latBall x (2 * R), u z ^ 2) :=
  Real.abs_le_sqrt (sq_le_meanValue hR hlam hsymm hw hu hy)

end

end FixedSep.LatHolder
