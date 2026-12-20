import FixedSep.LongCyl
import FixedSep.ConeCover

/-!
# The vertex count (2): at most `380 (D + 1)²` vertices within flat distance `D` of a cone point (B3)

For a prime 6-net with `FlatConeSeparated N s`, `s ≥ 16` and `5 ≤ N.V`: `card_le_dist_cone`. The informal proof is
`notes/b3-cylinder/far-count.md`. A vertex `x` at flat distance `d < 3` from a nearest cone point `o` is a label
`devLabel N o k c` of `o`'s cone chart with `c ∈ ℕ²` and `‖c‖ = d`, at most `60 (D + 1)²` of them. For `d ≥ 3`, `x`'s
own lattice chart reaches within 2 of `o`, and one change of chart, at a vertex near `o`, to `o`'s half-plane chart
puts `x` at a lattice point `v` with `‖v‖ = d`; the key `(o, k, v)` is one-to-one by `deck_eq₂`, which is local, so
`x`'s chart need not be. At most `320 (D + 1)²` of those.
-/

set_option autoImplicit false

namespace FixedSep.VertexCount

noncomputable section

open FixedSep Net Complex Fin.NatCast Seam LatChart LatDev LatBand ConeChart DiscBound Deck Sweep
  NetDiscs LongCyl ConeLab
open scoped Real ENNReal unitInterval

variable {N : Net}

/-! ## Tools: a point between, the corner lemma, two charts with one star, lattice boxes, hexagon agreement -/

/-- **A point between** (N1): if `edist p q` is finite, every value `a ≤ edist p q` is the distance from `p` of a
point `r` with `edist r q = edist p q - a`; `r` lies on a shortest path. -/
theorem exists_edist_between {p q : N.FlatPt} (hfin : edist p q ≠ ⊤) {a : ℝ≥0∞} (ha : a ≤ edist p q) :
    ∃ r : N.FlatPt, edist p r = a ∧ edist r q = edist p q - a := by
  obtain ⟨γ, hγ⟩ := exists_shortest_path hfin
  have hc : Continuous fun τ : I => edist p (γ τ) := continuous_const.edist γ.continuous
  obtain ⟨τ, hτ⟩ : a ∈ Set.range fun τ : I => edist p (γ τ) := by
    refine intermediate_value_univ 0 1 hc ⟨?_, ?_⟩
    · simp
    · simpa using ha
  simp only at hτ
  refine ⟨γ τ, hτ, le_antisymm ?_ ?_⟩
  · have hadd := eVariationOn.Icc_add_Icc (⇑γ) (s := Set.univ) (unitInterval.nonneg' (t := τ))
      (unitInterval.le_one' (t := τ)) (Set.mem_univ τ)
    rw [univ_inter_Icc_unitInterval] at hadd
    change _ = pathLength γ at hadd
    rw [hγ] at hadd
    have h0 : edist p (γ τ) ≤ eVariationOn (⇑γ) (Set.univ ∩ Set.Icc 0 τ) := by
      have := eVariationOn.edist_le (⇑γ) (s := Set.univ ∩ Set.Icc 0 τ) (x := 0) (y := τ)
        ⟨Set.mem_univ _, le_rfl, unitInterval.nonneg'⟩ ⟨Set.mem_univ _, unitInterval.nonneg', le_rfl⟩
      simpa using this
    have h1 : edist (γ τ) q ≤ eVariationOn (⇑γ) (Set.univ ∩ Set.Icc τ 1) := by
      have := eVariationOn.edist_le (⇑γ) (s := Set.univ ∩ Set.Icc τ 1) (x := τ) (y := 1)
        ⟨Set.mem_univ _, le_rfl, unitInterval.le_one'⟩ ⟨Set.mem_univ _, unitInterval.le_one', le_rfl⟩
      simpa using this
    have hV0 : eVariationOn (⇑γ) (Set.univ ∩ Set.Icc 0 τ) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (hadd ▸ le_self_add)
    have hV1 : eVariationOn (⇑γ) (Set.univ ∩ Set.Icc τ 1) = edist p q - eVariationOn (⇑γ) (Set.univ ∩ Set.Icc 0 τ) :=
      ENNReal.eq_sub_of_add_eq hV0 (by rw [add_comm]; exact hadd)
    calc edist (γ τ) q ≤ _ := h1
      _ = _ := hV1
      _ ≤ edist p q - a := tsub_le_tsub_left (hτ ▸ h0) _
  · rw [tsub_le_iff_left, ← hτ]
    exact edist_triangle _ _ _

/-- **The corner lemma** (N3): a point of a chart's region that the chart sends to the vertex point of `x` is a
lattice corner labelled `x`. -/
theorem exists_corner_of_latChart_eq_vtxPt (hN : N.ClosedOriented) {φ : ℤ × ℤ → Fin N.V} {𝓡 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) {w : ℂ} (hw : w ∈ latReg 𝓡) {x : Fin N.V}
    (he : latChart hN φ w = N.vtxPt hN x) : ∃ a ∈ latVerts 𝓡, φ a = x ∧ latZ a = w := by
  have hpt := latChart_pt hN φ (latDev_mem_surface hN hφ hw)
  obtain ⟨F, hF, l, hl, hs, rfl⟩ := hw
  have e := congrArg (fun p : N.FlatPt => p.pt x) he
  have hv : (N.vtxPt hN x).pt x = (√2)⁻¹ := by
    change N.vtx x x = (√2)⁻¹
    simp [vtx]
  simp only [hpt, hv] at e
  rw [latDev_eq_weights φ (hφ F hF).1 hl hs, sum_vtx_apply φ (corner F) l x] at e
  have h2 : (√2 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hsum : (∑ i, if x = φ (corner F i) then l i else 0) = 1 :=
    mul_left_cancel₀ h2 (e.trans (mul_one _).symm)
  obtain ⟨n01, n12, n20⟩ := ne_of_mem_linkArcs hN (hφ F hF).2
  have l0 := hl 0
  have l1 := hl 1
  have l2 := hl 2
  simp only [Fin.sum_univ_three, corner_zero, corner_one, corner_two] at hsum hs ⊢
  by_cases h0 : x = φ F.1
  · have h1 : ¬x = φ F.2.1 := fun h => n01 (h0 ▸ h)
    have h2' : ¬x = φ F.2.2 := fun h => n20 (h ▸ h0)
    rw [if_pos h0, if_neg h1, if_neg h2'] at hsum
    refine ⟨F.1, ⟨F, hF, 0, rfl⟩, h0.symm, ?_⟩
    have e1 : l 1 = 0 := by linarith
    have e2 : l 2 = 0 := by linarith
    rw [e1, e2, show l 0 = 1 by linarith]
    simp
  by_cases h1 : x = φ F.2.1
  · have h2' : ¬x = φ F.2.2 := fun h => n12 (h1 ▸ h)
    rw [if_neg h0, if_pos h1, if_neg h2'] at hsum
    refine ⟨F.2.1, ⟨F, hF, 1, rfl⟩, h1.symm, ?_⟩
    have e0 : l 0 = 0 := by linarith
    have e2 : l 2 = 0 := by linarith
    rw [e0, e2, show l 1 = 1 by linarith]
    simp
  by_cases h2' : x = φ F.2.2
  · rw [if_neg h0, if_neg h1, if_pos h2'] at hsum
    refine ⟨F.2.2, ⟨F, hF, 2, rfl⟩, h2'.symm, ?_⟩
    have e0 : l 0 = 0 := by linarith
    have e1 : l 1 = 0 := by linarith
    rw [e0, e1, show l 2 = 1 by linarith]
    simp
  rw [if_neg h0, if_neg h1, if_neg h2'] at hsum
  norm_num at hsum

/-- **Equality in the triangle inequality** (N2): if `‖b‖ = ‖a‖ + ‖b - a‖`, then `a` lies on the segment from `0`
to `b`: `‖b‖ • a = ‖a‖ • b`. -/
theorem norm_smul_eq_of_norm_eq_add {a b : ℂ} (h : ‖b‖ = ‖a‖ + ‖b - a‖) : ‖b‖ • a = ‖a‖ • b := by
  have hr : SameRay ℝ a (b - a) := sameRay_iff_norm_add.mpr (by simpa using h)
  have hr2 : SameRay ℝ a b := by
    have := hr.add_right (SameRay.refl a)
    rwa [sub_add_cancel] at this
  exact hr2.norm_smul_eq.symm

/-- **Two charts at one label** (N4): two lattice charts that share an interior label of degree 6 have the same
star there, turned by some `k`. `exists_star_rot₂` with two charts. -/
theorem exists_star_rot_charts (h : N.IsTriSurface) {φ ψ : ℤ × ℤ → Fin N.V} {𝓡 𝓢 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) (hψ : IsLatChart N ψ 𝓢) {u u' : ℤ × ℤ} (hu : u ∈ latInt 𝓡)
    (hu' : u' ∈ latInt 𝓢) (hd : N.deg (φ u) = 6) (e : ψ u' = φ u) :
    ∃ k : Fin 6, ∀ i : Fin 6, ψ (u' + ustep (i + k)) = φ (u + ustep i) := by
  obtain ⟨k₁, -, hk₁⟩ := exists_lv_eq h.1 hφ hu (h.2.1 _)
  obtain ⟨k₂, -, hk₂⟩ := exists_lv_eq h.1 hψ hu' (h.2.1 _)
  rw [e] at hk₂
  have hL := h.2.1 (φ u)
  refine ⟨((k₁ + 5 * k₂ : ℕ) : Fin 6), fun i => ?_⟩
  have b1 := hk₁ i.val
  have b2 := hk₂ (i + ((k₁ + 5 * k₂ : ℕ) : Fin 6)).val
  rw [Fin.cast_val_eq_self] at b1 b2
  rw [← b1, ← b2, lv_eq_lv_iff h.1 hL, hd, Fin.val_add, Fin.val_natCast]
  omega

/-- A lattice point of norm at most `D` has both coordinates at most `2D/√3` in absolute value (N7). -/
theorem abs_le_of_norm_latZ_le {v : ℤ × ℤ} {D : ℝ} (h : ‖latZ v‖ ≤ D) :
    |(v.1 : ℝ)| ≤ 2 * D / √3 ∧ |(v.2 : ℝ)| ≤ 2 * D / √3 := by
  have hq := sq_norm_add_mul_ω (v.1 : ℝ) (v.2 : ℝ)
  rw [← latZ_eq] at hq
  have hD : 0 ≤ D := (norm_nonneg _).trans h
  have h2 : ‖latZ v‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h3 : (0 : ℝ) < √3 := by positivity
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb : (2 * D / √3) ^ 2 = 4 * D ^ 2 / 3 := by rw [div_pow, hs]; ring
  have hb0 : 0 ≤ 2 * D / √3 := by positivity
  constructor
  · refine abs_le_of_sq_le_sq ?_ hb0
    rw [hb]
    nlinarith [sq_nonneg ((v.1 : ℝ) + 2 * v.2)]
  · refine abs_le_of_sq_le_sq ?_ hb0
    rw [hb]
    nlinarith [sq_nonneg (2 * (v.1 : ℝ) + v.2)]

/-- The lattice points of norm at most `D` lie in the box `[-P, P]²`, `P = ⌊2D/√3⌋₊` (N7). -/
theorem mem_box_of_norm_latZ_le {v : ℤ × ℤ} {D : ℝ} (h : ‖latZ v‖ ≤ D) :
    v ∈ Finset.Icc (-(⌊2 * D / √3⌋₊ : ℤ)) ⌊2 * D / √3⌋₊ ×ˢ Finset.Icc (-(⌊2 * D / √3⌋₊ : ℤ)) ⌊2 * D / √3⌋₊ := by
  obtain ⟨h1, h2⟩ := abs_le_of_norm_latZ_le h
  have hD : 0 ≤ 2 * D / √3 := by
    have := (norm_nonneg _).trans h
    positivity
  have key : ∀ n : ℤ, |(n : ℝ)| ≤ 2 * D / √3 → -(⌊2 * D / √3⌋₊ : ℤ) ≤ n ∧ n ≤ ⌊2 * D / √3⌋₊ := by
    intro n hn
    have hn' : n.natAbs ≤ ⌊2 * D / √3⌋₊ := by
      rw [Nat.le_floor_iff hD]
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact hn
    omega
  simp only [Finset.mem_product, Finset.mem_Icc]
  exact ⟨key _ h1, key _ h2⟩

/-- `(2 ⌊2D/√3⌋₊ + 1)² ≤ (16/3)(D + 1)²` for `D ≥ 0` (N7). -/
theorem box_card_le {D : ℝ} (hD : 0 ≤ D) :
    ((2 * ⌊2 * D / √3⌋₊ + 1 : ℕ) : ℝ) ^ 2 ≤ 16 / 3 * (D + 1) ^ 2 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hfl : (⌊2 * D / √3⌋₊ : ℝ) ≤ 2 * D / √3 := Nat.floor_le (by positivity)
  have hle : ((2 * ⌊2 * D / √3⌋₊ + 1 : ℕ) : ℝ) ≤ 4 / √3 * (D + 1) := by
    push_cast
    have h4 : 1 ≤ 4 / √3 := by
      rw [le_div_iff₀ h3]
      nlinarith [Real.sqrt_nonneg 3]
    have : 2 * (2 * D / √3) = 4 / √3 * D := by ring
    nlinarith
  calc ((2 * ⌊2 * D / √3⌋₊ + 1 : ℕ) : ℝ) ^ 2 ≤ (4 / √3 * (D + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle 2
    _ = 16 / 3 * (D + 1) ^ 2 := by rw [mul_pow, div_pow, hs]; ring

/-- **Hexagon agreement** (N5): two lattice charts with the same star at interior labels `u`, `u'`, turned by `k`,
agree on the disc of radius `√3/2` about `u`, through the motion `ξ ↦ latZ u' + ω^k (ξ - latZ u)`. -/
theorem latChart_eq_of_star (hN : N.ClosedOriented) {φ ψ : ℤ × ℤ → Fin N.V} {𝓡 𝓢 : Set LatFace}
    (hφ : IsLatChart N φ 𝓡) (hψ : IsLatChart N ψ 𝓢) {u u' : ℤ × ℤ} (hu : u ∈ latInt 𝓡)
    (hu' : u' ∈ latInt 𝓢) (e0 : ψ u' = φ u) {k : Fin 6}
    (hstar : ∀ i : Fin 6, ψ (u' + ustep (i + k)) = φ (u + ustep i)) {ξ : ℂ} (hξ : ‖ξ - latZ u‖ < √3 / 2) :
    latChart hN φ ξ = latChart hN ψ (latZ u' + ω ^ (k : ℕ) * (ξ - latZ u)) := by
  obtain ⟨j, u₀, h1, h2, rfl⟩ := exists_sector u ξ
  have hn : ‖latZ u + ω ^ (j : ℕ) * u₀ - latZ u‖ = ‖u₀‖ := by
    rw [add_sub_cancel_left, norm_mul, norm_ω_pow, one_mul]
  have hT : u₀ ∈ stdTri := mem_stdTri_of_norm_lt h1 h2 (by rw [← hn]; exact hξ)
  have hG : latZ u' + ω ^ (k : ℕ) * (latZ u + ω ^ (j : ℕ) * u₀ - latZ u) =
      latZ u' + ω ^ ((j + k : Fin 6) : ℕ) * u₀ := by
    rw [add_sub_cancel_left, ← mul_assoc, ← pow_add, Fin.val_add, ω_pow_mod, add_comm (k : ℕ)]
  have hR : latZ u + ω ^ (j : ℕ) * u₀ ∈ latReg 𝓡 :=
    latDom_subset_latReg 𝓡 (Set.mem_iUnion₂.2 ⟨u, hu, by rw [Metric.mem_ball, dist_eq_norm]; exact hξ⟩)
  have hS : latZ u' + ω ^ ((j + k : Fin 6) : ℕ) * u₀ ∈ latReg 𝓢 := by
    refine latDom_subset_latReg 𝓢 (Set.mem_iUnion₂.2 ⟨u', hu', ?_⟩)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_ω_pow, one_mul, ← hn]
    exact hξ
  have hd : latDev φ (latZ u + ω ^ (j : ℕ) * u₀) = latDev ψ (latZ u' + ω ^ ((j + k : Fin 6) : ℕ) * u₀) := by
    rw [latDev_sector_faceMap φ u j hT, latDev_sector_faceMap ψ u' (j + k) hT, e0, hstar j,
      show j + k + 1 = j + 1 + k by abel, hstar (j + 1)]
  rw [hG]
  apply FlatPt.ext
  rw [latChart_pt hN φ (latDev_mem_surface hN hφ hR), latChart_pt hN ψ (latDev_mem_surface hN hψ hS), hd]

/-! ## The cone point's half-plane chart (N6) -/

/-- **`o`'s half-plane chart** (N6): a point `ξ` with `Im ξ > 0` is `coneCen o k ζ` for a `ζ` in
`coneChart_eq_cen`'s window. So the half-plane chart `latChart (devLabel o (k + deg o - 1))` sends `ξ` to
`coneChart o ζ`, and `‖ζ‖^{deg o/6} = ‖ξ‖`. -/
theorem exists_coneChart_eq_half (h : N.IsTriSurface) (o : Fin N.V) (k : ℕ) {ξ : ℂ} (hξ : 0 < ξ.im) :
    ∃ ζ : ℂ, coneCen N o k ζ = ξ ∧
      coneChart N h.1 o ζ = latChart h.1 (devLabel N o (k + N.deg o - 1)) ξ ∧
      ‖ζ‖ ^ ((N.deg o : ℝ) / 6) = ‖ξ‖ := by
  obtain ⟨ζ, e, h1, h2⟩ := exists_coneCen_eq (h.2.2 o) k hξ
  exact ⟨ζ, e, by rw [coneChart_eq_cen h k h1 h2, e], by rw [← e, norm_coneCen]⟩

/-- `‖ζ‖^{deg o/6} < R` puts `ζ` in the ball of radius `R^{coneExp o}`. -/
theorem mem_ball_coneExp (h : N.IsTriSurface) (o : Fin N.V) {R : ℝ} {ζ : ℂ}
    (hζ : ‖ζ‖ ^ ((N.deg o : ℝ) / 6) < R) : ζ ∈ Metric.ball (0 : ℂ) (R ^ N.coneExp o) := by
  rw [mem_ball_zero_iff, ← rpow_rpow_coneExp h.1 (h.2.1 o) (norm_nonneg ζ)]
  exact Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hζ (coneExp_pos h.1 (h.2.1 o))

/-- **N6 (a)**: with `hemb` at `R`, the half-plane chart is one-to-one on `{Im ξ > 0, ‖ξ‖ < R}`. -/
theorem injOn_half (h : N.IsTriSurface) {o : Fin N.V} {R : ℝ}
    (hemb : Set.InjOn (coneChart N h.1 o) (Metric.ball 0 (R ^ N.coneExp o))) (k : ℕ) :
    Set.InjOn (latChart h.1 (devLabel N o (k + N.deg o - 1))) {ξ : ℂ | 0 < ξ.im ∧ ‖ξ‖ < R} := by
  rintro ξ₁ ⟨hi1, hn1⟩ ξ₂ ⟨hi2, hn2⟩ he
  obtain ⟨ζ₁, e1, c1, n1⟩ := exists_coneChart_eq_half h o k hi1
  obtain ⟨ζ₂, e2, c2, n2⟩ := exists_coneChart_eq_half h o k hi2
  have := hemb (mem_ball_coneExp h o (n1.trans_lt hn1)) (mem_ball_coneExp h o (n2.trans_lt hn2))
    (c1.trans (he.trans c2.symm))
  rw [← e1, ← e2, this]

/-- **N6 (b)**: with `hcone` and `hemb` at `R`, the half-plane chart measures the distance from `o` on
`{Im ξ > 0, ‖ξ‖ + 1 + √3/3 < R}`. -/
theorem edist_vtxPt_half (h : N.IsTriSurface) {o : Fin N.V} {R : ℝ}
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : Set.InjOn (coneChart N h.1 o) (Metric.ball 0 (R ^ N.coneExp o))) (k : ℕ) {ξ : ℂ}
    (hi : 0 < ξ.im) (hξ : ‖ξ‖ + 1 + √3 / 3 < R) :
    edist (N.vtxPt h.1 o) (latChart h.1 (devLabel N o (k + N.deg o - 1)) ξ) = ENNReal.ofReal ‖ξ‖ := by
  obtain ⟨ζ, -, c, n⟩ := exists_coneChart_eq_half h o k hi
  rw [← c, edist_vtxPt_coneChart h hcone hemb (by rw [n]; exact hξ), n]

/-! ## The far key is one-to-one (§3) -/

/-- **The far key is one-to-one** (§3): two vertices at flat distance at least `d` from every cone point, whose
charts' stars at `u₁`, `u₂` (`‖u_i‖ + 1 ≤ d`) match one star `ψ` at `u₀` (turned by `j₁`, `j₂`), with
`u₀ - rotZ j₁ u₁ = u₀ - rotZ j₂ u₂`, are equal. By `deck_eq₂`, which is local. -/
theorem eq_of_far_key (hP : N.IsPrimeSixNet) {x₁ x₂ : Fin N.V} {d : ℝ}
    (hd₁ : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal d ≤ edist (N.vtxPt hP.1 x₁) (N.vtxPt hP.1 c))
    (hd₂ : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal d ≤ edist (N.vtxPt hP.1 x₂) (N.vtxPt hP.1 c))
    {ψ : ℤ × ℤ → Fin N.V} {u₀ u₁ u₂ : ℤ × ℤ} {j₁ j₂ : Fin 6}
    (hu₁ : ‖latZ u₁‖ + 1 ≤ d) (hu₂ : ‖latZ u₂‖ + 1 ≤ d)
    (e₁ : devLabel N x₁ 0 u₁ = ψ u₀) (e₂ : devLabel N x₂ 0 u₂ = ψ u₀)
    (s₁ : ∀ i, ψ (u₀ + ustep (i + j₁)) = devLabel N x₁ 0 (u₁ + ustep i))
    (s₂ : ∀ i, ψ (u₀ + ustep (i + j₂)) = devLabel N x₂ 0 (u₂ + ustep i))
    (hv : u₀ - rotZ j₁ u₁ = u₀ - rotZ j₂ u₂) : x₁ = x₂ := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hd0 : 0 < d := by linarith [norm_nonneg (latZ u₁)]
  have hc₁ := hcone_of_le_dist hP hd₁ le_rfl
  have hc₂ := hcone_of_le_dist hP hd₂ le_rfl
  have h6₁ : N.deg x₁ = 6 := hc₁ x₁ (by rw [edist_self]; exact ENNReal.ofReal_pos.2 hd0)
  have h6₂ : N.deg x₂ = 6 := hc₂ x₂ (by rw [edist_self]; exact ENNReal.ofReal_pos.2 hd0)
  have hφ₁ := isLatChart_meetFaces h h6₁ hc₁ (k₀ := 0)
  have hφ₂ := isLatChart_meetFaces h h6₂ hc₂ (k₀ := 0)
  have hrot : rotZ j₁ u₁ = rotZ j₂ u₂ := sub_right_injective hv
  have hu : u₂ = rotZ (j₁ - j₂) u₁ := by
    have e := congrArg (rotZ (-j₂)) hrot
    rw [rotZ_rotZ, rotZ_rotZ, add_neg_cancel, rotZ_zero_left, ← sub_eq_add_neg] at e
    exact e.symm
  have hzz : ∀ (j : Fin 6) (a b : ℕ), 0 - u₁ = secPt j a b → ∀ m ≤ a + b,
      u₁ + zz j a b m ∈ {v : ℤ × ℤ | ‖latZ v‖ < d} ∧
        u₂ + zz (j + (j₁ - j₂)) a b m ∈ {v : ℤ × ℤ | ‖latZ v‖ < d} := by
    intro j a b hab m hm
    rcases Nat.eq_zero_or_pos (a + b) with hab0 | hpos
    · have hm0 : m = 0 := by omega
      simp only [hm0, zz_zero, add_zero, Set.mem_setOf_eq]
      exact ⟨by linarith, by linarith⟩
    have h0 : secPt j a b + u₁ = 0 := by rw [← hab, zero_sub, neg_add_cancel]
    have h0' : secPt (j + (j₁ - j₂)) a b + u₂ = 0 := by
      rw [← rotZ_secPt, hu, ← rotZ_add, h0, rotZ_zero_right]
    have n0 : ‖latZ (0 : ℤ × ℤ)‖ + 1 ≤ d := by rw [latZ_zero, norm_zero]; linarith [norm_nonneg (latZ u₁)]
    have a1 := norm_zz_add_lt j hpos hm hu₁ (h0 ▸ n0)
    have a2 := norm_zz_add_lt (j + (j₁ - j₂)) hpos hm hu₂ (h0' ▸ n0)
    rw [add_comm] at a1 a2
    exact ⟨a1, a2⟩
  obtain ⟨key, -⟩ := deck_eq₂ h hφ₁ hφ₂ (G := {v : ℤ × ℤ | ‖latZ v‖ < d})
    (G' := {v : ℤ × ℤ | ‖latZ v‖ < d})
    (fun v hv => ⟨mem_latInt_meetFaces hv, deg_devLabel h h6₁ hc₁ v hv⟩)
    (fun v hv => mem_latInt_meetFaces hv) (u := u₁) (u' := u₂) (k := j₁ - j₂) (e₂.trans e₁.symm)
    (fun i => by rw [← s₂, show i + (j₁ - j₂) + j₂ = i + j₁ by abel, s₁]) hzz
  rw [hu, zero_sub, ← rotZ_add, add_neg_cancel, rotZ_zero_right, devLabel_zero, devLabel_zero] at key
  exact key.symm

/-! ## The far construction (§2) -/

/-- **Steps 1–2 of the far construction**: for a vertex `x` at flat distance `d ≥ 3` from a nearest cone point `o`,
points `q`, `q'` at flat distance `2`, `17/8` from `o` (on a shortest path) and their lifts `w`, `w'` into `x`'s
chart. The lifts lie on one ray from `0`: `‖w‖ = d - 2`, `‖w' - w‖ = 1/8`, `(d - 2) w' = (d - 17/8) w`. -/
theorem far_lift (hP : N.IsPrimeSixNet) {x o : Fin N.V} {d : ℝ} (hd3 : 3 ≤ d)
    (hxo : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) = ENNReal.ofReal d)
    (hd : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal d ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c)) :
    ∃ q q' : N.FlatPt, ∃ w w' : ℂ,
      edist (N.vtxPt hP.1 o) q = ENNReal.ofReal 2 ∧ edist (N.vtxPt hP.1 o) q' = ENNReal.ofReal (17 / 8) ∧
      latChart hP.1 (devLabel N x 0) w = q ∧ latChart hP.1 (devLabel N x 0) w' = q' ∧
      ‖w‖ = d - 2 ∧ ‖w' - w‖ = 1 / 8 ∧ ((d - 2 : ℝ) : ℂ) * w' = ((d - 17 / 8 : ℝ) : ℂ) * w := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hd0 : 0 < d := by linarith
  have hs3 := sqrt_three_lt_two
  have hcx := hcone_of_le_dist hP hd le_rfl
  have h6x : N.deg x = 6 := hcx x (by rw [edist_self]; exact ENNReal.ofReal_pos.2 hd0)
  have hφ := isLatChart_meetFaces h h6x hcx (k₀ := 0)
  have hgood : ∀ v : ℤ × ℤ, ‖latZ v‖ < d →
      v ∈ latInt (meetFaces d) ∧ devLabel N x 0 (v + ustep 3) ≠ devLabel N x 0 (v + ustep 0) :=
    fun v hv => ⟨mem_latInt_meetFaces hv,
      hop_of_deg_six h hφ (mem_latInt_meetFaces hv) (deg_devLabel h h6x hcx v hv)⟩
  have hE0 : latChart hP.1 (devLabel N x 0) 0 = N.vtxPt hP.1 x := by
    have e := latChart_latZ_vtxPt hP.1 (devLabel N x 0) 0
    rwa [latZ_zero, devLabel_zero] at e
  obtain ⟨r', hor', hr'x⟩ := exists_edist_between (p := N.vtxPt hP.1 o) (q := N.vtxPt hP.1 x)
    (by rw [hxo]; exact ENNReal.ofReal_ne_top) (a := ENNReal.ofReal (17 / 8))
    (by rw [hxo]; exact ENNReal.ofReal_le_ofReal (by linarith))
  rw [hxo, ← ENNReal.ofReal_sub d (show (0 : ℝ) ≤ 17 / 8 by norm_num)] at hr'x
  obtain ⟨q, hoq, hqr'⟩ := exists_edist_between (p := N.vtxPt hP.1 o) (q := r')
    (by rw [hor']; exact ENNReal.ofReal_ne_top) (a := ENNReal.ofReal 2)
    (by rw [hor']; exact ENNReal.ofReal_le_ofReal (by norm_num))
  rw [hor', ← ENNReal.ofReal_sub (17 / 8) (show (0 : ℝ) ≤ 2 by norm_num)] at hqr'
  have hxr' : edist (N.vtxPt hP.1 x) r' = ENNReal.ofReal (d - 17 / 8) := by rw [edist_comm]; exact hr'x
  have hxq : edist (N.vtxPt hP.1 x) q = ENNReal.ofReal (d - 2) := by
    apply le_antisymm
    · calc edist (N.vtxPt hP.1 x) q ≤ edist (N.vtxPt hP.1 x) r' + edist r' q := edist_triangle _ _ _
        _ = ENNReal.ofReal (d - 17 / 8) + ENNReal.ofReal (17 / 8 - 2) := by rw [hxr', edist_comm, hqr']
        _ = ENNReal.ofReal (d - 2) := by
          rw [← ENNReal.ofReal_add (show (0 : ℝ) ≤ d - 17 / 8 by linarith)
            (show (0 : ℝ) ≤ 17 / 8 - 2 by norm_num)]
          congr 1
          ring
    · have e : ENNReal.ofReal d ≤ ENNReal.ofReal 2 + edist (N.vtxPt hP.1 x) q := by
        rw [← hxo, ← hoq, edist_comm (N.vtxPt hP.1 x) q]
        exact edist_triangle _ _ _
      rw [ENNReal.ofReal_sub d (show (0 : ℝ) ≤ 2 by norm_num)]
      exact tsub_le_iff_left.2 e
  -- the first lift, `x → r'`, from `0`
  obtain ⟨γ, hγ⟩ := exists_shortest_path (p := latChart hP.1 (devLabel N x 0) 0) (q := r')
    (by rw [hE0, hxr']; exact ENNReal.ofReal_ne_top)
  have hγl : (pathLength γ).toReal = d - 17 / 8 := by
    rw [hγ, hE0, hxr', ENNReal.toReal_ofReal (by linarith)]
  obtain ⟨w', hw'E, hw'n⟩ := exists_lift_path h hφ hgood γ
    (by rw [hγ, hE0, hxr']; exact ENNReal.ofReal_ne_top) (by rw [hγl, norm_zero]; linarith)
  rw [sub_zero, hγl] at hw'n
  -- the second lift, `r' → q`, from `w'`
  obtain ⟨γ₂, hγ₂⟩ := exists_shortest_path (p := latChart hP.1 (devLabel N x 0) w') (q := q)
    (by rw [hw'E, edist_comm, hqr']; exact ENNReal.ofReal_ne_top)
  have hγ₂l : (pathLength γ₂).toReal = 17 / 8 - 2 := by
    rw [hγ₂, hw'E, edist_comm, hqr', ENNReal.toReal_ofReal (by norm_num)]
  obtain ⟨w, hwE, hwn⟩ := exists_lift_path h hφ hgood γ₂
    (by rw [hγ₂, hw'E, edist_comm, hqr']; exact ENNReal.ofReal_ne_top) (by rw [hγ₂l]; linarith)
  rw [hγ₂l] at hwn
  -- the reverse bounds
  have hw'2 : d - 17 / 8 ≤ ‖w'‖ := by
    have e := edist_vtxPt_latChart_le h h6x hcx (k₀ := 0) (w := w') (by linarith)
    rw [hw'E, hxr'] at e
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 e
  have t1 := norm_sub_norm_le w w'
  have hw2 : d - 2 ≤ ‖w‖ := by
    have e := edist_vtxPt_latChart_le h h6x hcx (k₀ := 0) (w := w) (by linarith)
    rw [hwE, hxq] at e
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 e
  have hn : ‖w‖ = d - 2 := by linarith
  have hn' : ‖w'‖ = d - 17 / 8 := by linarith
  have hnd : ‖w - w'‖ = 1 / 8 := by linarith
  have key := norm_smul_eq_of_norm_eq_add (a := w') (b := w) (by rw [hn, hn', hnd]; ring)
  rw [hn, hn', Complex.real_smul, Complex.real_smul] at key
  exact ⟨q, r', w, w', hoq, hor', hwE, hw'E, hn, by rw [norm_sub_rev]; exact hnd, key⟩

/-- A lattice point within `√3/3` of `z`, a fixed choice (a convention of the count, for G1). -/
def nearestLat (z : ℂ) : ℤ × ℤ := Classical.choose (exists_latZ_near z)

theorem norm_sub_nearestLat (z : ℂ) : ‖z - latZ (nearestLat z)‖ ≤ √3 / 3 :=
  Classical.choose_spec (exists_latZ_near z)

theorem crdB_segPt (w w' : ℂ) (τ : ℝ) : crdB (segPt w w' τ) = (1 - τ) * crdB w + τ * crdB w' := by
  have e : segPt w w' τ = ((1 - τ : ℝ) : ℂ) * w + (τ : ℂ) * w' := by
    unfold segPt
    push_cast
    ring
  rw [e, crdB_add, crdB_ofReal_mul, crdB_ofReal_mul]

theorem im_latZ_ge {v : ℤ × ℤ} (hv : 1 ≤ v.2) : √3 / 2 ≤ (latZ v).im := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have e := crdB_latZ v
  unfold crdB at e
  rw [div_eq_iff h3.ne'] at e
  have : (1 : ℝ) ≤ v.2 := by exact_mod_cast hv
  nlinarith

theorem im_add_ge (a e : ℂ) : a.im - ‖e‖ ≤ (a + e).im := by
  rw [Complex.add_im]
  linarith [neg_abs_le e.im, abs_im_le_norm e]

/-- **Steps 3–8 of the far construction**: the far key `(o, k, v)` of a vertex `x` at flat distance `d ≥ 3` from a
nearest cone point `o` (`s ≥ 16`). `‖v‖ = d`, and `x`'s star at a lattice point `u` with `‖u‖ + 1 ≤ d` matches,
turned by `j`, the star of the half-plane chart `devLabel o (k + deg o - 1)` at `u₀ = nearestLat ((2/d) v)`, with
`v = u₀ - rotZ j u`. -/
theorem exists_far_key (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s) (hs : 16 ≤ s)
    {x o : Fin N.V} (ho : N.deg o ≠ 6) {d : ℝ} (hd3 : 3 ≤ d)
    (hxo : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) = ENNReal.ofReal d)
    (hd : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal d ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c)) :
    ∃ k < N.deg o, ∃ v : ℤ × ℤ, ‖latZ v‖ = d ∧ ∃ u : ℤ × ℤ, ∃ j : Fin 6, ‖latZ u‖ + 1 ≤ d ∧
      devLabel N x 0 u = devLabel N o (k + N.deg o - 1) (nearestLat (((2 / d : ℝ) : ℂ) * latZ v)) ∧
      (∀ i, devLabel N o (k + N.deg o - 1) (nearestLat (((2 / d : ℝ) : ℂ) * latZ v) + ustep (i + j)) =
        devLabel N x 0 (u + ustep i)) ∧
      v = nearestLat (((2 / d : ℝ) : ℂ) * latZ v) - rotZ j u := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hd0 : 0 < d := by linarith
  have hdne : d ≠ 0 := hd0.ne'
  have hs3 := sqrt_three_lt_two
  have h3pos : (0 : ℝ) < √3 := by positivity
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h53 : 5 / 3 ≤ √3 := by nlinarith
  have h158 : √3 < 15 / 8 := by nlinarith
  have h3o := h.2.2 o
  have hdeg : (0 : ℝ) < N.deg o := by exact_mod_cast (show 0 < N.deg o by omega)
  -- `x`'s chart, valid to radius `d`
  have hcx := hcone_of_le_dist hP hd le_rfl
  have h6x : N.deg x = 6 := hcx x (by rw [edist_self]; exact ENNReal.ofReal_pos.2 hd0)
  have hφ := isLatChart_meetFaces h h6x hcx (k₀ := 0)
  have hgood : ∀ v : ℤ × ℤ, ‖latZ v‖ < d →
      v ∈ latInt (meetFaces d) ∧ devLabel N x 0 (v + ustep 3) ≠ devLabel N x 0 (v + ustep 0) :=
    fun v hv => ⟨mem_latInt_meetFaces hv,
      hop_of_deg_six h hφ (mem_latInt_meetFaces hv) (deg_devLabel h h6x hcx v hv)⟩
  -- `o`'s hypotheses at `s`, and at radius `5`
  have hS := hconeM_of_flatSep hP hsep le_rfl
  have hcs := hS o ho
  have hrs := hretM_of_hconeM hP hS o ho
  have h10 : 2 * 5 / √3 ≤ 6 := by rw [div_le_iff₀ h3pos]; linarith
  obtain ⟨hc5, hemb5⟩ := cone_hyps_of_flatSep hP hsep ho (R := 5) (by norm_num) (by linarith)
  -- steps 1–2
  obtain ⟨q, q', w, w', hoq, hoq', hwE, hw'E, hwn, hww', hray⟩ := far_lift hP hd3 hxo hd
  -- step 3: `q` in `o`'s chart
  obtain ⟨ζ, hζq, hζn⟩ := exists_coneChart_eq h hcs hrs (r := 5 / 2) (by linarith) (q := q)
    (by rw [hoq]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))
  rw [hoq, ENNReal.toReal_ofReal (by norm_num)] at hζn
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [norm_zero, Real.zero_rpow (div_ne_zero hdeg.ne' (by norm_num))] at hζn
    norm_num at hζn
  obtain ⟨k, hk, hkζ⟩ := exists_chartSector h3o ζ
  obtain ⟨a1, a2⟩ := arg_cen_mem h3o hζ0 hkζ
  have e3 : 3 * π / N.deg o = 3 * (π / N.deg o) := by ring
  have hπ := div_pos Real.pi_pos hdeg
  have hHz := (coneChart_eq_cen h (o := o) k (ζ := ζ) (by rw [e3]; linarith)
    (by rw [e3]; linarith)).symm.trans hζq
  obtain ⟨z, hzdef⟩ : ∃ z, z = coneCen N o k ζ := ⟨_, rfl⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ, ψ = devLabel N o (k + N.deg o - 1) := ⟨_, rfl⟩
  rw [← hzdef, ← hψdef] at hHz
  have hzn : ‖z‖ = 2 := by rw [hzdef, norm_coneCen, hζn]
  have hzB : 2 ≤ crdB z := by
    have := norm_le_crdB_coneCen h3o hζ0 hkζ
    rw [← hzdef] at this
    linarith
  have hzim : √3 ≤ z.im := by
    unfold crdB at hzB
    rw [le_div_iff₀ h3pos] at hzB
    linarith
  -- step 4: the anchor `u₀` and its label `ψ u₀`, of degree 6
  obtain ⟨u₀, hu₀def⟩ : ∃ u₀, u₀ = nearestLat z := ⟨_, rfl⟩
  have hzu₀ : ‖z - latZ u₀‖ ≤ √3 / 3 := by rw [hu₀def]; exact norm_sub_nearestLat z
  have hrow : 1 ≤ u₀.2 := one_le_row_of_near (by linarith) hzu₀
  have hu₀n : ‖latZ u₀‖ ≤ 2 + √3 / 3 := by
    have := norm_sub_norm_le (latZ u₀) z
    rw [norm_sub_rev] at this
    linarith
  have hψ : IsLatChart N ψ (upFaces s) := by rw [hψdef]; exact isLatChart_up h hcs hrs _
  have hu₀int : u₀ ∈ latInt (upFaces s) := fun i =>
    upDiscFaces_subset_upFaces s (mem_latInt_upDisc hrow (by linarith) i)
  have hu₀0 : u₀ ≠ 0 := by
    rintro rfl
    simp at hrow
  have hy6 : N.deg (ψ u₀) = 6 := by
    rw [hψdef]
    exact deg_devLabel_cone h hcs hrs _ hu₀0 (by linarith)
  have hqy : edist q (N.vtxPt hP.1 (ψ u₀)) ≤ ENNReal.ofReal (√3 / 3) := by
    have hlip := edist_latChart_le hP.1 hψ (w := z) (w' := latZ u₀) (by
      intro F hF τ₁ τ₂ h1 h12 h2 hF1 _
      have hτ : τ₁ < 1 := by linarith
      have hB0 : (1 : ℝ) ≤ crdB (latZ u₀) := by rw [crdB_latZ]; exact_mod_cast hrow
      refine ⟨hF, corner_up_of_inLatFace hF hF1 ?_, _, hF1, ?_⟩
      · rw [crdB_segPt]
        nlinarith [mul_nonneg (sub_nonneg.2 hτ.le) (sub_nonneg.2 hzB), mul_nonneg h1 (sub_nonneg.2 hB0)]
      · exact norm_segPt_lt (by linarith) (by linarith) h1 hτ.le)
    rw [hHz, latChart_latZ_vtxPt, edist_dist, dist_eq_norm] at hlip
    exact hlip.trans (ENNReal.ofReal_le_ofReal hzu₀)
  -- lift a shortest path `q → ψ u₀` into `x`'s chart, from `w`; the corner lemma (N3)
  obtain ⟨γ₃, hγ₃⟩ := exists_shortest_path (p := latChart hP.1 (devLabel N x 0) w)
    (q := N.vtxPt hP.1 (ψ u₀)) (by rw [hwE]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hqy)
  have hγ₃l : (pathLength γ₃).toReal ≤ √3 / 3 := by
    rw [hγ₃, hwE]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hqy
  obtain ⟨wy, hwyE, hwyn⟩ := exists_lift_path h hφ hgood γ₃
    (by rw [hγ₃, hwE]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hqy) (by rw [hwn]; linarith)
  have hwyw : ‖wy - w‖ ≤ √3 / 3 := hwyn.trans hγ₃l
  have hwylt : ‖wy‖ < d := by
    have := norm_sub_norm_le wy w
    linarith
  obtain ⟨ε, hε, F, hF, hFr⟩ := exists_face_ray wy 1
  have hwyF : InLatFace F wy := by
    have := hFr 0 le_rfl hε.le
    rwa [Complex.ofReal_zero, zero_mul, add_zero] at this
  obtain ⟨u, -, hφu, hlu⟩ :=
    exists_corner_of_latChart_eq_vtxPt hP.1 hφ ⟨F, ⟨hF, wy, hwyF, hwylt⟩, hwyF⟩ hwyE
  -- step 5 (N4): the two stars of `ψ u₀`
  have huint : u ∈ latInt (meetFaces d) := mem_latInt_meetFaces (by rw [hlu]; exact hwylt)
  obtain ⟨j, hstar⟩ := exists_star_rot_charts h hφ hψ huint hu₀int (by rw [hφu]; exact hy6) hφu.symm
  -- step 6 (N5): `E ξ = H (G ξ)` near `latZ u`
  have hG : ∀ ξ : ℂ, ‖ξ - latZ u‖ < √3 / 2 →
      latChart hP.1 (devLabel N x 0) ξ = latChart hP.1 ψ (latZ u₀ + ω ^ (j : ℕ) * (ξ - latZ u)) :=
    fun ξ hξ => latChart_eq_of_star hP.1 hφ hψ huint hu₀int hφu.symm hstar hξ
  have hwu : ‖w - latZ u‖ ≤ √3 / 3 := by rw [hlu, norm_sub_rev]; exact hwyw
  have hw'u : ‖w' - latZ u‖ ≤ 1 / 8 + √3 / 3 := by
    have := norm_add_le (w' - w) (w - latZ u)
    rw [sub_add_sub_cancel] at this
    linarith
  -- step 7: `G w = z` (N6 (a)) and `‖G w'‖ = 17/8` (N6 (b))
  have hnω : ∀ e : ℂ, ‖ω ^ (j : ℕ) * e‖ = ‖e‖ := fun e => by rw [norm_mul, norm_ω_pow, one_mul]
  have hu₀im := im_latZ_ge hrow
  have hGw : latZ u₀ + ω ^ (j : ℕ) * (w - latZ u) = z := by
    have hinj := injOn_half h hemb5 k
    rw [← hψdef] at hinj
    refine hinj ⟨?_, ?_⟩ ⟨by linarith, by rw [hzn]; norm_num⟩ ?_
    · have := im_add_ge (latZ u₀) (ω ^ (j : ℕ) * (w - latZ u))
      rw [hnω] at this
      linarith
    · calc ‖latZ u₀ + ω ^ (j : ℕ) * (w - latZ u)‖ ≤ ‖latZ u₀‖ + ‖ω ^ (j : ℕ) * (w - latZ u)‖ :=
            norm_add_le _ _
        _ < 5 := by rw [hnω]; linarith
    · rw [← hG w (by linarith), hwE, hHz]
  have hGw'im : 0 < (latZ u₀ + ω ^ (j : ℕ) * (w' - latZ u)).im := by
    have := im_add_ge (latZ u₀) (ω ^ (j : ℕ) * (w' - latZ u))
    rw [hnω] at this
    linarith
  have hGw'n : ‖latZ u₀ + ω ^ (j : ℕ) * (w' - latZ u)‖ ≤ 2 + √3 / 3 + (1 / 8 + √3 / 3) := by
    calc _ ≤ ‖latZ u₀‖ + ‖ω ^ (j : ℕ) * (w' - latZ u)‖ := norm_add_le _ _
      _ ≤ _ := by rw [hnω]; linarith
  have hGw'd := edist_vtxPt_half h hc5 hemb5 k hGw'im (by linarith)
  rw [← hψdef, ← hG w' (by linarith), hw'E, hoq'] at hGw'd
  have hGw'17 : ‖latZ u₀ + ω ^ (j : ℕ) * (w' - latZ u)‖ = 17 / 8 :=
    ((ENNReal.ofReal_eq_ofReal_iff (by norm_num) (norm_nonneg _)).1 hGw'd).symm
  have hdiff : ‖latZ u₀ + ω ^ (j : ℕ) * (w' - latZ u) - (latZ u₀ + ω ^ (j : ℕ) * (w - latZ u))‖ = 1 / 8 := by
    rw [show latZ u₀ + ω ^ (j : ℕ) * (w' - latZ u) - (latZ u₀ + ω ^ (j : ℕ) * (w - latZ u)) =
      ω ^ (j : ℕ) * (w' - w) by ring, hnω, hww']
  have key := norm_smul_eq_of_norm_eq_add (a := latZ u₀ + ω ^ (j : ℕ) * (w - latZ u))
    (b := latZ u₀ + ω ^ (j : ℕ) * (w' - latZ u)) (by rw [hGw'17, hdiff, hGw, hzn]; norm_num)
  rw [hGw'17, hGw, hzn, Complex.real_smul, Complex.real_smul] at key
  -- step 8: `latZ v = (d/2) z` for `v = u₀ - rotZ j u`
  have hvz : latZ (u₀ - rotZ j u) = ((d / 2 : ℝ) : ℂ) * z := by
    rw [latZ_sub, latZ_rotZ]
    push_cast at hray key ⊢
    linear_combination (-8 * ω ^ (j : ℕ)) * hray + (17 - 8 * (d : ℂ)) * hGw + (-4 * ((d : ℂ) - 2)) * key
  have hvn : ‖latZ (u₀ - rotZ j u)‖ = d := by
    rw [hvz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hzn]
    ring
  have hzv : ((2 / d : ℝ) : ℂ) * latZ (u₀ - rotZ j u) = z := by
    rw [hvz, ← mul_assoc, ← Complex.ofReal_mul, show 2 / d * (d / 2) = 1 by field_simp, Complex.ofReal_one,
      one_mul]
  refine ⟨k, hk, u₀ - rotZ j u, hvn, u, j, ?_, ?_, ?_, ?_⟩
  · rw [hlu]
    linarith [norm_sub_norm_le wy w]
  · rw [hzv, ← hu₀def, hφu, hψdef]
  · rw [hzv, ← hu₀def, ← hψdef]
    exact hstar
  · rw [hzv, ← hu₀def]

/-! ## The count (§1, §4) -/

/-- **The far key's data** (§3's `Far`, with `d = ‖v‖`): `x` is at flat distance at least `‖v‖` from every cone
point, and `x`'s star at `u` (`‖u‖ + 1 ≤ ‖v‖`) matches the half-plane chart's star at `u₀ = nearestLat ((2/‖v‖) v)`,
turned by `j`, with `v = u₀ - rotZ j u`. -/
def FarData (hP : N.IsPrimeSixNet) (x o : Fin N.V) (k : ℕ) (v : ℤ × ℤ) : Prop :=
  (∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal ‖latZ v‖ ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c)) ∧
  ∃ u : ℤ × ℤ, ∃ j : Fin 6, ‖latZ u‖ + 1 ≤ ‖latZ v‖ ∧
    devLabel N x 0 u = devLabel N o (k + N.deg o - 1) (nearestLat (((2 / ‖latZ v‖ : ℝ) : ℂ) * latZ v)) ∧
    (∀ i, devLabel N o (k + N.deg o - 1) (nearestLat (((2 / ‖latZ v‖ : ℝ) : ℂ) * latZ v) + ustep (i + j)) =
      devLabel N x 0 (u + ustep i)) ∧
    v = nearestLat (((2 / ‖latZ v‖ : ℝ) : ℂ) * latZ v) - rotZ j u

/-- Two vertices with the same far key are equal (§3, through `eq_of_far_key`). -/
theorem eq_of_farData (hP : N.IsPrimeSixNet) {x₁ x₂ o : Fin N.V} {k : ℕ} {v : ℤ × ℤ}
    (h₁ : FarData hP x₁ o k v) (h₂ : FarData hP x₂ o k v) : x₁ = x₂ := by
  obtain ⟨hd₁, u₁, j₁, hu₁, e₁, s₁, hv₁⟩ := h₁
  obtain ⟨hd₂, u₂, j₂, hu₂, e₂, s₂, hv₂⟩ := h₂
  exact eq_of_far_key hP hd₁ hd₂ hu₁ hu₂ e₁ e₂ s₁ s₂ (hv₁.symm.trans hv₂)

/-- A nearest cone point, when there is a cone point. -/
theorem exists_nearest_cone (hP : N.IsPrimeSixNet) (x : Fin N.V) {c₀ : Fin N.V} (hc₀ : N.deg c₀ ≠ 6) :
    ∃ o, N.deg o ≠ 6 ∧ ∀ c, N.deg c ≠ 6 →
      edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 o) ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c) := by
  obtain ⟨o, ho, hmin⟩ := (Finset.univ.filter fun c => N.deg c ≠ 6).exists_min_image
    (fun c => edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c)) ⟨c₀, by simp [hc₀]⟩
  exact ⟨o, (Finset.mem_filter.1 ho).2, fun c hc => hmin c (by simp [hc])⟩

theorem card_Icc_neg (P : ℕ) : (Finset.Icc (-(P : ℤ)) P).card = 2 * P + 1 := by
  rw [Int.card_Icc]
  omega

/-- **The far half of the count (2)**: at most `320 (D + 1)²` vertices lie within flat distance `D` of a cone point
and at flat distance at least `3` from every cone point (`s ≥ 16`, `5 ≤ N.V`). -/
theorem card_far_le (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {s : ℝ} (hsep : N.FlatConeSeparated s) (hs : 16 ≤ s)
    {D : ℝ} (hD : 0 ≤ D) :
    ((Finset.univ.filter fun x => (∃ c, N.deg c ≠ 6 ∧
        edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c) ≤ ENNReal.ofReal D) ∧
      ∀ c, N.deg c ≠ 6 → ENNReal.ofReal 3 ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c)).card : ℝ) ≤
      320 * (D + 1) ^ 2 := by
  generalize hS : (Finset.univ.filter fun x => (∃ c, N.deg c ≠ 6 ∧
      edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c) ≤ ENNReal.ofReal D) ∧
    ∀ c, N.deg c ≠ 6 → ENNReal.ofReal 3 ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c)) = S
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin N.V × ℕ × (ℤ × ℤ)), T = (Finset.univ.filter fun c => N.deg c ≠ 6) ×ˢ
      (Finset.range 5 ×ˢ (Finset.Icc (-(⌊2 * D / √3⌋₊ : ℤ)) ⌊2 * D / √3⌋₊ ×ˢ
        Finset.Icc (-(⌊2 * D / √3⌋₊ : ℤ)) ⌊2 * D / √3⌋₊)) := ⟨_, rfl⟩
  have hex : ∀ x ∈ S, ∃ t : Fin N.V × ℕ × (ℤ × ℤ), t ∈ T ∧ FarData hP x t.1 t.2.1 t.2.2 := by
    intro x hx
    rw [← hS] at hx
    obtain ⟨⟨c₀, hc₀, hc₀D⟩, hfar⟩ := (Finset.mem_filter.1 hx).2
    obtain ⟨o, ho, hmin⟩ := exists_nearest_cone hP x hc₀
    have hoD := (hmin c₀ hc₀).trans hc₀D
    have hfin : edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 o) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hoD
    obtain ⟨d, hdd⟩ : ∃ d, d = (edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 o)).toReal := ⟨_, rfl⟩
    have hod : edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 o) = ENNReal.ofReal d := by
      rw [hdd, ENNReal.ofReal_toReal hfin]
    have hd0 : 0 ≤ d := by rw [hdd]; exact ENNReal.toReal_nonneg
    have h3 := hfar o ho
    rw [hod] at h3 hoD
    have hd3 : 3 ≤ d := (ENNReal.ofReal_le_ofReal_iff hd0).1 h3
    have hdD : d ≤ D := (ENNReal.ofReal_le_ofReal_iff hD).1 hoD
    have hdmin : ∀ c, N.deg c ≠ 6 → ENNReal.ofReal d ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c) :=
      fun c hc => by rw [← hod]; exact hmin c hc
    obtain ⟨k, hk, v, hvn, u, j, hu, e, hst, hv⟩ :=
      exists_far_key hP hsep hs ho hd3 (by rw [edist_comm]; exact hod) hdmin
    have hk5 : k < 5 := by
      have := (deg_le_maxDeg o).trans hP.2.2.2
      omega
    refine ⟨(o, k, v), ?_, ?_⟩
    · rw [hT]
      refine Finset.mem_product.2 ⟨by simp [ho], Finset.mem_product.2 ⟨Finset.mem_range.2 hk5, ?_⟩⟩
      exact mem_box_of_norm_latZ_le (by rw [hvn]; exact hdD)
    · show FarData hP x o k v
      unfold FarData
      rw [hvn]
      exact ⟨hdmin, u, j, hu, e, hst, hv⟩
  haveI : Nonempty (Fin N.V) := ⟨⟨0, by omega⟩⟩
  choose! f hfT hfF using hex
  have hinj : Set.InjOn f S := by
    intro x₁ hx₁ x₂ hx₂ he
    have F1 := hfF x₁ hx₁
    rw [he] at F1
    exact eq_of_farData hP F1 (hfF x₂ hx₂)
  have hcard := Finset.card_le_card_of_injOn f (fun x hx => hfT x hx) hinj
  have hT' : T.card = (Finset.univ.filter fun c : Fin N.V => N.deg c ≠ 6).card *
      (5 * ((2 * ⌊2 * D / √3⌋₊ + 1) * (2 * ⌊2 * D / √3⌋₊ + 1))) := by
    rw [hT, Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_product, card_Icc_neg]
  have hC : ((Finset.univ.filter fun c : Fin N.V => N.deg c ≠ 6).card : ℝ) ≤ 12 := by
    exact_mod_cast (card_cone hP hV).2
  have hB := box_card_le hD
  calc (S.card : ℝ) ≤ T.card := by exact_mod_cast hcard
    _ = ((Finset.univ.filter fun c : Fin N.V => N.deg c ≠ 6).card : ℝ) *
          (5 * ((2 * ⌊2 * D / √3⌋₊ + 1 : ℕ) : ℝ) ^ 2) := by rw [hT']; push_cast; ring
    _ ≤ 12 * (5 * (16 / 3 * (D + 1) ^ 2)) :=
          mul_le_mul hC (by linarith) (by positivity) (by norm_num)
    _ = 320 * (D + 1) ^ 2 := by ring

/-- **The near key** (§1): a vertex at flat distance `d < 3` from a cone point `o` is the label `devLabel N o k c` of
a lattice point `c` with nonnegative coordinates and `‖c‖ = d`, for some `k < deg o`. -/
theorem exists_near_key (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s) (hs : 16 ≤ s)
    {x o : Fin N.V} (ho : N.deg o ≠ 6) {d : ℝ} (hd0 : 0 ≤ d) (hd3 : d < 3)
    (hxo : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) = ENNReal.ofReal d) :
    ∃ k < N.deg o, ∃ c : ℤ × ℤ, 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ ‖latZ c‖ = d ∧ devLabel N o k c = x := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hcs := hconeM_of_flatSep hP hsep le_rfl o ho
  have hrs := hretM_of_hconeM hP (hconeM_of_flatSep hP hsep le_rfl) o ho
  have h158 : √3 < 15 / 8 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  obtain ⟨ζ, hζx, hζd⟩ := exists_coneChart_eq h hcs hrs (r := 3) (q := N.vtxPt h.1 x) (by linarith)
    (by rw [hxo]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hd3)
  rw [hxo, ENNReal.toReal_ofReal hd0] at hζd
  obtain ⟨k, hk, hζ⟩ := exists_chartSector (h.2.2 o) ζ
  obtain ⟨hA, hB, hn⟩ := conePos_sec0 (h.2.2 o) hζ
  obtain ⟨F, hF, hin, hc⟩ := exists_face_nonneg hA hB
  have hreg : conePos N o k ζ ∈ latReg (upFaces s) :=
    ⟨F, ⟨hF, fun i => (hc i).2.1, _, hin, by rw [hn, hζd]; linarith⟩, hin⟩
  rw [coneChart_eq_sector' h hζ] at hζx
  obtain ⟨c, -, hcx, hcz⟩ :=
    exists_corner_of_latChart_eq_vtxPt h.1 (isLatChart_up h hcs hrs k) hreg hζx
  refine ⟨k, hk, c, ?_, ?_, by rw [hcz, hn, hζd], hcx⟩
  · have e := crdA_latZ c
    rw [hcz] at e
    rw [e] at hA
    exact_mod_cast hA
  · have e := crdB_latZ c
    rw [hcz] at e
    rw [e] at hB
    exact_mod_cast hB

/-- A lattice point with nonnegative coordinates and norm at most `D` lies in `[0, ⌊D⌋₊]²`. -/
theorem mem_quarter_of_norm_latZ_le {v : ℤ × ℤ} (h1 : 0 ≤ v.1) (h2 : 0 ≤ v.2) {D : ℝ} (h : ‖latZ v‖ ≤ D) :
    v ∈ Finset.Icc (0 : ℤ) ⌊D⌋₊ ×ˢ Finset.Icc (0 : ℤ) ⌊D⌋₊ := by
  have hD : 0 ≤ D := (norm_nonneg _).trans h
  have hsq := sq_norm_latZ_eq v
  have h1' : (0 : ℝ) ≤ v.1 := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ v.2 := by exact_mod_cast h2
  push_cast at hsq
  have hn := norm_nonneg (latZ v)
  have hnD := mul_le_mul h h hn hD
  have ha : (v.1 : ℝ) ≤ D := by nlinarith [mul_nonneg h1' h2', sq_nonneg (v.2 : ℝ)]
  have hb : (v.2 : ℝ) ≤ D := by nlinarith [mul_nonneg h1' h2', sq_nonneg (v.1 : ℝ)]
  have key : ∀ n : ℤ, 0 ≤ n → (n : ℝ) ≤ D → 0 ≤ n ∧ n ≤ ⌊D⌋₊ := by
    intro n hn0 hnD'
    have hn' : n.toNat ≤ ⌊D⌋₊ := by
      rw [Nat.le_floor_iff hD]
      have e : ((n.toNat : ℤ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
      push_cast at e
      linarith
    omega
  simp only [Finset.mem_product, Finset.mem_Icc]
  exact ⟨key _ h1 ha, key _ h2 hb⟩

theorem card_Icc_zero (P : ℕ) : (Finset.Icc (0 : ℤ) P).card = P + 1 := by
  rw [Int.card_Icc]
  omega

/-- **The near half of the count (2)**: at most `60 (D + 1)²` vertices lie within flat distance `D` of a cone point
and within flat distance `3` of some cone point (`s ≥ 16`, `5 ≤ N.V`). -/
theorem card_near_le (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {s : ℝ} (hsep : N.FlatConeSeparated s) (hs : 16 ≤ s)
    {D : ℝ} (hD : 0 ≤ D) :
    ((Finset.univ.filter fun x => (∃ c, N.deg c ≠ 6 ∧
        edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c) ≤ ENNReal.ofReal D) ∧
      ∃ c, N.deg c ≠ 6 ∧ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c) < ENNReal.ofReal 3).card : ℝ) ≤
      60 * (D + 1) ^ 2 := by
  generalize hS : (Finset.univ.filter fun x => (∃ c, N.deg c ≠ 6 ∧
      edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c) ≤ ENNReal.ofReal D) ∧
    ∃ c, N.deg c ≠ 6 ∧ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c) < ENNReal.ofReal 3) = S
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin N.V × ℕ × (ℤ × ℤ)), T = (Finset.univ.filter fun c => N.deg c ≠ 6) ×ˢ
      (Finset.range 5 ×ˢ (Finset.Icc (0 : ℤ) ⌊D⌋₊ ×ˢ Finset.Icc (0 : ℤ) ⌊D⌋₊)) := ⟨_, rfl⟩
  have hex : ∀ x ∈ S, ∃ t : Fin N.V × ℕ × (ℤ × ℤ), t ∈ T ∧ devLabel N t.1 t.2.1 t.2.2 = x := by
    intro x hx
    rw [← hS] at hx
    obtain ⟨⟨c₀, hc₀, hc₀D⟩, c₁, hc₁, hc₁3⟩ := (Finset.mem_filter.1 hx).2
    obtain ⟨o, ho, hmin⟩ := exists_nearest_cone hP x hc₀
    have hoD := (hmin c₀ hc₀).trans hc₀D
    have ho3 := (hmin c₁ hc₁).trans_lt hc₁3
    have hfin : edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 o) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hoD
    obtain ⟨d, hdd⟩ : ∃ d, d = (edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 o)).toReal := ⟨_, rfl⟩
    have hod : edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 o) = ENNReal.ofReal d := by
      rw [hdd, ENNReal.ofReal_toReal hfin]
    have hd0 : 0 ≤ d := by rw [hdd]; exact ENNReal.toReal_nonneg
    rw [hod] at hoD ho3
    have hd3 : d < 3 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 ho3
    have hdD : d ≤ D := (ENNReal.ofReal_le_ofReal_iff hD).1 hoD
    obtain ⟨k, hk, c, hc1, hc2, hcn, hcx⟩ :=
      exists_near_key hP hsep hs ho hd0 hd3 (by rw [edist_comm]; exact hod)
    have hk5 : k < 5 := by
      have := (deg_le_maxDeg o).trans hP.2.2.2
      omega
    refine ⟨(o, k, c), ?_, hcx⟩
    rw [hT]
    refine Finset.mem_product.2 ⟨by simp [ho], Finset.mem_product.2 ⟨Finset.mem_range.2 hk5, ?_⟩⟩
    exact mem_quarter_of_norm_latZ_le hc1 hc2 (hcn.trans_le hdD)
  haveI : Nonempty (Fin N.V) := ⟨⟨0, by omega⟩⟩
  choose! f hfT hfx using hex
  have hinj : Set.InjOn f S := by
    intro x₁ hx₁ x₂ hx₂ he
    calc x₁ = devLabel N (f x₁).1 (f x₁).2.1 (f x₁).2.2 := (hfx x₁ hx₁).symm
      _ = devLabel N (f x₂).1 (f x₂).2.1 (f x₂).2.2 := by rw [he]
      _ = x₂ := hfx x₂ hx₂
  have hcard := Finset.card_le_card_of_injOn f (fun x hx => hfT x hx) hinj
  have hT' : T.card = (Finset.univ.filter fun c : Fin N.V => N.deg c ≠ 6).card *
      (5 * ((⌊D⌋₊ + 1) * (⌊D⌋₊ + 1))) := by
    rw [hT, Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_product, card_Icc_zero]
  have hC : ((Finset.univ.filter fun c : Fin N.V => N.deg c ≠ 6).card : ℝ) ≤ 12 := by
    exact_mod_cast (card_cone hP hV).2
  have hB : ((⌊D⌋₊ + 1 : ℕ) : ℝ) ^ 2 ≤ (D + 1) ^ 2 := by
    have := Nat.floor_le hD
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc (S.card : ℝ) ≤ T.card := by exact_mod_cast hcard
    _ = ((Finset.univ.filter fun c : Fin N.V => N.deg c ≠ 6).card : ℝ) *
          (5 * ((⌊D⌋₊ + 1 : ℕ) : ℝ) ^ 2) := by rw [hT']; push_cast; ring
    _ ≤ 12 * (5 * (D + 1) ^ 2) :=
          mul_le_mul hC (by linarith) (by positivity) (by norm_num)
    _ = 60 * (D + 1) ^ 2 := by ring

/-- **The count (2)**: at most `380 (D + 1)²` vertices lie within flat distance `D` of a cone point (`s ≥ 16`,
`5 ≤ N.V`). -/
theorem card_le_dist_cone (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hs : 16 ≤ s) {D : ℝ} (hD : 0 ≤ D) :
    ((Finset.univ.filter fun x => ∃ c, N.deg c ≠ 6 ∧
        edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c) ≤ ENNReal.ofReal D).card : ℝ) ≤ 380 * (D + 1) ^ 2 := by
  have hsub : (Finset.univ.filter fun x => ∃ c, N.deg c ≠ 6 ∧
        edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c) ≤ ENNReal.ofReal D) ⊆
      (Finset.univ.filter fun x => (∃ c, N.deg c ≠ 6 ∧
        edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c) ≤ ENNReal.ofReal D) ∧
        ∃ c, N.deg c ≠ 6 ∧ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c) < ENNReal.ofReal 3) ∪
      (Finset.univ.filter fun x => (∃ c, N.deg c ≠ 6 ∧
        edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c) ≤ ENNReal.ofReal D) ∧
        ∀ c, N.deg c ≠ 6 → ENNReal.ofReal 3 ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c)) := by
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hf : ∀ c, N.deg c ≠ 6 → ENNReal.ofReal 3 ≤ edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c)
    · exact Or.inr ⟨Finset.mem_univ x, hx', hf⟩
    · push Not at hf
      exact Or.inl ⟨Finset.mem_univ x, hx', hf⟩
  have h1 := card_near_le hP hV hsep hs hD
  have h2 := card_far_le hP hV hsep hs hD
  have h12 := (Nat.cast_le (α := ℝ)).2 ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  push_cast at h12
  linarith

end

end FixedSep.VertexCount
