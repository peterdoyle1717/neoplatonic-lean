import FixedSep.ChartDev

/-!
# The inverse of the vertex chart (blueprint node B1c, part 1, §§1.3–1.4)

G1 spec `notes/g1-specs/2026-10-17-fixedsep-charts.md` (round 1 APPROVE WITH FIXES, fixes in its
§7). Inside the open star of `v` the flat distance from `v` is the modulus of the developed
position (`edist_vtxPt_eq`, `mem_star_of_edist_lt`), and every point is within `1/√3` of some
vertex (`exists_vtx_edist_le`). The chart disc is cut into `deg v` closed sectors; on the `k`-th
the inverse chart is `ζ ↦ faceMap (starFace v k) ((ζ e^{-2πik/d})^{d/6})`, whichever sector
`chartIdx` picked (`chartInvAmb_eq`), and on the disc of radius `(√3/2)^{6/d}` its values lie in
the closed star (`chartInvAmb_spec`).
-/

set_option autoImplicit false

open scoped ENNReal Real
open Complex

namespace Net

/-- The vertex `v` as a point of `FlatPt`. -/
noncomputable def vtxPt (N : Net) (hN : N.ClosedOriented) (v : Fin N.V) : N.FlatPt :=
  ⟨N.vtx v, FixedSep.vtx_mem_surface hN v⟩

/-- The closed sector `k` of the chart disc at `v`: arguments in `[2πk/d, 2π(k+1)/d]`. -/
def chartSector (N : Net) (v : Fin N.V) (k : ℕ) : Set ℂ :=
  {ζ | ζ * cexp (-(↑(2 * π * k / N.deg v) * I)) ∈ sec (2 * π / N.deg v)}

open Classical in
/-- The least `k < deg v` whose sector contains `ζ` (`0` if there is none). -/
noncomputable def chartIdx (N : Net) (v : Fin N.V) (ζ : ℂ) : ℕ :=
  if h : ∃ k, k < N.deg v ∧ ζ ∈ N.chartSector v k then Nat.find h else 0

/-- The inverse chart at `v`, in `ℝ^V`. -/
noncomputable def chartInvAmb (N : Net) (v : Fin N.V) (ζ : ℂ) : N.Amb :=
  N.faceMap (N.starFace v (N.chartIdx v ζ))
    ((ζ * cexp (-(↑(2 * π * N.chartIdx v ζ / N.deg v) * I))) ^ ((N.deg v : ℂ) / 6))

open Classical in
/-- The inverse chart at `v` (the vertex itself where `chartInvAmb` leaves the surface, which
does not happen on the chart disc). -/
noncomputable def chartInv (N : Net) (hN : N.ClosedOriented) (v : Fin N.V) (ζ : ℂ) : N.FlatPt :=
  if h : N.chartInvAmb v ζ ∈ N.surface then ⟨_, h⟩ else N.vtxPt hN v

end Net

namespace FixedSep

open Net

variable {N : Net}

/-! ## Periodicity of the link indexing -/

theorem lv_add_mul (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true) (k q : ℕ) :
    N.lv v (k + N.deg v * q) = N.lv v k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm _ (N.deg v), lv_deg_add hN hL, ih]

theorem lv_mod (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true) (k : ℕ) :
    N.lv v k = N.lv v (k % N.deg v) := by
  conv_lhs => rw [← Nat.mod_add_div k (N.deg v)]
  exact lv_add_mul hN hL _ _

theorem lv_eq_lv_iff (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (i j : ℕ) : N.lv v i = N.lv v j ↔ i % N.deg v = j % N.deg v := by
  have hd := deg_pos hN hL
  constructor
  · intro h
    rw [lv_mod hN hL i, lv_mod hN hL j] at h
    exact lv_inj hN hL (Nat.mod_lt _ hd) (Nat.mod_lt _ hd) h
  · intro h
    rw [lv_mod hN hL i, lv_mod hN hL j, h]

theorem starFace_add_mul (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (k q : ℕ) : N.starFace v (k + N.deg v * q) = N.starFace v k := by
  unfold Net.starFace
  rw [lv_add_mul hN hL, Nat.add_right_comm k (N.deg v * q) 1, lv_add_mul hN hL]

theorem starFace_mod (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (k : ℕ) : N.starFace v k = N.starFace v (k % N.deg v) := by
  conv_lhs => rw [← Nat.mod_add_div k (N.deg v)]
  exact starFace_add_mul hN hL _ _

theorem sectorVal_add_mul (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (k q : ℕ) (x : N.Amb) : N.sectorVal v (k + N.deg v * q) x = N.sectorVal v k x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm _ (N.deg v), sectorVal_deg_add hN hL, ih]

/-- `starChartAmb_eq` for every index, not only `k < deg v`. -/
theorem starChartAmb_eq_of_mem (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (h3 : 3 ≤ N.deg v) (k : ℕ) {x : N.Amb} (hx : x ∈ N.faceSet (N.starFace v k)) :
    N.starChartAmb v x = N.sectorVal v k x := by
  have hd := deg_pos hN hL
  rw [starFace_mod hN hL] at hx
  rw [starChartAmb_eq hN hL h3 (Nat.mod_lt k hd) hx]
  conv_rhs => rw [← Nat.mod_add_div k (N.deg v)]
  rw [sectorVal_add_mul hN hL]

/-! ## The flat distance from a vertex inside its star -/

/-- **Radial identity.** In the `k`-th face at `v`, the flat distance from `v` is the modulus of
the developed position. -/
theorem edist_vtxPt_eq (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    {k : ℕ} {p : N.FlatPt} (hx : p.pt ∈ N.faceSet (N.starFace v k)) :
    edist (N.vtxPt hN v) p = ENNReal.ofReal ‖N.devPt v k p.pt‖ := by
  change N.flatEDist (N.vtx v) p.pt = _
  rw [flatEDist_eq_edist (coFacial_of_starFace hN hL (vtx_mem_starFace v k) hx), edist_dist,
    dist_vtx_eq_norm_devPt hN hL hx]

/-- A point at flat distance less than `√3/2` from `v` lies in a face at `v`, off the link. -/
theorem mem_star_of_edist_lt (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    {p : N.FlatPt} (hp : edist (N.vtxPt hN v) p < ENNReal.ofReal (√3 / 2)) :
    ∃ k < N.deg v, p.pt ∈ N.faceSet (N.starFace v k) ∧ 0 < p.pt v := by
  classical
  let S : N.Amb → Prop := fun x => ∃ k < N.deg v, x ∈ N.faceSet (N.starFace v k)
  let H : N.Amb → ℝ := fun x => if S x then min (dist (N.vtx v) x) (√3 / 2) else √3 / 2
  have hlink : ∀ x, x v = 0 → H x = √3 / 2 := by
    intro x hx0
    simp only [H]
    split_ifs with hS
    · obtain ⟨k, -, hk⟩ := hS
      rw [dist_vtx_eq_norm_devPt hN hL hk]
      exact min_eq_right (norm_devPt_of_coord_zero hN hL hk hx0)
    · rfl
  have hface : ∀ x y, N.CoFacial x y → edist (H x) (H y) ≤ edist x y := by
    rintro x y ⟨f, hf, hx, hy⟩
    rw [edist_dist, edist_dist]
    apply ENNReal.ofReal_le_ofReal
    by_cases hv : v ∈ verts f
    · obtain ⟨k, hk, hfk⟩ := exists_starFace_of_mem hN hL hf hv
      rw [hfk] at hx hy
      have hSx : S x := ⟨k, hk, hx⟩
      have hSy : S y := ⟨k, hk, hy⟩
      simp only [H, if_pos hSx, if_pos hSy, Real.dist_eq]
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero]
      refine max_le ?_ dist_nonneg
      rw [dist_comm (N.vtx v) x, dist_comm (N.vtx v) y]
      exact abs_dist_sub_le x y (N.vtx v)
    · have hx0 : x v = 0 := (mem_faceSet_iff.1 hx).2.2 v hv
      have hy0 : y v = 0 := (mem_faceSet_iff.1 hy).2.2 v hv
      rw [hlink x hx0, hlink y hy0, dist_self]
      exact dist_nonneg
  have hle := le_flatEDist (N := N) (d := fun x y => edist (H x) (H y)) (fun x => edist_self _)
    (fun x y z => edist_triangle _ _ _) hface (N.vtx v) p.pt
  have hH0 : H (N.vtx v) = 0 := by
    have hS : S (N.vtx v) := ⟨0, deg_pos hN hL, vtx_mem_starFace v 0⟩
    simp only [H, if_pos hS, dist_self]
    exact min_eq_left (by positivity)
  have hlt : edist (H (N.vtx v)) (H p.pt) < ENNReal.ofReal (√3 / 2) := hle.trans_lt hp
  rw [hH0, edist_dist, ENNReal.ofReal_lt_ofReal_iff'] at hlt
  have hHlt : H p.pt < √3 / 2 := by
    have h1 := hlt.1
    rw [Real.dist_eq, zero_sub, abs_neg] at h1
    exact (le_abs_self _).trans_lt h1
  by_cases hS : S p.pt
  · obtain ⟨k, hk, hpk⟩ := hS
    refine ⟨k, hk, hpk, ?_⟩
    rcases (coord_nonneg hpk v).lt_or_eq with h | h
    · exact h
    · exact absurd (hlink p.pt h.symm) hHlt.ne
  · exact absurd (by simp only [H, if_neg hS]) hHlt.ne

/-! ## Covering -/

/-- The barycentric bound: if `a` is the largest of three nonnegative weights summing to `1`,
then `b² + bc + c² ≤ 1/3`. -/
theorem sq_add_mul_add_sq_le {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hba : b ≤ a) (hca : c ≤ a)
    (h : a + b + c = 1) : b ^ 2 + b * c + c ^ 2 ≤ 1 / 3 := by
  obtain rfl : a = 1 - b - c := by linarith
  nlinarith [mul_nonneg hb (sub_nonneg.2 hba), mul_nonneg hc (sub_nonneg.2 hca)]

/-- **Covering.** Every point is within flat distance `1/√3` of a vertex (the corner of largest
barycentric weight of its face). -/
theorem exists_vtx_edist_le (hN : N.ClosedOriented) (p : N.FlatPt) :
    ∃ v, edist (N.vtxPt hN v) p ≤ ENNReal.ofReal (1 / √3) := by
  obtain ⟨f, hf, hpf⟩ := Set.mem_iUnion₂.1 p.mem
  obtain ⟨h₁, h₂, h₃⟩ := (closedOriented_parts hN).2.2 f hf
  have hiso := faceMap_isometry (N := N) h₁ h₂ h₃
  have hpf' := hpf
  rw [← faceMap_image_stdTri] at hpf'
  obtain ⟨z, hz, hzp⟩ := hpf'
  obtain ⟨hz1, hz2, hz3⟩ := mem_stdTri_iff.1 hz
  have hs0 : 0 < √3 := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, z.im = √3 * t := ⟨z.im / √3, by field_simp⟩
  have e3 : (√3 * t) ^ 2 = 3 * t ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have ht0 : 0 ≤ t := by nlinarith
  have ht1 : t ≤ z.re := by nlinarith
  have ht2 : t ≤ 1 - z.re := by nlinarith
  have hnorm : ∀ w : ℂ, ‖w - z‖ ^ 2 = (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 := by
    intro w
    rw [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im]
    ring
  have key : ∀ (u : Fin N.V) (w : ℂ), (u = f.1 ∨ u = f.2.1 ∨ u = f.2.2) →
      N.faceMap f w = N.vtx u → ‖w - z‖ ^ 2 ≤ 1 / 3 →
      edist (N.vtxPt hN u) p ≤ ENNReal.ofReal (1 / √3) := by
    intro u w hu hw hle
    change N.flatEDist (N.vtx u) p.pt ≤ _
    rw [flatEDist_eq_edist ⟨f, hf, mem_faceSet_vtx hu, hpf⟩, edist_dist, ← hw, ← hzp,
      hiso.dist_eq, dist_eq_norm]
    apply ENNReal.ofReal_le_ofReal
    have h13 : (1 / √3) ^ 2 = 1 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
      (by rw [h13]; exact hle)
  have hsum : (1 - z.re - t) + (z.re - t) + 2 * t = 1 := by ring
  rcases le_total (z.re - t) (1 - z.re - t) with hba | hab
  · rcases le_total (2 * t) (1 - z.re - t) with hca | hac
    · refine ⟨f.1, key f.1 0 (Or.inl rfl) (faceMap_zero f) ?_⟩
      have := sq_add_mul_add_sq_le (by linarith) (by linarith) hba hca hsum
      rw [hnorm]
      simp only [zero_re, zero_im]
      rw [ht]
      nlinarith
    · refine ⟨f.2.2, key f.2.2 ⟨1 / 2, √3 / 2⟩ (Or.inr (Or.inr rfl)) (faceMap_apex f) ?_⟩
      have := sq_add_mul_add_sq_le (a := 2 * t) (b := 1 - z.re - t) (c := z.re - t)
        (by linarith) (by linarith) hac (by linarith) (by linarith)
      rw [hnorm]
      simp only
      rw [ht, show √3 / 2 - √3 * t = √3 * (1 / 2 - t) by ring, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      nlinarith
  · rcases le_total (2 * t) (z.re - t) with hcb | hbc
    · refine ⟨f.2.1, key f.2.1 1 (Or.inr (Or.inl rfl)) (faceMap_one f) ?_⟩
      have := sq_add_mul_add_sq_le (a := z.re - t) (b := 1 - z.re - t) (c := 2 * t)
        (by linarith) (by linarith) hab hcb (by linarith)
      rw [hnorm]
      simp only [one_re, one_im]
      rw [ht]
      nlinarith
    · refine ⟨f.2.2, key f.2.2 ⟨1 / 2, √3 / 2⟩ (Or.inr (Or.inr rfl)) (faceMap_apex f) ?_⟩
      have := sq_add_mul_add_sq_le (a := 2 * t) (b := 1 - z.re - t) (c := z.re - t)
        (by linarith) (by linarith) (by linarith) hbc (by linarith)
      rw [hnorm]
      simp only
      rw [ht, show √3 / 2 - √3 * t = √3 * (1 / 2 - t) by ring, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      nlinarith

/-! ## The sectors of the chart disc -/

theorem norm_exp_neg_ofReal_mul_I (θ : ℝ) : ‖cexp (-(↑θ * I))‖ = 1 := by
  rw [← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]

/-- The sectors cover the plane. -/
theorem exists_chartSector {v : Fin N.V} (h3 : 3 ≤ N.deg v) (ζ : ℂ) : ∃ k < N.deg v, ζ ∈ N.chartSector v k := by
  have hd : (3 : ℝ) ≤ N.deg v := by exact_mod_cast h3
  have hd0 : (0 : ℝ) < N.deg v := by linarith
  have hπ := Real.pi_pos
  have hα : 2 * π / N.deg v ≤ π := by rw [div_le_iff₀ hd0]; nlinarith
  obtain ⟨ψ, hψ0, hψ1, hψ⟩ : ∃ ψ : ℝ, 0 ≤ ψ ∧ ψ < 2 * π ∧
      cexp (↑ψ * I) = cexp (↑(arg ζ) * I) := by
    by_cases h0 : 0 ≤ arg ζ
    · exact ⟨arg ζ, h0, by linarith [arg_le_pi ζ], rfl⟩
    · refine ⟨arg ζ + 2 * π, by linarith [neg_pi_lt_arg ζ], by linarith, ?_⟩
      rw [show (↑(arg ζ + 2 * π) * I : ℂ) = ↑(arg ζ) * I + 2 * π * I by push_cast; ring,
        exp_add, exp_two_pi_mul_I, mul_one]
  have hx0 : 0 ≤ ψ * N.deg v / (2 * π) := by positivity
  have hk1 := Nat.floor_le hx0
  have hk2 := Nat.lt_floor_add_one (ψ * N.deg v / (2 * π))
  have hkd : ⌊ψ * N.deg v / (2 * π)⌋₊ < N.deg v := by
    rw [Nat.floor_lt hx0, div_lt_iff₀ (by positivity)]
    nlinarith
  generalize ⌊ψ * N.deg v / (2 * π)⌋₊ = k at hk1 hk2 hkd
  refine ⟨k, hkd, ?_⟩
  show ζ * cexp (-(↑(2 * π * k / N.deg v) * I)) ∈ sec (2 * π / N.deg v)
  have hrot : ζ * cexp (-(↑(2 * π * k / N.deg v) * I)) =
      ↑‖ζ‖ * cexp (↑(ψ - 2 * π * k / N.deg v) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I ζ]
    rw [← hψ, mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  rw [hrot]
  refine polar_mem_sec (norm_nonneg ζ) hα ?_ ?_
  · rw [sub_nonneg, div_le_iff₀ hd0]
    rw [le_div_iff₀ (by positivity)] at hk1
    linarith
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hd0]
    rw [div_lt_iff₀ (by positivity)] at hk2
    linarith

/-- Two sectors `i < j` meet off `0` only along a common ray: `j = i + 1` (the ray of argument
`2πj/d`), or `i = 0`, `j = d − 1` (the ray of argument `0`). -/
theorem chartSector_inter {v : Fin N.V} (h3 : 3 ≤ N.deg v) {i j : ℕ} (hij : i < j) (hj : j < N.deg v) {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hi : ζ ∈ N.chartSector v i) (hjs : ζ ∈ N.chartSector v j) :
    (j = i + 1 ∧ ζ * cexp (-(↑(2 * π * i / N.deg v) * I)) =
        ↑‖ζ‖ * cexp (↑(2 * π / N.deg v) * I) ∧
        ζ * cexp (-(↑(2 * π * j / N.deg v) * I)) = ↑‖ζ‖) ∨
      (i = 0 ∧ j = N.deg v - 1 ∧ ζ * cexp (-(↑(2 * π * i / N.deg v) * I)) = ↑‖ζ‖ ∧
        ζ * cexp (-(↑(2 * π * j / N.deg v) * I)) = ↑‖ζ‖ * cexp (↑(2 * π / N.deg v) * I)) := by
  have hd : (3 : ℝ) ≤ N.deg v := by exact_mod_cast h3
  have hd0 : (0 : ℝ) < N.deg v := by linarith
  have hπ := Real.pi_pos
  have hA0 : 0 < 2 * π / N.deg v := by positivity
  have hAd : 2 * π / N.deg v * N.deg v = 2 * π := by field_simp
  have hAπ : 2 * π / N.deg v ≤ π := by rw [div_le_iff₀ hd0]; nlinarith
  have hi' : ζ * cexp (-(↑(2 * π * i / N.deg v) * I)) ∈ sec (2 * π / N.deg v) := hi
  have hj' : ζ * cexp (-(↑(2 * π * j / N.deg v) * I)) ∈ sec (2 * π / N.deg v) := hjs
  generalize hA : 2 * π / N.deg v = A at *
  have hθi : 2 * π * i / N.deg v = A * i := by rw [← hA]; ring
  have hθj : 2 * π * j / N.deg v = A * j := by rw [← hA]; ring
  rw [hθi] at hi' ⊢
  rw [hθj] at hj' ⊢
  generalize hai : ζ * cexp (-(↑(A * i) * I)) = ai at *
  generalize haj : ζ * cexp (-(↑(A * j) * I)) = aj at *
  have hni : ‖ai‖ = ‖ζ‖ := by rw [← hai, norm_mul, norm_exp_neg_ofReal_mul_I, mul_one]
  have hnj : ‖aj‖ = ‖ζ‖ := by rw [← haj, norm_mul, norm_exp_neg_ofReal_mul_I, mul_one]
  have hai0 : ai ≠ 0 := by rw [← hai]; exact mul_ne_zero hζ0 (exp_ne_zero _)
  have haj0 : aj ≠ 0 := by rw [← haj]; exact mul_ne_zero hζ0 (exp_ne_zero _)
  obtain ⟨hi0, hi1⟩ := arg_mem_of_mem_sec hA0 hi'
  obtain ⟨hj0, hj1⟩ := arg_mem_of_mem_sec hA0 hj'
  have hrel : ai = aj * cexp (↑(A * j - A * i) * I) := by
    rw [← hai, ← haj, mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  have hji : (1 : ℝ) ≤ (j : ℝ) - i := by
    have h1 : ((i + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hij
    push_cast at h1
    linarith
  have hjd : (j : ℝ) - i ≤ N.deg v - 1 := by
    have h1 : ((j + 1 : ℕ) : ℝ) ≤ N.deg v := by exact_mod_cast hj
    push_cast at h1
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hβA : A ≤ A * j - A * i := by nlinarith [mul_le_mul_of_nonneg_left hji hA0.le]
  have hβle : A * j - A * i ≤ A * (N.deg v - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hjd hA0.le]
  have hpolar : ∀ w : ℂ, w = ↑‖w‖ * cexp (↑(arg w) * I) := fun w =>
    (norm_mul_exp_arg_mul_I w).symm
  by_cases hcase : arg aj + (A * j - A * i) ≤ π
  · left
    have harg : arg ai = arg aj + (A * j - A * i) := by
      rw [hrel]
      exact arg_mul_exp haj0 (by linarith) hcase
    have haj_arg : arg aj = 0 := by linarith
    have hβeq : A * j - A * i = A := by linarith
    have hj1 : j = i + 1 := by
      have h1 : A * ((j : ℝ) - i) = A * 1 := by linarith
      have h2 : (j : ℝ) - i = 1 := mul_left_cancel₀ hA0.ne' h1
      have h3' : (j : ℝ) = (i + 1 : ℕ) := by push_cast; linarith
      exact_mod_cast h3'
    have hai_arg : arg ai = A := by linarith
    refine ⟨hj1, ?_, ?_⟩
    · rw [hpolar ai, hai_arg, hni]
    · rw [hpolar aj, haj_arg, hnj]
      simp
  · right
    push Not at hcase
    have hrel' : ai = aj * cexp (↑(A * j - A * i - 2 * π) * I) := by
      rw [hrel]
      congr 1
      rw [show (↑(A * j - A * i - 2 * π) * I : ℂ) = ↑(A * j - A * i) * I + -(2 * π * I) by
        push_cast; ring, exp_add, exp_neg, exp_two_pi_mul_I, inv_one, mul_one]
    have hsum : arg aj + (A * j - A * i) ≤ 2 * π := by nlinarith
    have harg : arg ai = arg aj + (A * j - A * i - 2 * π) := by
      rw [hrel']
      exact arg_mul_exp haj0 (by linarith) (by linarith)
    have hai_arg : arg ai = 0 := by linarith
    have haj_arg : arg aj = A := by nlinarith
    have hβeq : A * j - A * i = A * (N.deg v - 1) := by nlinarith
    have hdiff : (j : ℝ) - i = N.deg v - 1 := by
      have h1 : A * ((j : ℝ) - i) = A * (N.deg v - 1) := by linarith
      exact mul_left_cancel₀ hA0.ne' h1
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ N.deg v := by exact_mod_cast hj
    push_cast at hj1
    have hi0 : i = 0 := by
      have : (i : ℝ) ≤ 0 := by linarith
      exact_mod_cast le_antisymm this (Nat.cast_nonneg i)
    subst hi0
    have hjd' : ((j + 1 : ℕ) : ℝ) = N.deg v := by push_cast; linarith
    have hjd'' : j + 1 = N.deg v := by exact_mod_cast hjd'
    refine ⟨rfl, by omega, ?_, ?_⟩
    · rw [hpolar ai, hai_arg, hni]
      simp
    · rw [hpolar aj, haj_arg, hnj]

/-- On a common ray the face maps of consecutive faces agree: `r ω₆` in `f` and `r` in `g`, when
`f` and `g` share their first vertex and the third vertex of `f` is the second of `g`. -/
theorem faceMap_ray {f g : Fin N.V × Fin N.V × Fin N.V} (h1 : f.1 = g.1) (h2 : f.2.2 = g.2.1)
    (r : ℝ) : N.faceMap f (↑r * ω₆) = N.faceMap g ↑r := by
  have h3 : √3 ≠ 0 := by positivity
  have hre : ((r : ℂ) * ω₆).re = r / 2 := by
    simp only [mul_re, ofReal_re, ofReal_im, ω₆, zero_mul, sub_zero]
    ring
  have him : ((r : ℂ) * ω₆).im = r * (√3 / 2) := by
    simp only [mul_im, ofReal_re, ofReal_im, ω₆, zero_mul, add_zero]
  have e1 : 1 - r / 2 - r * (√3 / 2) / √3 = 1 - r := by field_simp; ring
  have e2 : r / 2 - r * (√3 / 2) / √3 = 0 := by field_simp; ring
  have e3 : 2 * (r * (√3 / 2)) / √3 = r := by field_simp
  simp only [Net.faceMap, hre, him, e1, e2, e3, ofReal_re, ofReal_im, zero_div, sub_zero,
    mul_zero, zero_smul, add_zero, h1, h2]

open Classical in
/-- **The inverse chart on a sector**: on the `j`-th closed sector it is the inverse formula of
face `j`, whichever sector `chartIdx` picked. -/
theorem chartInvAmb_eq (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (h3 : 3 ≤ N.deg v) {j : ℕ} (hj : j < N.deg v) {ζ : ℂ} (hζ : ζ ∈ N.chartSector v j) :
    N.chartInvAmb v ζ = N.faceMap (N.starFace v j)
      ((ζ * cexp (-(↑(2 * π * j / N.deg v) * I))) ^ ((N.deg v : ℂ) / 6)) := by
  have hex : ∃ k, k < N.deg v ∧ ζ ∈ N.chartSector v k := ⟨j, hj, hζ⟩
  have hidx : N.chartIdx v ζ = Nat.find hex := by
    unfold Net.chartIdx
    rw [dif_pos hex]
  have hspec := Nat.find_spec hex
  have hle : Nat.find hex ≤ j := Nat.find_min' hex ⟨hj, hζ⟩
  unfold Net.chartInvAmb
  rw [hidx]
  generalize Nat.find hex = i at hspec hle ⊢
  obtain ⟨hid, hζi⟩ := hspec
  rcases hle.lt_or_eq with hij | rfl
  swap
  · rfl
  have hd0 : (0 : ℝ) < N.deg v := by exact_mod_cast deg_pos hN hL
  have hd0' : (N.deg v : ℝ) ≠ 0 := hd0.ne'
  have hc : ((N.deg v : ℂ) / 6) = (((N.deg v : ℝ) / 6 : ℝ) : ℂ) := by push_cast; ring
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · have h6 : ((N.deg v : ℂ) / 6) ≠ 0 := by rw [hc]; exact ofReal_ne_zero.2 (by positivity)
    simp only [zero_mul, zero_cpow h6, faceMap_zero, Net.starFace]
  have hπ := Real.pi_pos
  have hd : (3 : ℝ) ≤ N.deg v := by exact_mod_cast h3
  have hpow : ∀ r : ℝ, 0 ≤ r → ((r : ℂ) * cexp (↑(2 * π / N.deg v) * I)) ^ ((N.deg v : ℂ) / 6) =
      ↑(r ^ ((N.deg v : ℝ) / 6)) * ω₆ := by
    intro r hr
    rw [hc, polar_cpow hr (by linarith [show 0 < 2 * π / N.deg v by positivity])
      (by rw [div_le_iff₀ hd0]; nlinarith), ω₆_eq,
      show (N.deg v : ℝ) / 6 * (2 * π / N.deg v) = π / 3 by field_simp; ring]
  have hpow0 : ∀ r : ℝ, 0 ≤ r → ((r : ℂ)) ^ ((N.deg v : ℂ) / 6) = ↑(r ^ ((N.deg v : ℝ) / 6)) := by
    intro r hr
    rw [hc, ← ofReal_cpow hr]
  rcases chartSector_inter h3 hij hj hζ0 hζi hζ with ⟨rfl, hi', hj'⟩ | ⟨rfl, rfl, hi', hj'⟩
  · rw [hi', hj', hpow _ (norm_nonneg _), hpow0 _ (norm_nonneg _)]
    exact faceMap_ray (N := N) (f := N.starFace v i) (g := N.starFace v (i + 1)) rfl rfl _
  · rw [hi', hj', hpow _ (norm_nonneg _), hpow0 _ (norm_nonneg _)]
    refine (faceMap_ray (N := N) (f := N.starFace v (N.deg v - 1)) (g := N.starFace v 0) rfl ?_
      _).symm
    simp only [Net.starFace]
    rw [show N.deg v - 1 + 1 = N.deg v by omega]
    simpa using lv_deg_add hN hL 0

open Classical in
/-- **The inverse chart on the chart disc.** For `‖ζ‖ < (√3/2)^{6/d}`: `chartIdx v ζ < d`, `ζ`
lies in that sector, and the developed position `u = (ζ e^{-2πik/d})^{d/6}` lies in `stdTri`
with `‖u‖ = ‖ζ‖^{d/6} < √3/2`. -/
theorem chartInvAmb_spec {v : Fin N.V} (h3 : 3 ≤ N.deg v) {ζ : ℂ} (hζ : ‖ζ‖ < (√3 / 2) ^ N.coneExp v) :
    N.chartIdx v ζ < N.deg v ∧ ζ ∈ N.chartSector v (N.chartIdx v ζ) ∧
      (ζ * cexp (-(↑(2 * π * N.chartIdx v ζ / N.deg v) * I))) ^ ((N.deg v : ℂ) / 6) ∈ stdTri ∧
      ‖(ζ * cexp (-(↑(2 * π * N.chartIdx v ζ / N.deg v) * I))) ^ ((N.deg v : ℂ) / 6)‖ =
        ‖ζ‖ ^ ((N.deg v : ℝ) / 6) ∧
      ‖ζ‖ ^ ((N.deg v : ℝ) / 6) < √3 / 2 := by
  have hex : ∃ k, k < N.deg v ∧ ζ ∈ N.chartSector v k := exists_chartSector h3 ζ
  have hidx : N.chartIdx v ζ = Nat.find hex := by
    unfold Net.chartIdx
    rw [dif_pos hex]
  have hspec := Nat.find_spec hex
  rw [hidx]
  generalize Nat.find hex = i at hspec ⊢
  obtain ⟨hid, hζi⟩ := hspec
  have hd : (3 : ℝ) ≤ N.deg v := by exact_mod_cast h3
  have hd0 : (0 : ℝ) < N.deg v := by linarith
  have hπ := Real.pi_pos
  have hc : ((N.deg v : ℂ) / 6) = (((N.deg v : ℝ) / 6 : ℝ) : ℂ) := by push_cast; ring
  have hc0 : (0 : ℝ) < (N.deg v : ℝ) / 6 := by positivity
  have hsec : ζ * cexp (-(↑(2 * π * i / N.deg v) * I)) ∈ sec (2 * π / N.deg v) := hζi
  generalize ha : ζ * cexp (-(↑(2 * π * i / N.deg v) * I)) = a at hsec ⊢
  have hna : ‖a‖ = ‖ζ‖ := by rw [← ha, norm_mul, norm_exp_neg_ofReal_mul_I, mul_one]
  obtain ⟨harg0, harg1⟩ := arg_mem_of_mem_sec (by positivity) hsec
  have hlt : ‖ζ‖ ^ ((N.deg v : ℝ) / 6) < √3 / 2 := by
    have h1 := Real.rpow_lt_rpow (norm_nonneg ζ) hζ hc0
    rwa [← Real.rpow_mul (by positivity), Net.coneExp,
      show 6 / (N.deg v : ℝ) * (N.deg v / 6) = 1 by field_simp, Real.rpow_one] at h1
  have hnu : ‖a ^ ((N.deg v : ℂ) / 6)‖ = ‖ζ‖ ^ ((N.deg v : ℝ) / 6) := by
    rw [hc, norm_cpow_real, hna]
  refine ⟨hid, hζi, ?_, hnu, hlt⟩
  have harg_u : 0 ≤ arg (a ^ ((N.deg v : ℂ) / 6)) ∧ arg (a ^ ((N.deg v : ℂ) / 6)) ≤ π / 3 := by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [zero_cpow (by rw [hc]; exact ofReal_ne_zero.2 hc0.ne'), arg_zero]
      exact ⟨le_rfl, by positivity⟩
    have hb1 : (N.deg v : ℝ) / 6 * arg a ≤ π / 3 := by
      calc (N.deg v : ℝ) / 6 * arg a ≤ (N.deg v : ℝ) / 6 * (2 * π / N.deg v) :=
            mul_le_mul_of_nonneg_left harg1 hc0.le
        _ = π / 3 := by field_simp; ring
    rw [hc, cpow_ofReal_eq_polar, arg_polar (Real.rpow_pos_of_pos (norm_pos_iff.2 ha0) _)
      (by nlinarith) (by linarith)]
    exact ⟨mul_nonneg hc0.le harg0, hb1⟩
  exact mem_stdTri_of_arg harg_u.1 harg_u.2 (hnu ▸ hlt.le)

/-- On the chart disc, the inverse chart lands in the closed star. -/
theorem chartInvAmb_mem {v : Fin N.V} (h3 : 3 ≤ N.deg v) {ζ : ℂ}
    (hζ : ‖ζ‖ < (√3 / 2) ^ N.coneExp v) :
    N.chartInvAmb v ζ ∈ N.faceSet (N.starFace v (N.chartIdx v ζ)) :=
  faceMap_mem_faceSet _ (chartInvAmb_spec h3 hζ).2.2.1

theorem chartInvAmb_mem_surface (hN : N.ClosedOriented) {v : Fin N.V}
    (hL : N.linkCycleB v = true) (h3 : 3 ≤ N.deg v) {ζ : ℂ}
    (hζ : ‖ζ‖ < (√3 / 2) ^ N.coneExp v) : N.chartInvAmb v ζ ∈ N.surface :=
  starFace_mem_surface hN hL (chartInvAmb_mem h3 hζ)

theorem chartInv_pt (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (h3 : 3 ≤ N.deg v) {ζ : ℂ} (hζ : ‖ζ‖ < (√3 / 2) ^ N.coneExp v) :
    (N.chartInv hN v ζ).pt = N.chartInvAmb v ζ := by
  unfold Net.chartInv
  rw [dif_pos (chartInvAmb_mem_surface hN hL h3 hζ)]

end FixedSep
