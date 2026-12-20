import IdealPrime.Informal.Hull
import IdealPrime.Informal.ArmSixty
import IdealPrime.CuspPolygon

/-!
# §4 of the informal proof: two views of one pair, `q ≥ K`

Text: `neoconvex/top-level/ideal-prime-informal-proof-2026-11-05/review/corrected.md`, §4. G1 spec
`notes/g1-specs/2026-11-06-informal-design.md` §6 R2, approved with fixes.

The polygon `Q` is `b`, a `ConvexAround b M` (`0` strictly inside). Its strict corners `v_i` are enumerated in order
as `b (corner b M i)` (`corner`, strictly increasing, `corner (i + n) = corner i + M` with `n` the number of corners in a
period). The gaps `g_i` at `0` are the angle differences of consecutive corners.
-/

namespace IdealPrime

open Complex Finset FixedSep.ConvexTurn
open scoped Real

noncomputable section

open Classical

/-! ## The strict corners, in order -/

/-- The strict corners in one period. -/
def cornerSet (b : ℕ → ℂ) (M : ℕ) : Finset ℕ := (range M).filter (IsCorner b M)

/-- The corners of `[0, M)` in increasing order. -/
def cornerBase (b : ℕ → ℂ) (M x : ℕ) : ℕ :=
  if h : x < (cornerSet b M).card then (cornerSet b M).orderEmbOfFin rfl ⟨x, h⟩ else 0

/-- The `i`-th strict corner (the text's `v_i`), counting from the first one in `[0, M)`. -/
def corner (b : ℕ → ℂ) (M i : ℕ) : ℕ :=
  cornerBase b M (i % (cornerSet b M).card) + i / (cornerSet b M).card * M

theorem cornerBase_mem {b : ℕ → ℂ} {M x : ℕ} (hx : x < (cornerSet b M).card) : cornerBase b M x ∈ cornerSet b M := by
  rw [cornerBase, dif_pos hx]; exact Finset.orderEmbOfFin_mem _ _ _

theorem cornerBase_lt {b : ℕ → ℂ} {M x : ℕ} (hx : x < (cornerSet b M).card) : cornerBase b M x < M :=
  mem_range.1 (mem_filter.1 (cornerBase_mem hx)).1

theorem cornerBase_strict {b : ℕ → ℂ} {M x y : ℕ} (hxy : x < y) (hy : y < (cornerSet b M).card) :
    cornerBase b M x < cornerBase b M y := by
  rw [cornerBase, cornerBase, dif_pos (hxy.trans hy), dif_pos hy]
  exact ((cornerSet b M).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hxy)

theorem exists_cornerBase {b : ℕ → ℂ} {M k : ℕ} (hk : k ∈ cornerSet b M) :
    ∃ x < (cornerSet b M).card, cornerBase b M x = k := by
  have : k ∈ Set.range ((cornerSet b M).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hk
  obtain ⟨⟨x, hx⟩, e⟩ := this
  exact ⟨x, hx, by rw [cornerBase, dif_pos hx]; exact e⟩

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

theorem isCorner_add (k : ℕ) : IsCorner b M (k + M) ↔ IsCorner b M k := by
  simp only [IsCorner, show k + M + M - 1 = (k + M - 1) + M by have := hb.pos; omega,
    show k + M + 1 = (k + 1) + M by ring, hb.periodic]

theorem isCorner_add_mul (k a : ℕ) : IsCorner b M (k + a * M) ↔ IsCorner b M k := by
  induction a with
  | zero => simp
  | succ a ih => rw [show k + (a + 1) * M = (k + a * M) + M by ring, hb.isCorner_add, ih]

theorem isCorner_mod (k : ℕ) : IsCorner b M (k % M) ↔ IsCorner b M k := by
  conv_rhs => rw [← Nat.mod_add_div k M, show M * (k / M) = (k / M) * M by ring]
  rw [hb.isCorner_add_mul]

theorem mod_mem_cornerSet {k : ℕ} (hk : IsCorner b M k) : k % M ∈ cornerSet b M :=
  mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ hb.pos), (hb.isCorner_mod k).2 hk⟩

theorem ncorner_pos : 0 < (cornerSet b M).card := by
  obtain ⟨k, hk⟩ := hb.exists_corner
  exact card_pos.2 ⟨_, hb.mod_mem_cornerSet hk⟩

theorem corner_add (i : ℕ) : corner b M (i + (cornerSet b M).card) = corner b M i + M := by
  simp only [corner, Nat.add_mod_right, Nat.add_div_right _ hb.ncorner_pos]
  ring

theorem corner_strictMono : StrictMono (corner b M) := by
  have hn := hb.ncorner_pos
  refine strictMono_nat_of_lt_succ fun i => ?_
  simp only [corner]
  have h0 := cornerBase_lt (b := b) (M := M) (Nat.mod_lt i hn)
  by_cases h : i % (cornerSet b M).card + 1 < (cornerSet b M).card
  · have h1 := cornerBase_strict (b := b) (M := M) (show i % (cornerSet b M).card < i % (cornerSet b M).card + 1
      by omega) h
    set n := (cornerSet b M).card
    have e1 : (i + 1) % n = i % n + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega)]; exact Nat.mod_eq_of_lt h
    have e2 : (i + 1) / n = i / n := by
      have hk := Nat.mod_add_div (i + 1) n
      have hk' := Nat.mod_add_div i n
      rw [e1] at hk
      have : n * ((i + 1) / n) = n * (i / n) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hn this
    rw [e1, e2]
    omega
  · set n := (cornerSet b M).card
    have hi : i % n = n - 1 := by have := Nat.mod_lt i hn; omega
    have e1 : (i + 1) % n = 0 := by
      have hk := Nat.mod_add_div i n
      rw [hi] at hk
      rw [← hk, show n - 1 + n * (i / n) + 1 = n * (i / n + 1) by
        have : 1 ≤ n := hn
        zify [this]; ring, Nat.mul_mod_right]
    have e2 : (i + 1) / n = i / n + 1 := by
      have hk := Nat.mod_add_div (i + 1) n
      have hk' := Nat.mod_add_div i n
      rw [e1, zero_add] at hk
      rw [hi] at hk'
      have : n * ((i + 1) / n) = n * (i / n + 1) := by
        have : 1 ≤ n := hn
        zify [this] at hk hk' ⊢; linarith
      exact Nat.eq_of_mul_eq_mul_left hn this
    rw [e1, e2, add_mul, one_mul]
    omega

theorem corner_isCorner (i : ℕ) : IsCorner b M (corner b M i) := by
  rw [corner, hb.isCorner_add_mul]
  exact (mem_filter.1 (cornerBase_mem (Nat.mod_lt _ hb.ncorner_pos))).2

theorem exists_corner_eq {j : ℕ} (hj : IsCorner b M j) : ∃ i, corner b M i = j := by
  have hn := hb.ncorner_pos
  obtain ⟨x, hx, e⟩ := exists_cornerBase (hb.mod_mem_cornerSet hj)
  refine ⟨x + j / M * (cornerSet b M).card, ?_⟩
  rw [corner, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hx,
    zero_add, e]
  exact Nat.mod_add_div' j M

theorem nextCorner_corner (i : ℕ) : nextCorner b M (corner b M i) = corner b M (i + 1) := by
  rw [hb.nextCorner_eq]
  apply le_antisymm
  · exact hb.firstCorner_le (hb.corner_strictMono (Nat.lt_succ_self i)) (hb.corner_isCorner _)
  · obtain ⟨h1, h2⟩ := hb.firstCorner_spec (corner b M i + 1)
    obtain ⟨i', hi'⟩ := hb.exists_corner_eq h2
    rw [← hi'] at h1 ⊢
    have : i < i' := hb.corner_strictMono.lt_iff_lt.1 (by omega)
    exact hb.corner_strictMono.monotone this

/-- Sums over the corners of a period, reindexed by the enumeration. -/
theorem sum_corners_eq (F : ℕ → ℝ) :
    ∑ k ∈ cornerSet b M, F k = ∑ i ∈ range (cornerSet b M).card, F (corner b M i) := by
  have hn := hb.ncorner_pos
  have hlow : ∀ i < (cornerSet b M).card, corner b M i = cornerBase b M i := fun i hi => by
    rw [corner, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, zero_mul, add_zero]
  symm
  refine Finset.sum_bij (fun i _ => corner b M i) (fun i hi => ?_) (fun i hi i' hi' h => ?_) (fun k hk => ?_)
    (fun i _ => rfl)
  · show corner b M i ∈ _
    rw [hlow i (mem_range.1 hi)]; exact cornerBase_mem (mem_range.1 hi)
  · exact hb.corner_strictMono.injective h
  · obtain ⟨x, hx, e⟩ := exists_cornerBase hk
    exact ⟨x, mem_range.2 hx, by show corner b M x = k; rw [hlow x hx, e]⟩

end ConvexAround

/-! ## Inversion in the unit circle -/

theorem inv_eq_mul (z : ℂ) : inv z = ((1 / ‖z‖ ^ 2 : ℝ) : ℂ) * z := by
  rw [inv, div_eq_inv_mul]; push_cast; ring

theorem norm_inv_pt {z : ℂ} (hz : z ≠ 0) : ‖inv z‖ = 1 / ‖z‖ := by
  have := norm_pos_iff.2 hz
  rw [inv_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem inv_pt_ne_zero {z : ℂ} (hz : z ≠ 0) : inv z ≠ 0 := by
  intro h; have := norm_inv_pt hz; rw [h, norm_zero] at this
  have := norm_pos_iff.2 hz
  have : 0 < 1 / ‖z‖ := by positivity
  linarith

theorem inv_inv_pt (z : ℂ) : inv (inv z) = z := by
  by_cases hz : z = 0
  · simp [inv, hz]
  have := norm_pos_iff.2 hz
  have hc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast this.ne'
  rw [inv_eq_mul (inv z), norm_inv_pt hz, inv_eq_mul z]
  push_cast; field_simp

theorem cross_smul (r s : ℝ) (a c : ℂ) : cross ((r : ℂ) * a) ((s : ℂ) * c) = r * s * cross a c := by
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

theorem cross_inv (a c : ℂ) : cross (inv a) (inv c) = cross a c / (‖a‖ ^ 2 * ‖c‖ ^ 2) := by
  rw [inv_eq_mul, inv_eq_mul, cross_smul]; ring

theorem arg_inv_div {a c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) : arg (inv c / inv a) = arg (c / a) := by
  have h1 := norm_pos_iff.2 ha
  have h2 := norm_pos_iff.2 hc
  have e : inv c / inv a = ((‖a‖ ^ 2 / ‖c‖ ^ 2 : ℝ) : ℂ) * (c / a) := by
    rw [inv_eq_mul, inv_eq_mul]; push_cast; field_simp
  rw [e, arg_real_mul _ (by positivity)]

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

theorem div_polar (j j' : ℕ) :
    b j' / b j = ((‖b j'‖ / ‖b j‖ : ℝ) : ℂ) * cis (ang b j' - ang b j) := by
  have h0 := hb.ne_zero j
  have hn : (‖b j‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
  conv_lhs => rw [hb.polar_ang j', hb.polar_ang j]
  rw [cis_eq_exp, cis_eq_exp, cis_eq_exp]
  push_cast
  rw [sub_mul, Complex.exp_sub]
  field_simp

theorem arg_div_ang {j j' : ℕ} (h : j ≤ j') (hlt : ang b j' - ang b j < π) :
    arg (b j' / b j) = ang b j' - ang b j := by
  rw [hb.div_polar]
  exact arg_polar (div_pos (norm_pos_iff.2 (hb.ne_zero _)) (norm_pos_iff.2 (hb.ne_zero _)))
    (by linarith [hb.ang_mono h, Real.pi_pos]) hlt.le

theorem cang_add (i : ℕ) : ang b (corner b M (i + (cornerSet b M).card)) = ang b (corner b M i) + 2 * π := by
  rw [hb.corner_add, hb.ang_add_period]

/-- The gap of corner `i` (the text's `g_i`) is the angle to the next corner. -/
theorem gap_corner (i : ℕ) : gap b M (corner b M i) = ang b (corner b M (i + 1)) - ang b (corner b M i) := by
  rw [hb.gap_eq, hb.nextCorner_corner]

theorem gap_corner_mem (i : ℕ) :
    0 < ang b (corner b M (i + 1)) - ang b (corner b M i) ∧ ang b (corner b M (i + 1)) - ang b (corner b M i) < π := by
  rw [← hb.gap_corner]; exact hb.gap_mem (hb.corner_isCorner i)

/-- The text's `S = Σ sin (g_i / 2)`, over the enumerated corners. -/
theorem sinSum_eq : sinSum b M = ∑ i ∈ range (cornerSet b M).card,
    Real.sin ((ang b (corner b M (i + 1)) - ang b (corner b M i)) / 2) := by
  have e : sinSum b M = ∑ k ∈ cornerSet b M, Real.sin (gap b M k / 2) := rfl
  rw [e, hb.sum_corners_eq]
  exact sum_congr rfl fun i _ => by rw [hb.gap_corner]

/-- The inverses `v_i / |v_i|²` of the strict corners. -/
def icorner (b : ℕ → ℂ) (M i : ℕ) : ℂ := inv (b (corner b M i))

/-- The inverted corners are around `0` in the same order. -/
theorem star_icorner : StarAround (icorner b M) (cornerSet b M).card := by
  refine ⟨hb.ncorner_pos, fun i => by simp only [icorner, hb.corner_add, hb.periodic], fun i => ?_, ?_⟩
  · rw [orient_zero, icorner, icorner, cross_inv]
    have h := hb.side_cross_pos (corner b M i)
    rw [hb.nextCorner_corner] at h
    have := norm_pos_iff.2 (hb.ne_zero (corner b M i))
    have := norm_pos_iff.2 (hb.ne_zero (corner b M (i + 1)))
    positivity
  · rw [sum_congr rfl fun i _ => by
      rw [icorner, icorner, arg_inv_div (hb.ne_zero _) (hb.ne_zero _),
        hb.arg_div_ang (hb.corner_strictMono (Nat.lt_succ_self i)).le (hb.gap_corner_mem i).2],
      sum_range_sub (fun i => ang b (corner b M i))]
    have := hb.cang_add 0
    rw [zero_add] at this
    rw [this]; ring

end ConvexAround

/-! ## Caps: a convex chain inside a cap is no longer than the cap's arc

The text's Step 1: "the convex cap bounded by the new chain and the chord `uw` lies inside the old cap bounded by the
original chain and `uw`. Perimeter monotonicity, after subtracting the common chord, shows that the new chain is no
longer." Both caps are closed polygons `loopK` (a chain closed by its chord); `perim_mono` compares them around a
common inner point, the centroid of three non-collinear vertices of the inner one. -/

/-- The polygon `c` reflected and scaled by `q`, enumerated backwards (copy of LemmaA's enumeration `m (j+1) − j`, as
the §6 G1 audit asked). -/
noncomputable def reflectPoly_i (c : ℕ → ℂ) (m : ℕ) (q : ℝ) (j : ℕ) : ℂ := (q : ℂ) * starRingEnd ℂ (c (m * (j + 1) - j))

theorem norm_sq_re_i (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem orient_eq_cross3 (x y z : ℂ) : orient x y z = cross x y + cross y z + cross z x := by
  simp only [orient, cross, Complex.sub_re, Complex.sub_im]; ring

/-- Inversion of three collinear points `P + λ e`: the sign of the turn is `cross P e · (λ₂ − λ₁)(λ₃ − λ₂)(λ₃ − λ₁)`
(the line inverts to a circle through `0`, the points stay in order on it). -/
theorem orient_inv_line (P e : ℂ) (l₁ l₂ l₃ : ℝ) (h₁ : P + (l₁ : ℂ) * e ≠ 0) (h₂ : P + (l₂ : ℂ) * e ≠ 0)
    (h₃ : P + (l₃ : ℂ) * e ≠ 0) :
    orient (inv (P + (l₁ : ℂ) * e)) (inv (P + (l₂ : ℂ) * e)) (inv (P + (l₃ : ℂ) * e)) *
      (‖P + (l₁ : ℂ) * e‖ ^ 2 * ‖P + (l₂ : ℂ) * e‖ ^ 2 * ‖P + (l₃ : ℂ) * e‖ ^ 2) =
      cross P e * ((l₂ - l₁) * (l₃ - l₂) * (l₃ - l₁)) * ‖e‖ ^ 2 := by
  have n₁ : ‖P + (l₁ : ℂ) * e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h₁)
  have n₂ : ‖P + (l₂ : ℂ) * e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h₂)
  have n₃ : ‖P + (l₃ : ℂ) * e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h₃)
  rw [orient_eq_cross3, cross_inv, cross_inv, cross_inv]
  have key : ∀ (x y z A B C : ℝ), A ≠ 0 → B ≠ 0 → C ≠ 0 →
      (x / (A * B) + y / (B * C) + z / (C * A)) * (A * B * C) = x * C + y * A + z * B := by
    intro x y z A B C hA hB hC; field_simp
  rw [key _ _ _ _ _ _ n₁ n₂ n₃, norm_sq_re_i, norm_sq_re_i, norm_sq_re_i, norm_sq_re_i]
  simp only [cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The centroid of three non-collinear points weakly left of a side is strictly left of it. -/
theorem orient_centroid_pos {E E' x₁ x₂ x₃ : ℂ} (hE : E ≠ E') (h₁ : 0 ≤ orient E E' x₁) (h₂ : 0 ≤ orient E E' x₂)
    (h₃ : 0 ≤ orient E E' x₃) (hx : 0 < orient x₁ x₂ x₃) :
    0 < orient E E' (((1 / 3 : ℝ) : ℂ) * (x₁ + x₂ + x₃)) := by
  have e : orient E E' (((1 / 3 : ℝ) : ℂ) * (x₁ + x₂ + x₃)) =
      (orient E E' x₁ + orient E E' x₂ + orient E E' x₃) / 3 := by
    simp only [orient, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im]; ring
  rw [e]
  by_contra hc; push Not at hc
  have z₁ : orient E E' x₁ = 0 := by linarith
  have z₂ : orient E E' x₂ = 0 := by linarith
  have z₃ : orient E E' x₃ = 0 := by linarith
  set d := E' - E
  have key : (d.re ^ 2 + d.im ^ 2) * orient x₁ x₂ x₃ =
      (d.re * (x₂ - x₁).re + d.im * (x₂ - x₁).im) * (orient E E' x₃ - orient E E' x₁) -
      (orient E E' x₂ - orient E E' x₁) * (d.re * (x₃ - x₁).re + d.im * (x₃ - x₁).im) := by
    simp only [d, orient, Complex.sub_re, Complex.sub_im]; ring
  rw [z₁, z₂, z₃] at key
  have hd : d.re ^ 2 + d.im ^ 2 ≠ 0 := by
    intro h
    have h1 : d.re = 0 := by nlinarith [sq_nonneg d.re, sq_nonneg d.im]
    have h2 : d.im = 0 := by nlinarith [sq_nonneg d.re, sq_nonneg d.im]
    have : d = 0 := Complex.ext (h1.trans Complex.zero_re.symm) (h2.trans Complex.zero_im.symm)
    exact hE (sub_eq_zero.1 this).symm
  have : orient x₁ x₂ x₃ = 0 := by
    have := mul_eq_zero.1 (show (d.re ^ 2 + d.im ^ 2) * orient x₁ x₂ x₃ = 0 by rw [key]; ring)
    tauto
  linarith

theorem contains_comb {c : ℕ → ℂ} {m : ℕ} {x y : ℂ} (hx : Contains c m x) (hy : Contains c m y) {μ : ℝ}
    (h0 : 0 ≤ μ) (h1 : μ ≤ 1) : Contains c m (x + (μ : ℂ) * (y - x)) := fun j => by
  rw [orient_affine]; have := hx j; have := hy j; nlinarith

/-- The closed polygon `f a, f (a+1), …, f (a + len)`, of period `len + 1`: a chain closed by its chord. -/
def loopK (f : ℕ → ℂ) (a len j : ℕ) : ℂ := f (a + j % (len + 1))

theorem loopK_low (f : ℕ → ℂ) {a len r : ℕ} (hr : r ≤ len) : loopK f a len r = f (a + r) := by
  simp only [loopK, Nat.mod_eq_of_lt (show r < len + 1 by omega)]

theorem loopK_per (f : ℕ → ℂ) (a len j : ℕ) : loopK f a len (j + (len + 1)) = loopK f a len j := by
  simp only [loopK, Nat.add_mod_right]

theorem loopK_vertex (f : ℕ → ℂ) (a len j : ℕ) : ∃ x ≤ len, loopK f a len j = f (a + x) :=
  ⟨j % (len + 1), Nat.lt_succ_iff.1 (Nat.mod_lt _ (by omega)), rfl⟩

/-- Each side of `loopK` is a side of the chain or the closing chord. -/
theorem loopK_edge (f : ℕ → ℂ) (a len e : ℕ) :
    (∃ u < len, loopK f a len e = f (a + u) ∧ loopK f a len (e + 1) = f (a + u + 1)) ∨
      (loopK f a len e = f (a + len) ∧ loopK f a len (e + 1) = f a) := by
  have hr := Nat.mod_lt e (show 0 < len + 1 by omega)
  have hs : (e + 1) % (len + 1) = (e % (len + 1) + 1) % (len + 1) := ((Nat.mod_modEq e _).add_right 1).symm
  rcases Nat.lt_or_ge (e % (len + 1)) len with h | h
  · left
    refine ⟨e % (len + 1), h, rfl, ?_⟩
    simp only [loopK, hs, Nat.mod_eq_of_lt (show e % (len + 1) + 1 < len + 1 by omega), add_assoc]
  · right
    have h1 : e % (len + 1) = len := by omega
    refine ⟨by simp only [loopK, h1], ?_⟩
    simp only [loopK, hs, h1, Nat.mod_self, add_zero]

theorem perim_loopK (f : ℕ → ℂ) (a len : ℕ) :
    perim (loopK f a len) (len + 1) = arcLen f a (a + len) + ‖f a - f (a + len)‖ := by
  rw [perim, sum_range_succ, show loopK f a len (len + 1) = f a by simp only [loopK, Nat.mod_self, add_zero],
    loopK_low f le_rfl, arcLen, sum_Ico_eq_sum_range, show a + len - a = len by omega]
  congr 1
  exact sum_congr rfl fun k hk => by
    rw [loopK_low f (show k + 1 ≤ len by simp at hk; omega), loopK_low f (show k ≤ len by simp at hk; omega),
      add_assoc]

/-- A chain whose ordered triples all turn left closes to a convex polygon. -/
theorem loopK_convex {f : ℕ → ℂ} {a len : ℕ}
    (htri : ∀ x y z, x ≤ y → y ≤ z → z ≤ len → 0 ≤ orient (f (a + x)) (f (a + y)) (f (a + z))) (e j : ℕ) :
    0 ≤ orient (loopK f a len e) (loopK f a len (e + 1)) (loopK f a len j) := by
  obtain ⟨z, hz, hj⟩ := loopK_vertex f a len j
  rw [hj]
  rcases loopK_edge f a len e with ⟨u, hu, h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    rcases Nat.lt_or_ge u z with h | h
    · rw [add_assoc]; exact htri u (u + 1) z (by omega) h hz
    · rw [orient_cycle, add_assoc]; exact htri z u (u + 1) h (by omega) (by omega)
  · rw [h1, h2, orient_cycle, orient_cycle]
    have := htri 0 z len (Nat.zero_le _) hz le_rfl
    rwa [add_zero] at this

theorem loopK_inj {f : ℕ → ℂ} {a len : ℕ} (hf : ∀ x y, x < y → y ≤ len → f (a + x) ≠ f (a + y)) :
    ∀ s t, s < t → t < s + (len + 1) → loopK f a len s ≠ loopK f a len t := by
  intro s t hst hts he
  have hne : s % (len + 1) ≠ t % (len + 1) := by
    intro h
    have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm)
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  have hs := Nat.mod_lt s (show 0 < len + 1 by omega)
  have ht := Nat.mod_lt t (show 0 < len + 1 by omega)
  simp only [loopK] at he
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hf _ _ h (by omega) he
  · exact hf _ _ h (by omega) he.symm

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

/-- Three vertices in order within an angle below `π` turn left (the middle one is beyond the chord: the chord point at
its angle lies in `Q`, so no farther out, `le_norm_bd`). -/
theorem triple_span {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) (hspan : ang b l - ang b i < π) :
    0 ≤ orient (b i) (b j) (b l) := by
  have hpi := Real.pi_pos
  rcases Nat.eq_or_lt_of_le hij with h | h
  · subst h; simp [orient]
  have hm1 := hb.ang_mono hij
  have hm2 := hb.ang_mono hjl
  have hlt := hb.ang_strictMono (h.trans_le hjl)
  have hX : 0 < (cross (b i) (b l)) := by
    rw [hb.cross_vert]
    exact mul_pos (mul_pos (norm_pos_iff.2 (hb.ne_zero _)) (norm_pos_iff.2 (hb.ne_zero _)))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) hspan)
  have hα : 0 ≤ cross (b j) (b l) := by
    rw [hb.cross_vert]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hβ : 0 ≤ cross (b i) (b j) := by
    rw [hb.cross_vert]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hid : ((cross (b i) (b l)) : ℂ) * b j = (cross (b j) (b l) : ℂ) * b i + (cross (b i) (b j) : ℂ) * b l := by
    apply Complex.ext <;> simp only [cross, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im] <;> ring
  set S := cross (b i) (b j) + cross (b j) (b l)
  have hS : 0 < S := by
    rcases (add_nonneg hβ hα).lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have e1 : cross (b j) (b l) = 0 := by linarith
      have e2 : cross (b i) (b j) = 0 := by linarith
      rw [e1, e2] at hid
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at hid
      exact hb.ne_zero j ((mul_eq_zero.1 hid).resolve_left (by exact_mod_cast hX.ne'))
  have hor : orient (b i) (b j) (b l) = S - (cross (b i) (b l)) := by
    rw [orient_eq_cross3]; simp only [S, cross]; ring
  -- the chord point at the angle of `b j`
  have hχ : Contains b M (b i + ((cross (b i) (b j) / S : ℝ) : ℂ) * (b l - b i)) :=
    contains_comb (hb.contains_vertex i) (hb.contains_vertex l) (div_nonneg hβ hS.le)
      ((div_le_one hS).2 (by linarith))
  have he : b i + ((cross (b i) (b j) / S : ℝ) : ℂ) * (b l - b i) = ((((cross (b i) (b l)) / S) * ‖b j‖ : ℝ) : ℂ) * cis (ang b j) := by
    have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
    rw [show ((((cross (b i) (b l)) / S) * ‖b j‖ : ℝ) : ℂ) * cis (ang b j) = (((cross (b i) (b l)) / S : ℝ) : ℂ) * b j by
      conv_rhs => rw [hb.polar_ang j]
      push_cast; ring]
    have : (((cross (b i) (b l)) / S : ℝ) : ℂ) * b j = ((1 / S : ℝ) : ℂ) * (((cross (b i) (b l)) : ℂ) * b j) := by push_cast; ring
    have hS' : (S : ℂ) = (cross (b i) (b j) : ℂ) + (cross (b j) (b l) : ℂ) := by simp only [S]; push_cast; ring
    rw [this, hid]
    push_cast
    field_simp
    rw [hS']; ring
  rw [he] at hχ
  have hle := hb.le_norm_bd (hb.ang_zero_le j) (by positivity) hχ
  rw [hb.bd_ang] at hle
  have hn := norm_pos_iff.2 (hb.ne_zero j)
  have : (cross (b i) (b l)) / S ≤ 1 := by
    by_contra hc; push Not at hc
    nlinarith
  rw [div_le_one hS] at this
  linarith

/-- **The cap comparison** (§4, Step 1). A chain `f s, …, f (s + len)` (`len ≥ 2`) from `b a` to `b c`, every ordered
triple turning left and the first, second and last strictly, inside `Q`, is no longer than `Q`'s arc from `a` to `c`
when that arc subtends less than `π`. -/
theorem cap_mono {f : ℕ → ℂ} {a c s len : ℕ} (hlen : 2 ≤ len)
    (htri : ∀ x y z, x ≤ y → y ≤ z → z ≤ len → 0 ≤ orient (f (s + x)) (f (s + y)) (f (s + z)))
    (hstrict : 0 < orient (f s) (f (s + 1)) (f (s + len)))
    (hinj : ∀ x y, x < y → y ≤ len → f (s + x) ≠ f (s + y))
    (hin : ∀ x ≤ len, Contains b M (f (s + x)))
    (h0 : f s = b a) (hl : f (s + len) = b c) (hac : a < c) (hcM : c < a + M) (hspan : ang b c - ang b a < π) :
    arcLen f s (s + len) ≤ arcLen b a c := by
  set A := loopK f s len
  set B := loopK b a (c - a)
  have hca : a + (c - a) = c := by omega
  have hBtri : ∀ x y z, x ≤ y → y ≤ z → z ≤ c - a → 0 ≤ orient (b (a + x)) (b (a + y)) (b (a + z)) :=
    fun x y z h1 h2 h3 => hb.triple_span (by omega) (by omega)
      (lt_of_le_of_lt (by linarith [hb.ang_mono (show a + z ≤ c by omega), hb.ang_mono (show a ≤ a + x by omega)])
        hspan)
  have hAcv := loopK_convex htri
  have hBcv := loopK_convex hBtri
  have hAinj := loopK_inj hinj
  have hBinj : ∀ s t, s < t → t < s + (c - a + 1) → B s ≠ B t :=
    loopK_inj fun x y hxy hy => hb.inj (by omega) (by omega)
  have hA0 : A 0 = f s := by show loopK f s len 0 = f s; rw [loopK_low f (Nat.zero_le _), add_zero]
  have hA1 : A 1 = f (s + 1) := loopK_low f (by omega)
  have hAl : A len = f (s + len) := loopK_low f le_rfl
  set y := ((1 / 3 : ℝ) : ℂ) * (f s + f (s + 1) + f (s + len))
  -- the vertices of `A` lie in `B`
  have hAB : ∀ x ≤ len, Contains B (c - a + 1) (f (s + x)) := by
    intro x hx e
    rcases loopK_edge b a (c - a) e with ⟨u, hu, h1, h2⟩ | ⟨h1, h2⟩
    · simp only [B]; rw [h1, h2]; exact hin x hx (a + u)
    · simp only [B]; rw [h1, h2, hca, ← hl, ← h0, orient_cycle, orient_cycle]
      have := htri 0 x len (Nat.zero_le _) hx le_rfl
      rwa [add_zero] at this
  have hyA : ∀ e, 0 < orient (A e) (A (e + 1)) y := fun e => by
    refine orient_centroid_pos (hAinj e (e + 1) (by omega) (by omega)) ?_ ?_ ?_ hstrict
    · rw [← hA0]; exact hAcv e 0
    · rw [← hA1]; exact hAcv e 1
    · rw [← hAl]; exact hAcv e len
  have hyB : ∀ e, 0 < orient (B e) (B (e + 1)) y := fun e =>
    orient_centroid_pos (hBinj e (e + 1) (by omega) (by omega)) (hAB 0 (by omega) e) (hAB 1 (by omega) e)
      (hAB len le_rfl e) hstrict
  have hAa := around_of_loop y (by omega) (loopK_per f s len) hyA hAcv hAinj
  have hBa := around_of_loop y (by omega) (loopK_per b a (c - a)) hyB hBcv hBinj
  have hcont : ∀ j, Contains (fun k => B k - y) (c - a + 1) (A j - y) := fun j => by
    rw [contains_sub]
    obtain ⟨x, hx, e⟩ := loopK_vertex f s len j
    simp only [A]; rw [e]; exact hAB x hx
  have := perim_mono hBa hAa hcont
  rw [perim_sub, perim_sub, perim_loopK, perim_loopK, hca, h0, hl] at this
  linarith

end ConvexAround


/-! ## Lemma 4.2, Step 1: `G ≥ S²/9`

The exit point of the ray through an inverted corner on an edge `P Q` of `W` is `P + λ (Q - P)` with
`λ = cross P X / (cross P X + cross X Q)` (`exitLam`). -/

theorem cross_four (A B X Y : ℂ) :
    cross A X * cross Y B - cross A Y * cross X B = -(cross A B * cross X Y) := by
  simp only [cross]; ring

theorem cross_comb (A B X : ℂ) :
    ((cross X B : ℝ) : ℂ) * A + ((cross A X : ℝ) : ℂ) * B = ((cross A B : ℝ) : ℂ) * X := by
  apply Complex.ext <;> simp [cross] <;> ring

theorem cross_self' (A : ℂ) : cross A A = 0 := by simp only [cross]; ring

theorem inv_eq_inv_conj (z : ℂ) : inv z = (starRingEnd ℂ z)⁻¹ := by
  by_cases hz : z = 0
  · simp [inv, hz]
  rw [inv, Complex.inv_def, Complex.conj_conj, Complex.normSq_conj, Complex.normSq_eq_norm_sq,
    div_eq_mul_inv]
  push_cast; ring

theorem norm_inv_sub {a c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) :
    ‖inv a - inv c‖ = ‖a - c‖ / (‖a‖ * ‖c‖) := by
  have ha' : starRingEnd ℂ a ≠ 0 := by simpa using ha
  have hc' : starRingEnd ℂ c ≠ 0 := by simpa using hc
  rw [inv_eq_inv_conj, inv_eq_inv_conj, inv_sub_inv ha' hc', norm_div, norm_mul, ← map_sub,
    Complex.norm_conj, Complex.norm_conj, Complex.norm_conj, norm_sub_rev]

theorem inv_real_mul {t : ℝ} (ht : 0 < t) (z : ℂ) : inv ((t : ℂ) * z) = ((1 / t : ℝ) : ℂ) * inv z := by
  by_cases hz : z = 0
  · simp [hz, inv]
  have := norm_pos_iff.2 hz
  rw [inv_eq_mul, inv_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast; field_simp

/-- Where the ray through `X` meets the line `P Q`: `exitPt P Q X = P + exitLam (Q - P)`. -/
def exitLam (P Q X : ℂ) : ℝ := cross P X / (cross P X + cross X Q)

def exitPt (P Q X : ℂ) : ℂ := P + (exitLam P Q X : ℂ) * (Q - P)

theorem exitPt_eq {P Q X : ℂ} (h : 0 < cross P X + cross X Q) :
    exitPt P Q X = ((cross P Q / (cross P X + cross X Q) : ℝ) : ℂ) * X := by
  have e := cross_comb P Q X
  have hd : ((cross P X + cross X Q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [exitPt, exitLam]
  push_cast at hd e ⊢
  field_simp
  linear_combination e

theorem exitLam_left (P Q : ℂ) : exitLam P Q P = 0 := by
  simp [exitLam, cross_self']

theorem exitLam_right {P Q : ℂ} (h : cross P Q ≠ 0) : exitLam P Q Q = 1 := by
  simp [exitLam, cross_self', h]

theorem exitLam_lt {P Q X Y : ℂ} (hPQ : 0 < cross P Q) (hX : 0 < cross P X + cross X Q)
    (hY : 0 < cross P Y + cross Y Q) (hXY : 0 < cross X Y) : exitLam P Q X < exitLam P Q Y := by
  simp only [exitLam]
  rw [div_lt_div_iff₀ hX hY]
  have := cross_four P Q X Y
  nlinarith [mul_pos hPQ hXY]

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

theorem icorner_cross (i j : ℕ) : cross (icorner b M i) (icorner b M j) =
    Real.sin (ang b (corner b M j) - ang b (corner b M i)) / (‖b (corner b M i)‖ * ‖b (corner b M j)‖) := by
  have h1 := norm_pos_iff.2 (hb.ne_zero (corner b M i))
  have h2 := norm_pos_iff.2 (hb.ne_zero (corner b M j))
  rw [icorner, icorner, cross_inv, hb.cross_vert]
  field_simp

theorem icorner_cross_nonneg {i j : ℕ} (h : i ≤ j) (hs : ang b (corner b M j) - ang b (corner b M i) < π) :
    0 ≤ cross (icorner b M i) (icorner b M j) := by
  rw [hb.icorner_cross]
  have := hb.ang_mono (hb.corner_strictMono.monotone h)
  exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hs.le) (by positivity)

theorem icorner_cross_pos {i j : ℕ} (h : i < j) (hs : ang b (corner b M j) - ang b (corner b M i) < π) :
    0 < cross (icorner b M i) (icorner b M j) := by
  rw [hb.icorner_cross]
  have := hb.ang_strictMono (hb.corner_strictMono h)
  have h1 := norm_pos_iff.2 (hb.ne_zero (corner b M i))
  have h2 := norm_pos_iff.2 (hb.ne_zero (corner b M j))
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) hs) (by positivity)

/-- Two inverted corners less than a period apart, turning left at `0`, are less than `π` apart. -/
theorem span_of_cross {i j : ℕ} (hij : i < j) (hjn : j < i + (cornerSet b M).card)
    (hc : 0 < cross (icorner b M i) (icorner b M j)) :
    ang b (corner b M j) - ang b (corner b M i) < π := by
  rw [hb.icorner_cross] at hc
  have h1 := norm_pos_iff.2 (hb.ne_zero (corner b M i))
  have h2 := norm_pos_iff.2 (hb.ne_zero (corner b M j))
  have hs : 0 < Real.sin (ang b (corner b M j) - ang b (corner b M i)) := by
    by_contra h; push_neg at h
    have : Real.sin (ang b (corner b M j) - ang b (corner b M i)) / (‖b (corner b M i)‖ * ‖b (corner b M j)‖) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg h (by positivity)
    linarith
  have hlt := hb.ang_strictMono (hb.corner_strictMono hjn)
  rw [hb.cang_add] at hlt
  by_contra hge; push_neg at hge
  have h3 := Real.sin_nonneg_of_nonneg_of_le_pi (x := ang b (corner b M j) - ang b (corner b M i) - π)
    (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at h3
  linarith


/-! ### One edge of `W`

An edge of the hull `W` joins inverted corners `P = p s` and `Q = p (s + len)`; the corners `s + x` between them lie
in the angle `P 0 Q`, below `π`, and on `0`'s side of `P Q` (`hin`). -/

theorem edge_ab {s len x : ℕ} (hlen : 1 ≤ len) (hx : x ≤ len)
    (hspan : ang b (corner b M (s + len)) - ang b (corner b M s) < π)
    (hin : 0 ≤ orient (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x))) :
    0 < cross (icorner b M s) (icorner b M (s + x)) + cross (icorner b M (s + x)) (icorner b M (s + len)) ∧
      cross (icorner b M s) (icorner b M (s + x)) + cross (icorner b M (s + x)) (icorner b M (s + len)) ≤
        cross (icorner b M s) (icorner b M (s + len)) := by
  have m1 := hb.ang_mono (hb.corner_strictMono.monotone (show s ≤ s + x by omega))
  have m2 := hb.ang_mono (hb.corner_strictMono.monotone (show s + x ≤ s + len by omega))
  have ha := hb.icorner_cross_nonneg (show s ≤ s + x by omega) (by linarith)
  have hb' := hb.icorner_cross_nonneg (show s + x ≤ s + len by omega) (by linarith)
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos x with h | h
    · subst h
      simp only [add_zero, cross_self', zero_add]
      exact hb.icorner_cross_pos (show s < s + len by omega) hspan
    · have := hb.icorner_cross_pos (show s < s + x by omega) (by linarith)
      linarith
  · rw [orient_eq_cross3] at hin
    have e1 : cross (icorner b M (s + len)) (icorner b M (s + x)) =
        -cross (icorner b M (s + x)) (icorner b M (s + len)) := by simp only [cross]; ring
    have e2 : cross (icorner b M (s + x)) (icorner b M s) = -cross (icorner b M s) (icorner b M (s + x)) := by
      simp only [cross]; ring
    linarith

/-- The text's `v_i' = w_i / |w_i|²` lies on the segment `(0, v_i]`. -/
theorem edge_point {s len x : ℕ} (hlen : 1 ≤ len) (hx : x ≤ len)
    (hspan : ang b (corner b M (s + len)) - ang b (corner b M s) < π)
    (hin : 0 ≤ orient (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x))) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧
      inv (exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x))) =
        (μ : ℂ) * b (corner b M (s + x)) := by
  obtain ⟨h1, h2⟩ := hb.edge_ab hlen hx hspan hin
  have hPQ : 0 < cross (icorner b M s) (icorner b M (s + len)) := by linarith
  refine ⟨_, div_pos h1 hPQ, (div_le_one hPQ).2 h2, ?_⟩
  rw [exitPt_eq h1, inv_real_mul (div_pos hPQ h1), one_div_div]
  conv_lhs => arg 2; rw [icorner, inv_inv_pt]

theorem edge_ne {s len x : ℕ} (hlen : 1 ≤ len) (hx : x ≤ len)
    (hspan : ang b (corner b M (s + len)) - ang b (corner b M s) < π)
    (hin : 0 ≤ orient (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x))) :
    exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x)) ≠ 0 := by
  obtain ⟨h1, h2⟩ := hb.edge_ab hlen hx hspan hin
  have hPQ : 0 < cross (icorner b M s) (icorner b M (s + len)) := by linarith
  rw [exitPt_eq h1]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (div_pos hPQ h1).ne') (inv_pt_ne_zero (hb.ne_zero _))

theorem edge_lam_lt {s len x y : ℕ} (hlen : 1 ≤ len) (hxy : x < y) (hy : y ≤ len)
    (hspan : ang b (corner b M (s + len)) - ang b (corner b M s) < π)
    (hin : ∀ x ≤ len, 0 ≤ orient (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x))) :
    exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x)) <
      exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + y)) := by
  have m1 := hb.ang_mono (hb.corner_strictMono.monotone (show s ≤ s + x by omega))
  have m2 := hb.ang_mono (hb.corner_strictMono.monotone (show s + y ≤ s + len by omega))
  exact exitLam_lt (hb.icorner_cross_pos (show s < s + len by omega) hspan)
    (hb.edge_ab hlen (by omega) hspan (hin x (by omega))).1 (hb.edge_ab hlen hy hspan (hin y hy)).1
    (hb.icorner_cross_pos (show s + x < s + y by omega) (by linarith))

/-- The exit points along one edge of `W` add up to the edge. -/
theorem edge_sum_w {s len : ℕ} (hlen : 1 ≤ len)
    (hspan : ang b (corner b M (s + len)) - ang b (corner b M s) < π)
    (hin : ∀ x ≤ len, 0 ≤ orient (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x))) :
    ∑ x ∈ range len, ‖exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + (x + 1))) -
      exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x))‖ =
      ‖icorner b M (s + len) - icorner b M s‖ := by
  have hPQ := hb.icorner_cross_pos (show s < s + len by omega) hspan
  have e : ∀ x ∈ range len,
      ‖exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + (x + 1))) -
        exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x))‖ =
      (exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + (x + 1))) -
        exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x))) *
        ‖icorner b M (s + len) - icorner b M s‖ := fun x hx => by
    have hl := hb.edge_lam_lt hlen (Nat.lt_succ_self x) (mem_range.1 hx) hspan hin
    rw [exitPt, exitPt, show ∀ (P Q : ℂ) (u v : ℝ), (P + (u : ℂ) * (Q - P)) - (P + (v : ℂ) * (Q - P)) =
      ((u - v : ℝ) : ℂ) * (Q - P) from fun P Q u v => by push_cast; ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [sum_congr rfl e, ← sum_mul,
    sum_range_sub (fun x => exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x)))]
  simp only [add_zero, exitLam_left, exitLam_right hPQ.ne', sub_zero, one_mul]

/-- The cosine rule on one step: `x_i ≥ 2 sin (g_i / 2)`, in the form `2 sin (g_i/2) ≤ √|v_i' - v_{i+1}'| ·
√|w_i - w_{i+1}|` (since `|w_i - w_{i+1}| = |v_i' - v_{i+1}'| / (|v_i'| |v_{i+1}'|)`). -/
theorem edge_chord {s len x : ℕ} (hlen : 1 ≤ len) (hx : x < len)
    (hspan : ang b (corner b M (s + len)) - ang b (corner b M s) < π)
    (hin : ∀ x ≤ len, 0 ≤ orient (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x))) :
    2 * Real.sin ((ang b (corner b M (s + (x + 1))) - ang b (corner b M (s + x))) / 2) ≤
      Real.sqrt ‖inv (exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + (x + 1)))) -
        inv (exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x)))‖ *
      Real.sqrt ‖exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + (x + 1))) -
        exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x))‖ := by
  obtain ⟨μ, hμ0, -, hv⟩ := hb.edge_point hlen hx.le hspan (hin x hx.le)
  obtain ⟨μ', hμ0', -, hv'⟩ := hb.edge_point hlen hx hspan (hin (x + 1) hx)
  have hr : 0 < μ * ‖b (corner b M (s + x))‖ := mul_pos hμ0 (norm_pos_iff.2 (hb.ne_zero _))
  have hr' : 0 < μ' * ‖b (corner b M (s + (x + 1)))‖ := mul_pos hμ0' (norm_pos_iff.2 (hb.ne_zero _))
  have ev : inv (exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x))) =
      ((μ * ‖b (corner b M (s + x))‖ : ℝ) : ℂ) * cis (ang b (corner b M (s + x))) := by
    rw [hv]; conv_lhs => rw [hb.polar_ang (corner b M (s + x))]
    push_cast; ring
  have ev' : inv (exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + (x + 1)))) =
      ((μ' * ‖b (corner b M (s + (x + 1)))‖ : ℝ) : ℂ) * cis (ang b (corner b M (s + (x + 1)))) := by
    rw [hv']; conv_lhs => rw [hb.polar_ang (corner b M (s + (x + 1)))]
    push_cast; ring
  have hg := hb.gap_corner_mem (s + x)
  rw [show s + x + 1 = s + (x + 1) by ring] at hg
  have hs : 0 ≤ Real.sin ((ang b (corner b M (s + (x + 1))) - ang b (corner b M (s + x))) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hch := chord_ge hr.le hr'.le hs
  rw [← ev, ← ev'] at hch
  have hn : ‖inv (exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x)))‖ =
      μ * ‖b (corner b M (s + x))‖ := by
    rw [ev, norm_mul, norm_cis, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
  have hn' : ‖inv (exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + (x + 1))))‖ =
      μ' * ‖b (corner b M (s + (x + 1)))‖ := by
    rw [ev', norm_mul, norm_cis, Complex.norm_real, Real.norm_of_nonneg hr'.le, mul_one]
  have hz := norm_pos_iff.1 (hn ▸ hr)
  have hz' := norm_pos_iff.1 (hn' ▸ hr')
  have hD := norm_inv_sub hz' hz
  rw [inv_inv_pt, inv_inv_pt, hn, hn'] at hD
  rw [hD, ← Real.sqrt_mul (norm_nonneg _)]
  set d := ‖inv (exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + (x + 1)))) -
    inv (exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x)))‖
  set r := μ * ‖b (corner b M (s + x))‖
  set r' := μ' * ‖b (corner b M (s + (x + 1)))‖
  have hd : 0 ≤ d := norm_nonneg _
  have hq : Real.sqrt (r * r') ^ 2 = r * r' := Real.sq_sqrt (by positivity)
  have hsq : 0 < Real.sqrt (r * r') := Real.sqrt_pos.2 (by positivity)
  rw [show d * (d / (r' * r)) = (d / Real.sqrt (r * r')) ^ 2 by rw [div_pow, hq]; field_simp,
    Real.sqrt_sq (by positivity), le_div_iff₀ hsq]
  exact hch

/-- The new chain on one edge is no longer than the old one: the text's cap comparison, `cap_mono`, for the points
`v_i'` of one edge of `W`. -/
theorem edge_sum_v {s len : ℕ} (hlen : 1 ≤ len) (hn : len < (cornerSet b M).card)
    (hspan : ang b (corner b M (s + len)) - ang b (corner b M s) < π)
    (hin : ∀ x ≤ len, 0 ≤ orient (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x))) :
    ∑ x ∈ range len, ‖inv (exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + (x + 1)))) -
      inv (exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x)))‖ ≤
      arcLen b (corner b M s) (corner b M (s + len)) := by
  set f : ℕ → ℂ := fun i => inv (exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M i)) with hf
  have hPQ := hb.icorner_cross_pos (show s < s + len by omega) hspan
  have h0 : f s = b (corner b M s) := by
    simp only [f, exitPt, exitLam_left, Complex.ofReal_zero, zero_mul, add_zero, icorner, inv_inv_pt]
  have hl : f (s + len) = b (corner b M (s + len)) := by
    simp only [f, exitPt, exitLam_right hPQ.ne']
    simp only [Complex.ofReal_one, one_mul, add_sub_cancel, icorner, inv_inv_pt]
  show ∑ x ∈ range len, ‖f (s + (x + 1)) - f (s + x)‖ ≤ _
  rcases Nat.lt_or_ge len 2 with h | h
  · obtain rfl : len = 1 := by omega
    simp only [sum_range_one, zero_add, add_zero]
    rw [hl, h0]
    exact norm_sub_le_arcLen b (hb.corner_strictMono.monotone (by omega))
  have hsum : ∑ x ∈ range len, ‖f (s + (x + 1)) - f (s + x)‖ = arcLen f s (s + len) := by
    rw [arcLen, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]; rfl
  rw [hsum]
  have hmono : ∀ x y, x ≤ y → y ≤ len →
      exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x)) ≤
        exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + y)) := fun x y hxy hy => by
    rcases Nat.eq_or_lt_of_le hxy with e | e
    · rw [e]
    · exact (hb.edge_lam_lt hlen e hy hspan hin).le
  have hPe : cross (icorner b M s) (icorner b M (s + len) - icorner b M s) =
      cross (icorner b M s) (icorner b M (s + len)) := by simp only [cross, Complex.sub_re, Complex.sub_im]; ring
  have hor : ∀ x y z, x ≤ len → y ≤ len → z ≤ len →
      orient (f (s + x)) (f (s + y)) (f (s + z)) *
        (‖exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x))‖ ^ 2 *
          ‖exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + y))‖ ^ 2 *
          ‖exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + z))‖ ^ 2) =
      cross (icorner b M s) (icorner b M (s + len)) *
        ((exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + y)) -
            exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x))) *
          (exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + z)) -
            exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + y))) *
          (exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + z)) -
            exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x)))) *
        ‖icorner b M (s + len) - icorner b M s‖ ^ 2 := fun x y z hx hy hz => by
    rw [← hPe]
    exact orient_inv_line _ _ _ _ _ (hb.edge_ne hlen hx hspan (hin x hx)) (hb.edge_ne hlen hy hspan (hin y hy))
      (hb.edge_ne hlen hz hspan (hin z hz))
  have hN : ∀ x y z, x ≤ len → y ≤ len → z ≤ len →
      0 < ‖exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x))‖ ^ 2 *
          ‖exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + y))‖ ^ 2 *
          ‖exitPt (icorner b M s) (icorner b M (s + len)) (icorner b M (s + z))‖ ^ 2 := fun x y z hx hy hz => by
    have := norm_pos_iff.2 (hb.edge_ne hlen hx hspan (hin x hx))
    have := norm_pos_iff.2 (hb.edge_ne hlen hy hspan (hin y hy))
    have := norm_pos_iff.2 (hb.edge_ne hlen hz hspan (hin z hz))
    positivity
  have hQP : icorner b M (s + len) - icorner b M s ≠ 0 := by
    intro e; rw [sub_eq_zero] at e; rw [e, cross_self'] at hPQ; exact lt_irrefl _ hPQ
  have hQP2 := pow_pos (norm_pos_iff.2 hQP) 2
  have hin0 : Contains b M 0 := fun j => (hb.inside j).le
  refine hb.cap_mono h (fun x y z hxy hyz hz => ?_) ?_ (fun x y hxy hy he => ?_) (fun x hx => ?_) h0 hl
    (hb.corner_strictMono (by omega)) ?_ hspan
  · have e := hor x y z (by omega) (by omega) hz
    have h1 := hmono x y hxy (by omega)
    have h2 := hmono y z hyz hz
    have hR : 0 ≤ cross (icorner b M s) (icorner b M (s + len)) *
        ((exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + y)) -
            exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x))) *
          (exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + z)) -
            exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + y))) *
          (exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + z)) -
            exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + x)))) *
        ‖icorner b M (s + len) - icorner b M s‖ ^ 2 := by
      have := sub_nonneg.2 h1; have := sub_nonneg.2 h2; have := sub_nonneg.2 (h1.trans h2); positivity
    rw [← e] at hR
    exact (mul_nonneg_iff_of_pos_right (hN x y z (by omega) (by omega) hz)).1 hR
  · have e := hor 0 1 len (by omega) (by omega) le_rfl
    have h1 := hb.edge_lam_lt hlen (show 0 < 1 by omega) (by omega) hspan hin
    have h2 := hb.edge_lam_lt hlen (show 1 < len by omega) le_rfl hspan hin
    have hR : 0 < cross (icorner b M s) (icorner b M (s + len)) *
        ((exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + 1)) -
            exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + 0))) *
          (exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + len)) -
            exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + 1))) *
          (exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + len)) -
            exitLam (icorner b M s) (icorner b M (s + len)) (icorner b M (s + 0)))) *
        ‖icorner b M (s + len) - icorner b M s‖ ^ 2 := by
      have := sub_pos.2 h1; have := sub_pos.2 h2; have := sub_pos.2 (h1.trans h2); positivity
    rw [← e] at hR
    have := (mul_pos_iff_of_pos_right (hN 0 1 len (by omega) (by omega) le_rfl)).1 hR
    simpa only [add_zero] using this
  · have := congrArg inv he
    simp only [f, inv_inv_pt, exitPt, add_right_inj] at this
    have h1 := hb.edge_lam_lt hlen hxy hy hspan hin
    exact h1.ne (Complex.ofReal_inj.1 (mul_right_cancel₀ hQP this))
  · obtain ⟨μ, hμ0, hμ1, hv⟩ := hb.edge_point hlen hx hspan (hin x hx)
    have := contains_comb hin0 (hb.contains_vertex (corner b M (s + x))) hμ0.le hμ1
    simp only [zero_add, sub_zero] at this
    show Contains b M (inv _)
    rw [hv]; exact this
  · have := hb.corner_strictMono (show s + len < s + (cornerSet b M).card by omega)
    rwa [show s + (cornerSet b M).card = s + (cornerSet b M).card from rfl, hb.corner_add] at this

end ConvexAround

theorem sum_blocks {σ : ℕ → ℕ} (hσ : Monotone σ) (F : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ range K, ∑ x ∈ range (σ (k + 1) - σ k), F (σ k + x) = ∑ i ∈ Ico (σ 0) (σ K), F i := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, ← sum_Ico_consecutive _ (hσ (Nat.zero_le K)) (hσ (Nat.le_succ K)),
      sum_Ico_eq_sum_range (f := F) (m := σ K)]

theorem sum_Ico_period {f : ℕ → ℝ} {n : ℕ} (hf : ∀ k, f (k + n) = f k) (a : ℕ) :
    ∑ i ∈ Ico a (a + n), f i = ∑ i ∈ range n, f i := by
  rw [sum_Ico_eq_sub _ (Nat.le_add_right a n), sum_range_add_period hf]; ring

theorem arcLen_blocks (b : ℕ → ℂ) {τ : ℕ → ℕ} (hτ : Monotone τ) (K : ℕ) :
    ∑ k ∈ range K, arcLen b (τ k) (τ (k + 1)) = arcLen b (τ 0) (τ K) := by
  induction K with
  | zero => simp [arcLen]
  | succ K ih => rw [sum_range_succ, ih, arcLen_split b (hτ (Nat.zero_le K)) (hτ (Nat.le_succ K))]

/-- The exit point `w_i` of the ray through inverted corner `σ k + x` on edge `k` of `W`. -/
def edgeW (b : ℕ → ℂ) (M : ℕ) (σ : ℕ → ℕ) (k x : ℕ) : ℂ :=
  exitPt (ConvexAround.icorner b M (σ k)) (ConvexAround.icorner b M (σ (k + 1)))
    (ConvexAround.icorner b M (σ k + x))

/-- `|w_i - w_{i+1}|` on edge `k`. -/
def edgeD (b : ℕ → ℂ) (M : ℕ) (σ : ℕ → ℕ) (k x : ℕ) : ℝ := ‖edgeW b M σ k (x + 1) - edgeW b M σ k x‖

/-- `|v_i' - v_{i+1}'|` on edge `k`. -/
def edged (b : ℕ → ℂ) (M : ℕ) (σ : ℕ → ℕ) (k x : ℕ) : ℝ :=
  ‖inv (edgeW b M σ k (x + 1)) - inv (edgeW b M σ k x)‖

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

/-- **Lemma 4.2, Step 1** (`G ≥ S²/9`, before `perim Q = 6` is used): for the convex hull `W` of the inverted corners
(vertices `p (σ k)`, every inverted corner in `W`), `4 S² ≤ perim Q · perim W`. Each edge of `W` carries the exit
points `w_i` of the rays through the corners between its ends (`edge_sum_w`: they add up to the edge), the points
`v_i' = w_i/|w_i|²` (`edge_point`: on `(0, v_i]`), the cosine rule (`edge_chord`) and the cap comparison
(`edge_sum_v`); Cauchy–Schwarz combines them. -/
theorem step1 {m : ℕ} {σ : ℕ → ℕ} (hσ : StrictMono σ) (hσp : ∀ k, σ (k + m) = σ k + (cornerSet b M).card)
    (hW : ConvexAround (fun k => icorner b M (σ k)) m)
    (hWc : ∀ j, Contains (fun k => icorner b M (σ k)) m (icorner b M j)) :
    4 * sinSum b M ^ 2 ≤ perim b M * perim (fun k => icorner b M (σ k)) m := by
  have hm2 : 2 ≤ m := by
    by_contra h
    obtain rfl : m = 1 := by have := hW.pos; omega
    have h1 := hW.inside 0
    have h2 := hW.periodic 0
    rw [h2] at h1
    simp [orient] at h1
  have hlt : ∀ k, σ (k + 1) < σ k + (cornerSet b M).card := fun k => by rw [← hσp]; exact hσ (by omega)
  have hgt : ∀ k, σ k < σ (k + 1) := fun k => hσ (Nat.lt_succ_self k)
  have hcr : ∀ k, 0 < cross (icorner b M (σ k)) (icorner b M (σ (k + 1))) := fun k => by
    have := hW.inside k; rwa [orient_zero] at this
  have hsp : ∀ k, ang b (corner b M (σ (k + 1))) - ang b (corner b M (σ k)) < π := fun k =>
    hb.span_of_cross (hgt k) (hlt k) (hcr k)
  have hin : ∀ k, ∀ x ≤ σ (k + 1) - σ k,
      0 ≤ orient (icorner b M (σ k)) (icorner b M (σ (k + 1))) (icorner b M (σ k + x)) := fun k x _ =>
    hWc (σ k + x) k
  have E1 : ∀ k, ∑ x ∈ range (σ (k + 1) - σ k), edgeD b M σ k x =
      ‖icorner b M (σ (k + 1)) - icorner b M (σ k)‖ := fun k => by
    obtain ⟨len, e⟩ : ∃ len, σ (k + 1) = σ k + len := ⟨_, (Nat.add_sub_cancel' (hgt k).le).symm⟩
    have h1 := hgt k; have h2 := hsp k; have h3 := hin k
    simp only [edgeD, edgeW]; rw [e, Nat.add_sub_cancel_left] at *
    exact hb.edge_sum_w (by omega) h2 h3
  have E2 : ∀ k, ∑ x ∈ range (σ (k + 1) - σ k), edged b M σ k x ≤
      arcLen b (corner b M (σ k)) (corner b M (σ (k + 1))) := fun k => by
    obtain ⟨len, e⟩ : ∃ len, σ (k + 1) = σ k + len := ⟨_, (Nat.add_sub_cancel' (hgt k).le).symm⟩
    have h1 := hgt k; have h2 := hsp k; have h3 := hin k; have h4 := hlt k
    simp only [edged, edgeW]; rw [e, Nat.add_sub_cancel_left] at *
    exact hb.edge_sum_v (by omega) (by omega) h2 h3
  have E3 : ∀ k, ∀ x ∈ range (σ (k + 1) - σ k),
      2 * Real.sin ((ang b (corner b M (σ k + (x + 1))) - ang b (corner b M (σ k + x))) / 2) ≤
        Real.sqrt (edged b M σ k x) * Real.sqrt (edgeD b M σ k x) := fun k x hx => by
    obtain ⟨len, e⟩ : ∃ len, σ (k + 1) = σ k + len := ⟨_, (Nat.add_sub_cancel' (hgt k).le).symm⟩
    have h1 := hgt k; have h2 := hsp k; have h3 := hin k
    have hx' := mem_range.1 hx
    simp only [edged, edgeD, edgeW]; rw [e, Nat.add_sub_cancel_left] at *
    exact hb.edge_chord (by omega) hx' h2 h3
  -- the sines
  set F : ℕ → ℝ := fun i => 2 * Real.sin ((ang b (corner b M (i + 1)) - ang b (corner b M i)) / 2) with hF
  have hFp : ∀ i, F (i + (cornerSet b M).card) = F i := fun i => by
    simp only [F, show i + (cornerSet b M).card + 1 = (i + 1) + (cornerSet b M).card by ring, hb.cang_add]; ring_nf
  have h2S : 2 * sinSum b M = ∑ k ∈ range m, ∑ x ∈ range (σ (k + 1) - σ k), F (σ k + x) := by
    rw [sum_blocks hσ.monotone, show σ m = σ 0 + (cornerSet b M).card by rw [← hσp, zero_add],
      sum_Ico_period hFp, hb.sinSum_eq, mul_sum]
  have hS0 : 0 ≤ sinSum b M := by
    rw [hb.sinSum_eq]
    exact sum_nonneg fun i _ => by
      have := hb.gap_corner_mem i
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hle : ∑ k ∈ range m, ∑ x ∈ range (σ (k + 1) - σ k), F (σ k + x) ≤
      ∑ k ∈ range m, ∑ x ∈ range (σ (k + 1) - σ k), Real.sqrt (edged b M σ k x) * Real.sqrt (edgeD b M σ k x) :=
    sum_le_sum fun k _ => sum_le_sum fun x hx => by
      simp only [F]; rw [show σ k + x + 1 = σ k + (x + 1) by ring]; exact E3 k x hx
  -- Cauchy–Schwarz
  have hcs := sum_mul_sq_le_sq_mul_sq ((range m).sigma fun k => range (σ (k + 1) - σ k))
    (fun q => Real.sqrt (edged b M σ q.1 q.2)) (fun q => Real.sqrt (edgeD b M σ q.1 q.2))
  simp only [Real.sq_sqrt (norm_nonneg _), edged, edgeD] at hcs
  rw [← sum_sigma' (range m) (fun k => range (σ (k + 1) - σ k))
      (fun k x => Real.sqrt ‖inv (edgeW b M σ k (x + 1)) - inv (edgeW b M σ k x)‖ *
        Real.sqrt ‖edgeW b M σ k (x + 1) - edgeW b M σ k x‖),
    ← sum_sigma' (range m) (fun k => range (σ (k + 1) - σ k))
      (fun k x => ‖inv (edgeW b M σ k (x + 1)) - inv (edgeW b M σ k x)‖),
    ← sum_sigma' (range m) (fun k => range (σ (k + 1) - σ k))
      (fun k x => ‖edgeW b M σ k (x + 1) - edgeW b M σ k x‖)] at hcs
  have hd : ∑ k ∈ range m, ∑ x ∈ range (σ (k + 1) - σ k), edged b M σ k x ≤ perim b M := by
    refine (sum_le_sum fun k _ => E2 k).trans (le_of_eq ?_)
    rw [arcLen_blocks b (τ := fun k => corner b M (σ k)) (hb.corner_strictMono.monotone.comp hσ.monotone),
      show σ m = σ 0 + (cornerSet b M).card by rw [← hσp, zero_add], hb.corner_add,
      arcLen_eq_cum b (Nat.le_add_right _ _), hb.cum_add_period]
    ring
  have hD : ∑ k ∈ range m, ∑ x ∈ range (σ (k + 1) - σ k), edgeD b M σ k x =
      perim (fun k => icorner b M (σ k)) m := by
    rw [perim]; exact sum_congr rfl fun k _ => E1 k
  have hD0 : 0 ≤ perim (fun k => icorner b M (σ k)) m := sum_nonneg fun _ _ => norm_nonneg _
  have hle' := pow_le_pow_left₀ (by linarith) (h2S ▸ hle) 2
  simp only [edged, edgeD] at hle' hd hD
  calc 4 * sinSum b M ^ 2 = (2 * sinSum b M) ^ 2 := by ring
    _ ≤ _ := hle'
    _ ≤ _ := hcs
    _ ≤ perim b M * perim (fun k => icorner b M (σ k)) m := by
      rw [← hD]; exact mul_le_mul_of_nonneg_right hd (hD ▸ hD0)

end ConvexAround


/-! ## Lemma 4.2, Steps 2–6, and the lemma

The library's Steps 2, 4, 5 (`unit_arc`, `far_arc`, `long_side_aux`, `reduce`, `feet_close`, `long_pair`) with the
half-turn lemma replaced at its two uses: a unit arc between far marks sweeps less than `π`, and the triangle on `0`
and a long side has perimeter at most 6, both from the cap fact (`cap_fact`, perimeter monotonicity). -/

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

/-- Step 2 on one unit arc between far marks: the boundary stays at radius `≥ √3/2`. -/
theorem unit_arc_cap {idx : ℕ → ℕ} (hm : Marks b M idx) {j : ℕ} (hj : j % 6 ≠ 0) (hj' : (j + 1) % 6 ≠ 0) {ψ : ℝ}
    (h1 : ang b (idx j) ≤ ψ) (h2 : ψ ≤ ang b (idx (j + 1))) : 3 / 4 ≤ ‖bd b ψ‖ ^ 2 := by
  have hpi := Real.pi_pos
  have hr := hm.far j hj
  have hr' := hm.far (j + 1) hj'
  have hlt : idx j < idx (j + 1) := hm.mono (Nat.lt_succ_self j)
  have hαβ := hb.ang_strictMono hlt
  have hcum := hb.cum_mark hm j
  have hψ0 : ang b 0 ≤ ψ := le_trans (hb.ang_zero_le _) h1
  have hΔ : ang b (idx (j + 1)) - ang b (idx j) < π := by
    by_contra hc
    push Not at hc
    have hjM : idx (j + 1) < idx j + M := by
      have := hm.periodic j; have := hm.mono (show j + 1 < j + 6 by omega); omega
    have := hb.cap_fact hlt.le hjM (by linarith)
    rw [hm.unit j] at this
    linarith
  obtain ⟨t, ρ, t0, t1, hρ, hz⟩ :=
    chord_at (lt_of_lt_of_le one_pos hr) (lt_of_lt_of_le one_pos hr') hαβ hΔ h1 h2
  rw [← hb.polar_ang, ← hb.polar_ang] at hz
  have hcont : Contains b M ((ρ : ℂ) * cis ψ) := hz ▸ hb.contains_chord _ _ t0 t1
  have hle := hb.le_norm_bd hψ0 hρ.le hcont
  have hsq := norm_chord_sq (b (idx j)) (b (idx (j + 1))) t
  rw [hz, norm_mul, norm_cis, Complex.norm_real, Real.norm_of_nonneg hρ.le, mul_one] at hsq
  have hd : ‖b (idx (j + 1)) - b (idx j)‖ ≤ 1 := by
    have := norm_sub_le_arcLen b hlt.le
    rwa [hm.unit j] at this
  have hd0 := norm_nonneg (b (idx (j + 1)) - b (idx j))
  have hr2 : 1 ≤ ‖b (idx j)‖ ^ 2 := by nlinarith
  have hr2' : 1 ≤ ‖b (idx (j + 1))‖ ^ 2 := by nlinarith
  have hd2 : ‖b (idx (j + 1)) - b (idx j)‖ ^ 2 ≤ 1 := by nlinarith
  have k1 := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 hr2)
  have k2 := mul_nonneg t0 (sub_nonneg.2 hr2')
  have k3 := mul_nonneg (mul_nonneg t0 (sub_nonneg.2 t1)) (sub_nonneg.2 hd2)
  have : 3 / 4 ≤ ρ ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have := pow_le_pow_left₀ hρ.le hle 2
  linarith

/-- **Lemma 4.2, Step 2** (the far arc stays out): the arc from mark `1` to mark `5` stays at radius `≥ √3/2`,
one unit arc at a time (`unit_arc_cap`). -/
theorem far_arc_cap {idx : ℕ → ℕ} (hm : Marks b M idx) {ψ : ℝ} (h1 : ang b (idx 1) ≤ ψ)
    (h5 : ψ ≤ ang b (idx 5)) : 3 / 4 ≤ ‖bd b ψ‖ ^ 2 := by
  rcases le_total ψ (ang b (idx 2)) with a | a
  · exact hb.unit_arc_cap hm (j := 1) (by decide) (by decide) h1 a
  rcases le_total ψ (ang b (idx 3)) with c | c
  · exact hb.unit_arc_cap hm (j := 2) (by decide) (by decide) a c
  rcases le_total ψ (ang b (idx 4)) with d | d
  · exact hb.unit_arc_cap hm (j := 3) (by decide) (by decide) c d
  · exact hb.unit_arc_cap hm (j := 4) (by decide) (by decide) d h5

/-- **Lemma 4.2, Step 4** (long gaps), for the side from vertex `k` to vertex `n` subtending more than `γ`: the foot of the perpendicular from
`0` is the boundary point at an angle within `π/2` of both ends, at radius `< √3/2`, and every point of the polygon
satisfies the right-angle inequality at it. -/
theorem long_side_aux_cap (hP : perim b M = 6) {γ : ℝ} (hγ0 : 0 < γ) (hsin : Real.sin (γ / 2) = 11 / 13)
    (hcos : Real.cos (γ / 2) = 4 * Real.sqrt 3 / 13) {k n : ℕ} (hkn : k < n) (hgπ : ang b n - ang b k < π)
    (hg : γ < ang b n - ang b k) (hsl : arcLen b k n = ‖b n - b k‖) (hline : orient (b k) (b (k + 1)) (b n) = 0)
    (hcuw : 0 < cross (b k) (b n)) {s : ℝ} (hs0 : 0 ≤ s) (hsd : b n - b k = (s : ℂ) * (b (k + 1) - b k)) :
    ∃ ψ, ang b k ≤ ψ ∧ ψ ≤ ang b n ∧ ψ - ang b k < π / 2 ∧ ang b n - ψ < π / 2 ∧
      0 < ‖bd b ψ‖ ∧ ‖bd b ψ‖ ^ 2 < 3 / 4 ∧ ∀ z, Contains b M z → ‖z‖ ^ 2 ≤ ‖z - bd b ψ‖ ^ 2 + ‖bd b ψ‖ ^ 2 := by
  have hpi := Real.pi_pos
  have hg0 : 0 < ang b n - ang b k := lt_trans hγ0 hg
  have hu := hb.polar_ang k
  have hw := hb.polar_ang n
  have hU := norm_pos_iff.2 (hb.ne_zero k)
  have hW := norm_pos_iff.2 (hb.ne_zero n)
  have ht3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < Real.sqrt 3 := by positivity
  -- the triangle on `0` and the side has perimeter at most 6 (the cap fact on the rest of the boundary)
  have hlen : ‖b k‖ + ‖b n‖ + ‖b n - b k‖ ≤ 6 := by
    have hnM : n < k + M := by
      by_contra h; push Not at h
      have := hb.ang_mono h; rw [hb.ang_add_period] at this; linarith
    have h := hb.cap_fact (i := n) (j := k + M) (by omega) (by omega) (by rw [hb.ang_add_period]; linarith)
    rw [hb.periodic] at h
    have hsplit := arcLen_split b hkn.le (show n ≤ k + M by omega)
    rw [arcLen_eq_cum b (show k ≤ k + M by omega), hb.cum_add_period, hP] at hsplit
    linarith
  -- the angle at `0` is obtuse
  set g := ang b n - ang b k with hgdef
  have hdot : dot (b k) (b n) = ‖b k‖ * ‖b n‖ * Real.cos g := by
    conv_lhs => rw [hu, hw]
    rw [dot_polar]
  have hcr : cross (b k) (b n) = ‖b k‖ * ‖b n‖ * Real.sin g := by
    conv_lhs => rw [hu, hw]
    rw [cross_polar]
  have hcγ : Real.cos γ < 0 := by
    have : Real.cos γ = 2 * Real.cos (γ / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; ring_nf
    rw [this, hcos, div_pow, mul_pow, ht3]; norm_num
  have hcg : Real.cos g < 0 :=
    lt_trans (Real.cos_lt_cos_of_nonneg_of_le_pi hγ0.le hgπ.le hg) hcγ
  have hduw : dot (b k) (b n) < 0 := by rw [hdot]; exact mul_neg_of_pos_of_neg (by positivity) hcg
  obtain ⟨μ, hμ0, hμ1, f, hf, hfpos, hduf, hdfw, hcross, hu2, hw2, hdd, hsupp⟩ := foot hcuw hduw
  set l := ‖b n - b k‖ with hl
  have hl0 : 0 < l := by
    by_contra h
    push Not at h
    have : l = 0 := le_antisymm h (norm_nonneg _)
    rw [hcross, this, mul_zero] at hcuw
    exact lt_irrefl 0 hcuw
  -- Step 4's inequality
  have hhalf : 11 * Real.cos (g / 2) < 4 * Real.sqrt 3 * Real.sin (g / 2) := by
    have hd := Real.sin_pos_of_pos_of_lt_pi (show 0 < g / 2 - γ / 2 by linarith)
      (show g / 2 - γ / 2 < π by linarith)
    rw [Real.sin_sub, hsin, hcos] at hd
    linarith
  have hcg2 : 0 < Real.cos (g / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs2 : Real.sin g = 2 * Real.sin (g / 2) * Real.cos (g / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hc2 : Real.cos g = 2 * Real.cos (g / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have hang : 11 * (‖b k‖ * ‖b n‖ + (‖f‖ ^ 2 - (μ * l) * ((1 - μ) * l))) <
      4 * Real.sqrt 3 * (‖f‖ * (μ * l + (1 - μ) * l)) := by
    rw [← hdd, hdot, show ‖f‖ * (μ * l + (1 - μ) * l) = ‖f‖ * l by ring, ← hcross, hcr, hs2, hc2]
    have := mul_pos (mul_pos (mul_pos hU hW) hcg2) (sub_pos.2 hhalf)
    nlinarith
  have hsmall := step_four_real ht3 ht0 hfpos (mul_pos hμ0 hl0) (mul_pos (sub_pos.2 hμ1) hl0) hU.le hW.le hu2 hw2
    hang (by linarith)
  -- the foot's angle
  obtain ⟨-, ha0, hag, hfp⟩ := chord_angle hU hW hg0 hgπ hμ0.le hμ1.le hu hw hf
  set ψ := ang b k + arg (f / b k) with hψ
  have hψ0 : ang b 0 ≤ ψ := by linarith [hb.ang_zero_le k]
  -- the foot is the boundary point at its angle
  have hfin : Contains b M f := hf ▸ hb.contains_chord k n hμ0.le hμ1.le
  have hle1 : ‖f‖ ≤ ‖bd b ψ‖ := hb.le_norm_bd hψ0 (norm_nonneg f) (hfp ▸ hfin)
  have hkk : orient (b k) (b (k + 1)) (b k) = 0 := by
    simp only [orient, sub_self, Complex.zero_re, Complex.zero_im]; ring
  have hfl : orient (b k) (b (k + 1)) f = 0 := by rw [hf, orient_affine, hkk, hline]; ring
  obtain ⟨-, -, hbp, hbe⟩ := hb.bd_spec hψ0
  have hle2 : ‖bd b ψ‖ ≤ ‖f‖ := by
    have hy := hb.contains_bd hψ0 k
    rw [hbe] at hy
    exact ray_le_of_line (hb.inside k) hfl hfp hfpos hy
  have hbf : bd b ψ = f := by
    rw [hbe, le_antisymm hle2 hle1, ← hfp]
  refine ⟨ψ, by linarith, by linarith, ?_, ?_, by rw [hbf]; exact hfpos, by rw [hbf]; exact hsmall, ?_⟩
  · -- `cos (ψ - ang k) > 0`
    have h := hduf
    conv_lhs at h => rw [hu, hfp]
    rw [dot_polar] at h
    have hc : 0 < Real.cos (ψ - ang b k) := by
      have : 0 < ‖b k‖ * ‖f‖ * Real.cos (ψ - ang b k) := by rw [h]; positivity
      exact pos_of_mul_pos_right this (by positivity)
    by_contra hcon
    push Not at hcon
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hcon (by linarith)
    linarith
  · have h := hdfw
    conv_lhs at h => rw [hfp, hw]
    rw [dot_polar] at h
    have hc : 0 < Real.cos (ang b n - ψ) := by
      have : 0 < ‖f‖ * ‖b n‖ * Real.cos (ang b n - ψ) := by rw [h]; positivity
      exact pos_of_mul_pos_right this (by positivity)
    by_contra hcon
    push Not at hcon
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hcon (by linarith)
    linarith
  · intro z hz
    rw [hbf]
    apply hsupp
    rw [hsd, cross_mul_left, ← orient_eq_cross]
    exact mul_nonneg hs0 (hz k)

/-- Step 4 at a corner `k` whose gap exceeds `g*` (`γ`), from `long_side_aux_cap`. -/
theorem long_side_cap (hP : perim b M = 6) {γ : ℝ} (hγ0 : 0 < γ) (hsin : Real.sin (γ / 2) = 11 / 13)
    (hcos : Real.cos (γ / 2) = 4 * Real.sqrt 3 / 13) {k : ℕ} (hk : IsCorner b M k) (hg : γ < gap b M k) :
    ∃ ψ, ang b k ≤ ψ ∧ ψ ≤ ang b (nextCorner b M k) ∧ ψ - ang b k < π / 2 ∧
      ang b (nextCorner b M k) - ψ < π / 2 ∧ 0 < ‖bd b ψ‖ ∧ ‖bd b ψ‖ ^ 2 < 3 / 4 ∧
      ∀ z, Contains b M z → ‖z‖ ^ 2 ≤ ‖z - bd b ψ‖ ^ 2 + ‖bd b ψ‖ ^ 2 := by
  obtain ⟨hkn, -⟩ := hb.nextCorner_spec k
  obtain ⟨-, hgπ⟩ := hb.gap_mem hk
  rw [hb.gap_eq] at hgπ hg
  obtain ⟨s, hs0, -, hsd, -⟩ := hb.side_pos hkn.le le_rfl
  exact hb.long_side_aux_cap hP hγ0 hsin hcos hkn hgπ hg (hb.side_arcLen k) (hb.side_on_line hkn.le le_rfl)
    (hb.side_cross_pos k) hs0 hsd

/-- A boundary point at radius `< √3/2` is, up to whole turns, at an angle strictly between marks `5` and `7`. -/
theorem reduce_cap {idx : ℕ → ℕ} (hm : Marks b M idx) {ψ : ℝ} (hψ : ang b 0 ≤ ψ) (hs : ‖bd b ψ‖ ^ 2 < 3 / 4) :
    ∃ ψ' : ℝ, ∃ z : ℤ, ang b (idx 5) < ψ' ∧ ψ' < ang b (idx 7) ∧ ψ = ψ' + z * (2 * π) ∧ bd b ψ' = bd b ψ := by
  have hpi := Real.pi_pos
  have h2π : 0 < 2 * π := by positivity
  have h7 : ang b (idx 7) = ang b (idx 1) + 2 * π := by
    rw [show idx 7 = idx 1 + M from hm.periodic 1, hb.ang_add_period]
  have hz1 := Int.floor_le ((ψ - ang b (idx 1)) / (2 * π))
  have hz2 := Int.lt_floor_add_one ((ψ - ang b (idx 1)) / (2 * π))
  set z := ⌊(ψ - ang b (idx 1)) / (2 * π)⌋
  rw [le_div_iff₀ h2π] at hz1
  rw [div_lt_iff₀ h2π] at hz2
  have hlo : ang b (idx 1) ≤ ψ - z * (2 * π) := by linarith
  have hhi : ψ - z * (2 * π) < ang b (idx 1) + 2 * π := by linarith
  have hΘ0 := hb.ang_zero_le (idx 1)
  have hbd : bd b (ψ - z * (2 * π)) = bd b ψ := by
    rcases le_or_gt 0 z with hz | hz
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      have := hb.bd_add_nat (ψ := ψ - z * (2 * π)) (by linarith) n
      rw [show ψ - z * (2 * π) + (n : ℝ) * (2 * π) = ψ by rw [hn]; push_cast; ring] at this
      exact this.symm
    · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat hz.le
      have := hb.bd_add_nat hψ n
      rwa [show ψ + (n : ℝ) * (2 * π) = ψ - z * (2 * π) by rw [hn]; push_cast; ring] at this
  refine ⟨ψ - z * (2 * π), z, ?_, by linarith, by ring, hbd⟩
  by_contra h
  push Not at h
  have := hb.far_arc_cap hm hlo h
  rw [hbd] at this
  linarith

/-- **Lemma 4.2, Step 5** (two long gaps are fine): two feet at radius `< √3/2` are less than `arccos (1/3)` apart, in cosine form. -/
theorem feet_close_cap {idx : ℕ → ℕ} (hm : Marks b M idx) {ψA ψB : ℝ} (hA0 : ang b 0 ≤ ψA) (hAn : 0 < ‖bd b ψA‖)
    (hAs : ‖bd b ψA‖ ^ 2 < 3 / 4)
    (hAsupp : ∀ z, Contains b M z → ‖z‖ ^ 2 ≤ ‖z - bd b ψA‖ ^ 2 + ‖bd b ψA‖ ^ 2) (hB0 : ang b 0 ≤ ψB)
    (hBn : 0 < ‖bd b ψB‖) (hBs : ‖bd b ψB‖ ^ 2 < 3 / 4)
    (hBsupp : ∀ z, Contains b M z → ‖z‖ ^ 2 ≤ ‖z - bd b ψB‖ ^ 2 + ‖bd b ψB‖ ^ 2) :
    1 / 3 < Real.cos (ψB - ψA) := by
  obtain ⟨x, zx, hx5, hx7, hxe, hbx⟩ := hb.reduce_cap hm hA0 hAs
  obtain ⟨y, zy, hy5, hy7, hye, hby⟩ := hb.reduce_cap hm hB0 hBs
  rw [← hbx] at hAn hAs hAsupp
  rw [← hby] at hBn hBs hBsupp
  have hcos : Real.cos (ψB - ψA) = Real.cos (y - x) := by
    rw [hxe, hye, show y + zy * (2 * π) - (x + zx * (2 * π)) = (y - x) + ((zy - zx : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, Real.cos_add_int_mul_two_pi]
  rw [hcos]
  rcases le_total x y with h | h
  · exact hb.feet_core hm hx5 h hy7 hAn hAs hAsupp hBn hBs hBsupp
  · have := hb.feet_core hm hy5 h hx7 hBn hBs hBsupp hAn hAs hAsupp
    rwa [show y - x = -(x - y) by ring, Real.cos_neg]

/-- Step 6, `hlong`: two distinct sides subtending more than `γ` leave more than `π - arccos (1/3)`. -/
theorem long_pair_cap {idx : ℕ → ℕ} (hm : Marks b M idx) {γ : ℝ} (hγ0 : 0 < γ) (hsin : Real.sin (γ / 2) = 11 / 13)
    (hcos : Real.cos (γ / 2) = 4 * Real.sqrt 3 / 13) {i j : ℕ} (hi : IsCorner b M i) (hj : IsCorner b M j)
    (hij : i < j) (hjM : j < M) (hgi : γ < gap b M i) (hgj : γ < gap b M j) :
    π - Real.arccos (1 / 3) < 2 * π - gap b M i - gap b M j := by
  have hP := hb.perim_eq hm
  obtain ⟨ψA, a1, a2, a3, a4, hAn, hAs, hAsupp⟩ := hb.long_side_cap hP hγ0 hsin hcos hi hgi
  obtain ⟨ψB, b1, b2, b3, b4, hBn, hBs, hBsupp⟩ := hb.long_side_cap hP hγ0 hsin hcos hj hgj
  have hni : nextCorner b M i ≤ j := by
    rw [hb.nextCorner_eq]; exact hb.firstCorner_le (by omega) hj
  have hnj : nextCorner b M j ≤ i + M := by
    rw [hb.nextCorner_eq]; exact hb.firstCorner_le (by omega) ((hb.isCorner_add_period i).2 hi)
  have m1 := hb.ang_mono hni
  have m2 := hb.ang_mono hnj
  rw [hb.ang_add_period] at m2
  have hc := hb.feet_close_cap hm (le_trans (hb.ang_zero_le i) a1) hAn hAs hAsupp
    (le_trans (hb.ang_zero_le j) b1) hBn hBs hBsupp
  rw [hb.gap_eq, hb.gap_eq]
  have hpi := Real.pi_pos
  have hac0 := Real.arccos_nonneg (1 / 3)
  have hca : Real.cos (Real.arccos (1 / 3)) = 1 / 3 := Real.cos_arccos (by norm_num) (by norm_num)
  rcases le_total (ψB - ψA) π with hx | hx
  · have : ψB - ψA < Real.arccos (1 / 3) := by
      by_contra h
      push Not at h
      have := Real.cos_le_cos_of_nonneg_of_le_pi hac0 hx h
      linarith
    linarith
  · have hy : Real.cos (2 * π - (ψB - ψA)) = Real.cos (ψB - ψA) := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
    have : 2 * π - (ψB - ψA) < Real.arccos (1 / 3) := by
      by_contra h
      push Not at h
      have := Real.cos_le_cos_of_nonneg_of_le_pi hac0 (by linarith) h
      linarith
    linarith

/-- **Lemma 4.2, Step 3** (the free arc): the arc `m₅ → m₀ → m₁` has length 2. -/
theorem free_arc {idx : ℕ → ℕ} (hm : Marks b M idx) : arcLen b (idx 5) (idx 7) = 2 := by
  rw [← arcLen_split b (hm.mono.monotone (show 5 ≤ 6 by omega)) (hm.mono.monotone (show 6 ≤ 7 by omega)),
    hm.unit 5, hm.unit 6]
  norm_num

/-- The hull `W` of the inverted corners (`hull_exists`), without its strict-turn clause. -/
theorem exists_hull : ∃ (m : ℕ) (σ : ℕ → ℕ), StrictMono σ ∧ (∀ k, σ (k + m) = σ k + (cornerSet b M).card) ∧
    ConvexAround (fun k => icorner b M (σ k)) m ∧ ∀ j, Contains (fun k => icorner b M (σ k)) m (icorner b M j) := by
  obtain ⟨m, σ, h1, h2, h3, -, h5⟩ := hull_exists _ _ hb.star_icorner
  exact ⟨m, σ, h1, h2, h3, h5⟩

end ConvexAround

/-- The text's `G(Q) = perim W / 6`, `W` the convex hull of the inverses of the strict corners: the least
`perim C / 6` over convex polygons `C` around `0` containing those inverses (`G_eq_hull`). -/
def Gfun (b : ℕ → ℂ) (M : ℕ) : ℝ :=
  sInf {g | ∃ (c : ℕ → ℂ) (m : ℕ), ConvexAround c m ∧ (∀ k, IsCorner b M k → Contains c m (inv (b k))) ∧
    g = perim c m / 6}

/-- The text's `K = (624 + 192√3)/1521`. -/
def Kconst : ℝ := (624 + 192 * Real.sqrt 3) / 1521

/-- **Lemma 4.2, Step 6, the extremal lists.** With `sin (g*/2) = 11/13`, `cos (g*/2) = 4√3/13`: the list
`(180°, g*, 180° - g*)` has `S = (24 + 4√3)/13`; `(360° - 2g*, g*, g*)` has `S = 88√3/169 + 22/13 = 2.594…`;
`(360° - 3g*, g*, g*, g*)` has `S ≥ 33/13 = 2.538…` (the text's 2.654 is its exact value; the bound suffices). -/
theorem step6_lists {γ : ℝ} (hsin : Real.sin (γ / 2) = 11 / 13) (hcos : Real.cos (γ / 2) = 4 * Real.sqrt 3 / 13) :
    Real.sin (π / 2) + Real.sin (γ / 2) + Real.sin ((π - γ) / 2) = (24 + 4 * Real.sqrt 3) / 13 ∧
    Real.sin ((2 * π - 2 * γ) / 2) + 2 * Real.sin (γ / 2) = 88 * Real.sqrt 3 / 169 + 22 / 13 ∧
    ∀ r, 0 ≤ r → r ≤ 2 * π → 33 / 13 ≤ Real.sin (r / 2) + 3 * Real.sin (γ / 2) := by
  refine ⟨?_, ?_, fun r h0 h1 => ?_⟩
  · rw [Real.sin_pi_div_two, show (π - γ) / 2 = π / 2 - γ / 2 by ring, Real.sin_pi_div_two_sub, hsin, hcos]; ring
  · rw [show (2 * π - 2 * γ) / 2 = π - 2 * (γ / 2) by ring, Real.sin_pi_sub, Real.sin_two_mul, hsin, hcos]; ring
  · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := r / 2) (by linarith) (by linarith)
    rw [hsin]; linarith

/-- **Lemma 4.2, Step 6, the endpoint reduction.** Gaps in `[0, g*]` can be traded, keeping their sum, for `k`
copies of `g*` and one remainder `r ∈ [0, g*]` without increasing `S` (the library's exchange argument; the text
reaches the same vertex lists by concavity of `S` on the polytope). -/
theorem step6_endpoint {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < π) (hsin : Real.sin (γ / 2) = 11 / 13) {ι : Type*}
    [DecidableEq ι] (g : ι → ℝ) (t : Finset ι) (ht : ∀ i ∈ t, 0 ≤ g i ∧ g i ≤ γ) :
    ∃ k : ℕ, ∃ r : ℝ, 0 ≤ r ∧ r ≤ γ ∧ ∑ i ∈ t, g i = k * γ + r ∧
      (k : ℝ) * (11 / 13) + Real.sin (r / 2) ≤ ∑ i ∈ t, Real.sin (g i / 2) :=
  sin_half_count γ hγ0 hγπ hsin g t ht

/-- **Lemma 4.2, Steps 5–6**: `S ≥ (24 + 4√3)/13`, given Step 5's bound for two long gaps. The two-long-gap case
is the text's Step 5 conclusion (subadditivity of sine); at most one long gap is Step 6 (`step6_endpoint`,
`step6_lists`). -/
theorem step6 {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < π)
    (hsin : Real.sin (γ / 2) = 11 / 13) (hcos : Real.cos (γ / 2) = 4 * Real.sqrt 3 / 13)
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ π) (hsum : ∑ i ∈ s, g i = 2 * π)
    (hlong : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → γ < g i → γ < g j → π - Real.arccos (1 / 3) < 2 * π - g i - g j) :
    (24 + 4 * Real.sqrt 3) / 13 ≤ ∑ i ∈ s, Real.sin (g i / 2) :=
  sum_sin_half_lower_bound s g γ hγ0 hγπ hsin hcos hg hsum hlong

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

/-- `G(Q) = perim W / 6` for the hull `W` of the inverted corners: `W` is a candidate, and every candidate
contains `W`'s vertices, so has perimeter at least `perim W` (`perim_mono`). -/
theorem G_eq_hull {m : ℕ} {σ : ℕ → ℕ} (hW : ConvexAround (fun k => icorner b M (σ k)) m)
    (hWc : ∀ j, Contains (fun k => icorner b M (σ k)) m (icorner b M j)) :
    Gfun b M = perim (fun k => icorner b M (σ k)) m / 6 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨_, m, hW, fun k hk => ?_, rfl⟩, ?_⟩
  · obtain ⟨i, rfl⟩ := hb.exists_corner_eq hk; exact hWc i
  · rintro g ⟨c, m', hc, hcc, rfl⟩
    have := perim_mono hc hW (fun j => hcc _ (hb.corner_isCorner (σ j)))
    linarith

open Classical in
/-- **Lemma 4.2.** For every admissible `(Q, 0)` (here `Q = b` around `0` with its marks `hm`), `G(Q) ≥ K`.
Step 1 (`step1`: `4S² ≤ 6 perim W`), Steps 2, 4, 5 (`far_arc_cap`, `long_side_cap`, `long_pair_cap`), Step 3
(`free_arc`), Step 6 (`step6`). -/
theorem lemma_4_2 {idx : ℕ → ℕ} (hm : Marks b M idx) : Kconst ≤ Gfun b M := by
  obtain ⟨m, σ, hσ, hσp, hW, hWc⟩ := hb.exists_hull
  rw [hb.G_eq_hull hW hWc, Kconst]
  obtain ⟨hγ0, hγπ, hsin, hcos⟩ := gstar_facts
  have hP := hb.perim_eq hm
  have hsum : ∑ k ∈ (range M).filter (IsCorner b M), gap b M k = 2 * π := by
    rw [← hb.sum_corners_period (ang b) (2 * π) hb.ang_add_period]
    exact sum_congr rfl fun k _ => hb.gap_eq k
  have hg : ∀ k ∈ (range M).filter (IsCorner b M), 0 ≤ gap b M k ∧ gap b M k ≤ π := fun k hk => by
    have h := hb.gap_mem (mem_filter.1 hk).2
    exact ⟨h.1.le, h.2.le⟩
  have hlong : ∀ i ∈ (range M).filter (IsCorner b M), ∀ j ∈ (range M).filter (IsCorner b M), i ≠ j →
      2 * Real.arcsin (11 / 13) < gap b M i → 2 * Real.arcsin (11 / 13) < gap b M j →
      π - Real.arccos (1 / 3) < 2 * π - gap b M i - gap b M j := by
    intro i hi j hj hij hgi hgj
    have hi' := mem_filter.1 hi
    have hj' := mem_filter.1 hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hb.long_pair_cap hm hγ0 hsin hcos hi'.2 hj'.2 h (mem_range.1 hj'.1) hgi hgj
    · have := hb.long_pair_cap hm hγ0 hsin hcos hj'.2 hi'.2 h (mem_range.1 hi'.1) hgj hgi
      linarith
  have hS := step6 _ (gap b M) hγ0 hγπ hsin hcos hg hsum hlong
  have h1 := hb.step1 hσ hσp hW hWc
  rw [hP] at h1
  have hSS : sinSum b M = ∑ k ∈ (range M).filter (IsCorner b M), Real.sin (gap b M k / 2) := rfl
  rw [hSS] at h1
  have ht3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hL : 0 ≤ (24 + 4 * Real.sqrt 3) / 13 := by positivity
  have hS2 := pow_le_pow_left₀ hL hS 2
  have hLL : ((24 + 4 * Real.sqrt 3) / 13) ^ 2 = (624 + 192 * Real.sqrt 3) / 169 := by
    linear_combination (16 / 169) * ht3
  linarith

end ConvexAround


/-! ## Lemma 4.1 and `q ≥ K`

`q · conj Q_y`, enumerated backwards (`reflectPoly_i`), is the text's `Q_y` scaled by `q` after the isometry of the
chart change; the lemmas on it are copies of LemmaA's (that module is outside the allowlist). -/

namespace Informal

open FixedSep FixedSep.Nondeg FixedSep.Tests ComplexConjugate

theorem ref_orient (q : ℝ) (a b z : ℂ) :
    orient ((q : ℂ) * conj b) ((q : ℂ) * conj a) ((q : ℂ) * conj z) = q ^ 2 * orient a b z := by
  simp only [orient, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

theorem ref_periodic_mul {c : ℕ → ℂ} {m : ℕ} (hc : ∀ k, c (k + m) = c k) (k n : ℕ) : c (k + m * n) = c k := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add, mul_one, ← add_assoc, hc, ih]

theorem ref_rev_add {m : ℕ} (hm : 0 < m) (j n : ℕ) : m * (j + n + 1) - (j + n) = m * (j + 1) - j + (m - 1) * n := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have e1 : (m' + 1) * (j + n + 1) = m' * (j + 1) + m' * n + (j + n + 1) := by ring
  have e2 : (m' + 1) * (j + 1) = m' * (j + 1) + (j + 1) := by ring
  rw [e1, e2, show m' + 1 - 1 = m' by omega]
  generalize m' * (j + 1) = A; generalize m' * n = B
  omega

theorem ref_rev_succ_eq {m j : ℕ} (hj : j < m) : m * (j + 1 + 1) - (j + 1) = (m - 1 - j) + m * (j + 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have e1 : (m' + 1) * (j + 1 + 1) = m' * j + 2 * m' + j + 2 := by ring
  have e2 : (m' + 1) * (j + 1) = m' * j + m' + j + 1 := by ring
  rw [e1, e2]
  generalize m' * j = A
  omega

/-- Summing a period-`m` function along the reversed enumeration. -/
theorem ref_sum_rev {m : ℕ} (f : ℕ → ℝ) (hf : ∀ k, f (k + m) = f k) :
    ∑ j ∈ range m, f (m * (j + 1 + 1) - (j + 1)) = ∑ j ∈ range m, f j := by
  have hfm : ∀ k n, f (k + m * n) = f k := by
    intro k n
    induction n with
    | zero => simp
    | succ n ih => rw [mul_add, mul_one, ← add_assoc, hf, ih]
  rw [← sum_range_reflect f m]
  exact sum_congr rfl fun j hj => by
    rw [ref_rev_succ_eq (mem_range.1 hj), hfm]

section RefCopy

variable {c : ℕ → ℂ} {m : ℕ} {q : ℝ}

/-- Consecutive entries: `reflectPoly_i j` and `reflectPoly_i (j+1)` are `c (k+1)` and `c k` reflected, `k` the index
of `j + 1`. -/
theorem ref_pair (hm : 0 < m) (hc : ∀ k, c (k + m) = c k) (j : ℕ) :
    reflectPoly_i c m q j = (q : ℂ) * conj (c (m * (j + 1 + 1) - (j + 1) + 1)) ∧
      reflectPoly_i c m q (j + 1) = (q : ℂ) * conj (c (m * (j + 1 + 1) - (j + 1))) := by
  refine ⟨?_, rfl⟩
  have h := ref_rev_add hm j 1
  rw [mul_one] at h
  rw [reflectPoly_i, show m * (j + 1 + 1) - (j + 1) + 1 = m * (j + 1) - j + m by rw [h]; omega, hc]

theorem ref_contains (hm : 0 < m) (hc : ∀ k, c (k + m) = c k) {z : ℂ} (h : Contains c m z) :
    Contains (reflectPoly_i c m q) m ((q : ℂ) * conj z) := by
  intro j
  obtain ⟨e1, e2⟩ := ref_pair (q := q) hm hc j
  rw [e1, e2, ref_orient]
  exact mul_nonneg (sq_nonneg q) (h _)

theorem ref_convex (hc : ConvexAround c m) (hq : 0 < q) : ConvexAround (reflectPoly_i c m q) m where
  pos := hc.pos
  periodic j := by
    simp only [reflectPoly_i]
    rw [ref_rev_add hc.pos j m, mul_comm (m - 1) m, ref_periodic_mul hc.periodic]
  inside j := by
    obtain ⟨e1, e2⟩ := ref_pair (q := q) hc.pos hc.periodic j
    have h0 : (0 : ℂ) = (q : ℂ) * conj 0 := by simp
    rw [e1, e2, h0, ref_orient]
    exact mul_pos (pow_pos hq 2) (hc.inside _)
  convex k j := by
    obtain ⟨e1, e2⟩ := ref_pair (q := q) hc.pos hc.periodic k
    rw [e1, e2, show reflectPoly_i c m q j = (q : ℂ) * conj (c (m * (j + 1) - j)) from rfl, ref_orient]
    exact mul_nonneg (sq_nonneg q) (hc.convex _ _)
  wind := by
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hterm : ∀ j, Complex.arg (reflectPoly_i c m q (j + 1) / reflectPoly_i c m q j) =
        Complex.arg (c (m * (j + 1 + 1) - (j + 1) + 1) / c (m * (j + 1 + 1) - (j + 1))) := by
      intro j
      obtain ⟨e1, e2⟩ := ref_pair (q := q) hc.pos hc.periodic j
      rw [e1, e2, mul_div_mul_left _ _ hq0, ← map_div₀, Complex.arg_conj, ← Complex.arg_inv, inv_div]
    simp only [hterm]
    rw [ref_sum_rev (fun k => Complex.arg (c (k + 1) / c k)) (fun k => by
      simp only; rw [show k + m + 1 = k + 1 + m by ring, hc.periodic, hc.periodic])]
    exact hc.wind

theorem ref_perim (hc : ConvexAround c m) (hq : 0 < q) : perim (reflectPoly_i c m q) m = q * perim c m := by
  simp only [perim]
  rw [mul_sum]
  have hterm : ∀ j, ‖reflectPoly_i c m q (j + 1) - reflectPoly_i c m q j‖ =
      q * ‖c (m * (j + 1 + 1) - (j + 1) + 1) - c (m * (j + 1 + 1) - (j + 1))‖ := by
    intro j
    obtain ⟨e1, e2⟩ := ref_pair (q := q) hc.pos hc.periodic j
    rw [e1, e2, ← mul_sub, ← map_sub, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hq, norm_sub_rev]
  simp only [hterm]
  exact ref_sum_rev (fun k => q * ‖c (k + 1) - c k‖) (fun k => by
    simp only; rw [show k + m + 1 = k + 1 + m by ring, hc.periodic, hc.periodic])

end RefCopy

theorem ref_inv_conj_div {q : ℝ} (hq : q ≠ 0) (z : ℂ) : (q : ℂ) * conj (inv (conj z) / q) = inv z := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  simp only [inv, map_div₀, Complex.conj_conj, Complex.conj_ofReal, Complex.norm_conj]
  field_simp


variable {N : Net} {R : RivinWitness N} {e₁ e₂ : Fin 4 → ℝ}

/-- **Lemma 4.1.** `q ≥ G(Q_x)`. "Invert `ℍ³` in the sphere of radius `1/μ` about `0` ... this inversion is the change
of chart from `x` to `y`, up to an isometry of the plane (`chart_swap`). The strict corners of `Q_x` are vertices
other than `x, y`, so their images lie in `Q_y`. Thus `W/q ⊂ Q_y`, and perimeter is monotone on nested convex sets:
`perim(W)/q ≤ 6`." Here `W ⊂ q · conj Q_y` (the same inclusion scaled by `q`), `perim_mono`, and `G_eq_hull`. -/
theorem lemma_4_1 (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) {x y : Fin N.V} (hyx : y ≠ x)
    (hxy : (x, y) ∈ N.dedges) (hyx' : (y, x) ∈ N.dedges) (hLx : N.linkCycleB x = true)
    (hLy : N.linkCycleB y = true) (hdx : N.deg x = 6) (hdy : N.deg y = 6)
    (hq : -mink (R.vec x) (R.vec y) < 1)
    (hmin : ∀ u v, u ≠ v → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec v))
    (hF : CuspFrame (R.vec x) ((-mink (R.vec x) (R.vec y))⁻¹ • R.vec y) e₁ e₂) :
    ∃ (b : ℕ → ℂ) (M : ℕ) (idx : ℕ → ℕ), ConvexAround b M ∧ Marks b M idx ∧
      Gfun b M ≤ -mink (R.vec x) (R.vec y) := by
  have hH := lemma_3_1 hP
  have hq0 : 0 < -mink (R.vec x) (R.vec y) := neg_mink_pos R hyx.symm
  have hqyx : -mink (R.vec y) (R.vec x) = -mink (R.vec x) (R.vec y) := by rw [mink_comm]
  obtain ⟨b, M, idx, hb, hm, hcor, -⟩ :=
    cusp_polygon_H hN hP hH hyx hxy hLx hdx hq (fun u hu => hmin u y hu) hF
  have hF' : CuspFrame (R.vec y) ((-mink (R.vec y) (R.vec x))⁻¹ • R.vec x) e₁ (-e₂) := by
    rw [hqyx]
    have := hF.swap hq0
    rwa [smul_inv_smul₀ hq0.ne'] at this
  obtain ⟨c, m', idc, hc, hmc, -, hcont⟩ := cusp_polygon_H hN hP hH hyx.symm hyx' hLy hdy
    (by rw [hqyx]; exact hq) (fun u hu => by rw [hqyx]; exact hmin u x hu) hF'
  have hy0 : chart (R.vec x) e₁ e₂ (R.vec y) = 0 := by
    have := chart_smul_m hF (-mink (R.vec x) (R.vec y))
    rwa [smul_inv_smul₀ hq0.ne'] at this
  have hinv : ∀ k, IsCorner b M k →
      Contains (reflectPoly_i c m' (-mink (R.vec x) (R.vec y))) m' (inv (b k)) := fun k hk => by
    obtain ⟨v, hvx, hv⟩ := hcor k hk
    have hvy : v ≠ y := by
      rintro rfl; exact hb.ne_zero k (hv.trans hy0)
    have hsw := hF.chart_swap hq0 (R.null v) (ht_pos R hvx).ne' (hv ▸ hb.ne_zero k)
    rw [smul_inv_smul₀ hq0.ne'] at hsw
    have h := hcont v hvy
    rw [hsw, ← hv] at h
    have := ref_contains (q := -mink (R.vec x) (R.vec y)) hc.pos hc.periodic h
    rwa [ref_inv_conj_div hq0.ne'] at this
  obtain ⟨m, σ, -, -, hW, hWc⟩ := hb.exists_hull
  refine ⟨b, M, idx, hb, hm, ?_⟩
  rw [hb.G_eq_hull hW hWc]
  have := perim_mono (ref_convex hc hq0) hW (fun j => hinv _ (hb.corner_isCorner (σ j)))
  rw [ref_perim hc hq0, hc.perim_eq hmc] at this
  linarith

/-- **So `q ≥ K`** (Lemmas 4.1 and 4.2). -/
theorem q_ge_K (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) {x y : Fin N.V} (hyx : y ≠ x)
    (hxy : (x, y) ∈ N.dedges) (hyx' : (y, x) ∈ N.dedges) (hLx : N.linkCycleB x = true)
    (hLy : N.linkCycleB y = true) (hdx : N.deg x = 6) (hdy : N.deg y = 6)
    (hq : -mink (R.vec x) (R.vec y) < 1)
    (hmin : ∀ u v, u ≠ v → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec v))
    (hF : CuspFrame (R.vec x) ((-mink (R.vec x) (R.vec y))⁻¹ • R.vec y) e₁ e₂) :
    Kconst ≤ -mink (R.vec x) (R.vec y) := by
  obtain ⟨b, M, idx, hb, hm, hG⟩ := lemma_4_1 hN hP hyx hxy hyx' hLx hLy hdx hdy hq hmin hF
  exact (hb.lemma_4_2 hm).trans hG

/-- `K > 5/8`: `K - 5/8 = (1536√3 - 2613)/12168 > 0`. -/
theorem five_eighths_lt_K : (5 : ℝ) / 8 < Kconst := by
  have h : (171 : ℝ) / 100 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [Kconst]; linarith

end Informal

end

end IdealPrime
