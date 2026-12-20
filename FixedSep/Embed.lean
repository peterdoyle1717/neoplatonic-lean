import FixedSep.Develop
import FixedSep.ConvexTurn

/-!
# F, packet 5: the embedding

`notes/f-realization/PLAN.md`, packet 5, as the math desk accepted it
(`neoconvex-archive/math-desk/audits/f-realization-plan-2026-11-02/CHECK.md`): the development `z` of packet 3
embeds the disk, its boundary the hexagon `Hₖ = z (p₅ₖ) = z (p₋ₖ)` that packet 4 makes convex. `Developed` and
`Turning` are (D) and (T) as packet 3 proves them, the angles and turns left as parameters; `InTri z y f` says
that `y` lies in the open developed triangle of the face `f`, `InHex` that it lies strictly inside the hexagon.

* `exists_off_lines`, `exists_generic`: a nonempty open set holds a point on no line through the ends of a disk
  edge;
* `face_winding`: (WN) for a developed disk face;
* `hex_convex`, `hex_left`, `hex_inside`, `hex_outside`: (CT) and (WN) for the hexagon;
* `angAt`, `disk_sum`, `hex_sum`: the angle subtended at a generic point by each directed edge, 0 at the hub, is
  antisymmetric, so its sum over the faces is 0 (`sum_faces_eq_zero`): the disk faces wind as much as the hexagon;
* `disk_degree_one`: (N), the number of disk faces whose open triangle holds a generic `y` is 1 inside the hexagon and 0
  outside; `face_unique`, so at most one does;
* `starArg`, `exists_face_near`: at a free vertex `x`, the angles subtended at `y` by the edges opposite `x` sum to a
  function continuous at `z x`, equal there to the angle sum `2π` and at a generic `y` to `2π` times the number of
  faces at `x` whose open triangle holds `y`; so generic points near `z x` lie in a face at `x`;
* `free_inside`, `pos_inj`, `corner_of_closed`, `development_embeds`: (E), every free vertex strictly inside the
  hexagon, distinct vertices other than `h₀` at distinct positions, and a vertex other than `h₀` in the closed
  triangle of a disk face a corner of it.
-/

set_option autoImplicit false

namespace FixedSep.Embed

open FixedSep Net DualCocycle Develop ConvexTurn
open Complex Finset
open scoped Real

noncomputable section

variable {N : Net}

/-! ## The setting -/

/-- (D) as packet 3 proves it, the angles a parameter: each disk face developed counterclockwise, the edge from
corner `j` to corner `j + 2` the edge to corner `j + 1` turned left by `θ f j ∈ (0, π)` and scaled. -/
def Developed (N : Net) (h₀ : Fin N.V) (z : Fin N.V → ℂ) (θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ) : Prop :=
  ∀ f ∈ N.faces, (¬∃ a, N.faceVertex f a = h₀) → ∀ j : Fin 3,
    z (N.faceVertex f (j + 1)) ≠ z (N.faceVertex f j) ∧ 0 < θ f j ∧ θ f j < π ∧
      ∃ ρ : ℝ, 0 < ρ ∧ z (N.faceVertex f (j + 2)) - z (N.faceVertex f j) =
        ρ * exp (θ f j * I) * (z (N.faceVertex f (j + 1)) - z (N.faceVertex f j))

/-- (T) as packet 3 proves it, the turns a parameter: the boundary turns left by `τ pᵢ ∈ (0, π)` at each pin `pᵢ`,
the six turns summing to `2π`. -/
def Turning (N : Net) (h₀ : Fin N.V) (z : Fin N.V → ℂ) (τ : Fin N.V → ℝ) : Prop :=
  (∀ i : ℕ, 0 < τ (N.lv h₀ i) ∧ τ (N.lv h₀ i) < π ∧ ∃ r : ℝ, 0 < r ∧
    z (N.lv h₀ (i + 5)) - z (N.lv h₀ i) = r * exp (τ (N.lv h₀ i) * I) * (z (N.lv h₀ i) - z (N.lv h₀ (i + 1)))) ∧
  ∑ i ∈ range 6, τ (N.lv h₀ i) = 2 * π

/-- `y` lies in the open developed triangle of the face `f`. -/
def InTri (z : Fin N.V → ℂ) (y : ℂ) (f : Fin N.V × Fin N.V × Fin N.V) : Prop :=
  0 < orient (z f.1) (z f.2.1) y ∧ 0 < orient (z f.2.1) (z f.2.2) y ∧ 0 < orient (z f.2.2) (z f.1) y

instance (z : Fin N.V → ℂ) (y : ℂ) (f : Fin N.V × Fin N.V × Fin N.V) : Decidable (InTri z y f) := by
  unfold InTri
  infer_instance

/-- `y` lies strictly left of every edge of the hexagon `Hₖ = z (p₅ₖ)`: strictly inside it. -/
def InHex (N : Net) (h₀ : Fin N.V) (z : Fin N.V → ℂ) (y : ℂ) : Prop :=
  ∀ k < 6, 0 < orient (z (N.lv h₀ (5 * k))) (z (N.lv h₀ (5 * (k + 1)))) y

instance (h₀ : Fin N.V) (z : Fin N.V → ℂ) (y : ℂ) : Decidable (InHex N h₀ z y) := by
  unfold InHex
  infer_instance

/-- The angle subtended at `y` by the directed edge `x → x'`, 0 at the hub. -/
def angAt (N : Net) (h₀ : Fin N.V) (z : Fin N.V → ℂ) (y : ℂ) (x x' : Fin N.V) : ℝ :=
  if x = h₀ ∨ x' = h₀ then 0 else arg ((z x' - y) / (z x - y))

variable {h₀ : Fin N.V} {z : Fin N.V → ℂ} {θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ} {τ : Fin N.V → ℝ}

/-! ## Points off finitely many lines -/

theorem orient_add_perp (a b y : ℂ) (t : ℝ) :
    orient a b (y + t * I * (b - a)) = orient a b y + t * Complex.normSq (b - a) := by
  simp only [orient, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
  ring

theorem continuous_orient (a b : ℂ) : Continuous fun y => orient a b y := by
  unfold orient
  fun_prop

theorem norm_perp (t : ℝ) (d : ℂ) : ‖(t : ℂ) * I * d‖ = |t| * ‖d‖ := by
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- A nonempty open set holds a point on none of finitely many lines. -/
theorem exists_off_lines (L : List (ℂ × ℂ)) : ∀ U : Set ℂ, IsOpen U → U.Nonempty → (∀ p ∈ L, p.1 ≠ p.2) →
    ∃ y ∈ U, ∀ p ∈ L, orient p.1 p.2 y ≠ 0 := by
  induction L with
  | nil =>
    intro U _ hne _
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, hy, fun p hp => by simp at hp⟩
  | cons p L ih =>
    intro U hU hne hL
    have hp : p.2 - p.1 ≠ 0 := sub_ne_zero.2 (hL p List.mem_cons_self).symm
    have hn : 0 < ‖p.2 - p.1‖ := norm_pos_iff.2 hp
    have hU' : IsOpen (U ∩ {y | orient p.1 p.2 y ≠ 0}) :=
      hU.inter (isOpen_ne_fun (continuous_orient p.1 p.2) continuous_const)
    have hne' : (U ∩ {y | orient p.1 p.2 y ≠ 0}).Nonempty := by
      obtain ⟨y, hy⟩ := hne
      by_cases h0 : orient p.1 p.2 y = 0
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU y hy
        have ht : 0 < ε / (2 * ‖p.2 - p.1‖) := div_pos hε (mul_pos two_pos hn)
        refine ⟨y + ((ε / (2 * ‖p.2 - p.1‖) : ℝ) : ℂ) * I * (p.2 - p.1), hball ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_perp, abs_of_pos ht,
            div_mul_eq_mul_div, mul_div_mul_right _ _ hn.ne']
          linarith
        · show orient p.1 p.2 _ ≠ 0
          rw [orient_add_perp, h0, zero_add]
          exact mul_ne_zero ht.ne' (Complex.normSq_pos.2 hp).ne'
      · exact ⟨y, hy, h0⟩
    obtain ⟨y, ⟨hyU, hy0⟩, hyL⟩ := ih _ hU' hne' (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    refine ⟨y, hyU, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hy0
    · exact hyL q hq

/-! ## Orientation and arguments -/

theorem orient_swap (a b c : ℂ) : orient b a c = -orient a b c := by
  simp only [orient, Complex.sub_re, Complex.sub_im]; ring

theorem im_div_eq (a b y : ℂ) : ((b - y) / (a - y)).im = orient a b y / Complex.normSq (a - y) := by
  rw [Complex.div_im]
  simp only [orient, Complex.sub_re, Complex.sub_im]
  ring

theorem ne_of_orient_ne {a b y : ℂ} (h : orient a b y ≠ 0) : a ≠ y ∧ b ≠ y :=
  ⟨fun e => h (by rw [e, orient_self_left]), fun e => h (by rw [e, orient_self_right])⟩

/-- Off the line through `a` and `b`, the angle from `b` to `a` seen from `y` is minus the angle from `a` to `b`. -/
theorem arg_div_swap {a b y : ℂ} (h : orient a b y ≠ 0) :
    arg ((a - y) / (b - y)) = -arg ((b - y) / (a - y)) := by
  have hn : Complex.normSq (a - y) ≠ 0 := (Complex.normSq_pos.2 (sub_ne_zero.2 (ne_of_orient_ne h).1)).ne'
  have him : ((b - y) / (a - y)).im ≠ 0 := by
    rw [im_div_eq]
    exact div_ne_zero h hn
  rw [show (a - y) / (b - y) = ((b - y) / (a - y))⁻¹ from (inv_div _ _).symm, Complex.arg_inv,
    if_neg fun hπ => him (Complex.arg_eq_pi_iff.1 hπ).2]

/-! ## Sums -/

theorem list_sum_ite_const {ι : Type*} (l : List ι) (p : ι → Prop) [DecidablePred p] (c : ℝ) :
    (l.map fun x => if p x then c else 0).sum = c * (l.filter fun x => p x).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    by_cases h : p x
    · rw [if_pos h, if_pos (decide_eq_true h), List.length_cons, Nat.cast_succ]
      ring
    · rw [if_neg h, if_neg (show ¬decide (p x) = true by simpa using h), zero_add]

theorem sum_six_reindex (F : ℕ → ℝ) (hF : ∀ k, F (k + 6) = F k) :
    ∑ j ∈ range 6, F (5 * j + 5) = ∑ k ∈ range 6, F k := by
  have e10 : F 10 = F 4 := hF 4
  have e15 : F 15 = F 3 := (hF 9).trans (hF 3)
  have e20 : F 20 = F 2 := ((hF 14).trans (hF 8)).trans (hF 2)
  have e25 : F 25 = F 1 := (((hF 19).trans (hF 13)).trans (hF 7)).trans (hF 1)
  have e30 : F 30 = F 0 := ((((hF 24).trans (hF 18)).trans (hF 12)).trans (hF 6)).trans (hF 0)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, mul_one, Nat.reduceMul,
    Nat.reduceAdd, e10, e15, e20, e25, e30]
  ring

/-- Over the faces, an edge's indicator picks out the one face holding it. -/
theorem sum_faces_ite (hN : N.ClosedOriented) {e : Fin N.V × Fin N.V} (he : e ∈ N.dedges) (c : ℝ) :
    (N.faces.map fun f => if e ∈ fedges f then c else 0).sum = c := by
  obtain ⟨f₀, hf₀, he₀⟩ := List.mem_flatMap.1 (show e ∈ N.faces.flatMap fedges from he)
  rw [List.sum_map_eq_nsmul_single f₀]
  · rw [if_pos he₀, @List.count_eq_one_of_mem _ instBEqOfDecidableEq _ _ _ (faces_nodup hN) hf₀, one_smul]
  · intro f hne hf
    rw [if_neg]
    intro he'
    exact hne (face_eq_of_dedge hN hf hf₀ he' he₀)

/-! ## The developed disk faces -/

theorem ne_of_DF (hD : Developed N h₀ z θ) {x x' : Fin N.V} (h : DF N h₀ x x') : z x ≠ z x' := by
  obtain ⟨f, hf, hno, hmem⟩ := h
  obtain ⟨j, rfl, rfl⟩ := exists_corner_of_mem_fedges hmem
  exact (hD f hf hno j).1.symm

/-- A nonempty open set holds a point on no line through the ends of a disk edge. -/
theorem exists_generic (hz : ∀ x x', DF N h₀ x x' → z x ≠ z x') {U : Set ℂ} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ y ∈ U, ∀ x x', DF N h₀ x x' → orient (z x) (z x') y ≠ 0 := by
  obtain ⟨y, hyU, hy⟩ := exists_off_lines ((N.dedges.filter fun d => DF N h₀ d.1 d.2).map
    fun d => (z d.1, z d.2)) U hU hne (fun p hp => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hp
      exact hz d.1 d.2 (of_decide_eq_true (List.mem_filter.1 hd).2))
  exact ⟨y, hyU, fun x x' h => hy (z x, z x') (List.mem_map.2 ⟨(x, x'), List.mem_filter.2
    ⟨mem_dedges_of_DF h, decide_eq_true h⟩, rfl⟩)⟩

theorem orient_face_pos (hD : Developed N h₀ z θ) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (hno : ¬∃ a, N.faceVertex f a = h₀) : 0 < orient (z f.1) (z f.2.1) (z f.2.2) := by
  obtain ⟨hne, h0, hπ, ρ, hρ, hrot⟩ := hD f hf hno 0
  exact orient_pos_of_rotate hρ h0 hπ hne hrot

/-- (WN) for a developed disk face and a generic point. -/
theorem face_winding (hD : Developed N h₀ z θ) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (hno : ¬∃ a, N.faceVertex f a = h₀) {y : ℂ} (hy : ∀ x x', DF N h₀ x x' → orient (z x) (z x') y ≠ 0) :
    arg ((z f.2.1 - y) / (z f.1 - y)) + arg ((z f.2.2 - y) / (z f.2.1 - y)) + arg ((z f.1 - y) / (z f.2.2 - y)) =
      if InTri z y f then 2 * π else 0 := by
  have hpos := orient_face_pos hD hf hno
  split_ifs with hc
  · exact winding_triangle_inside hpos hc.1 hc.2.1 hc.2.2
  · apply winding_triangle_outside hpos
    have h1 : orient (z f.1) (z f.2.1) y ≠ 0 := hy _ _ (DF_corner hf hno 0)
    have h2 : orient (z f.2.1) (z f.2.2) y ≠ 0 := hy _ _ (DF_corner hf hno 1)
    have h3 : orient (z f.2.2) (z f.1) y ≠ 0 := hy _ _ (DF_corner hf hno 2)
    by_contra hc'
    push Not at hc'
    exact hc ⟨lt_of_le_of_ne hc'.1 h1.symm, lt_of_le_of_ne hc'.2.1 h2.symm, lt_of_le_of_ne hc'.2.2 h3.symm⟩

/-! ## The hexagon -/

/-- The hexagon edge `Hₖ → Hₖ₊₁` is a disk edge. -/
theorem hex_DF (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6) (k : ℕ) :
    DF N h₀ (N.lv h₀ (5 * k)) (N.lv h₀ (5 * (k + 1))) := by
  have e := DF_hex_rev hN hL h6 (5 * k + 5)
  rwa [(FlatMargins.lv_eq_iff hN hL h6 (5 * k + 5 + 1) (5 * k)).2 (by omega),
    show 5 * k + 5 = 5 * (k + 1) by ring] at e

theorem hex_eq (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6) {m n : ℕ}
    (h : m % 6 = n % 6) : z (N.lv h₀ (5 * m)) = z (N.lv h₀ (5 * n)) :=
  congrArg z ((FlatMargins.lv_eq_iff hN hL h6 (5 * m) (5 * n)).2 (by omega))

theorem hex_period (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6) (k : ℕ) :
    z (N.lv h₀ (5 * (k + 6))) = z (N.lv h₀ (5 * k)) :=
  hex_eq hN hL h6 (by omega)

theorem hex_tau_period (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6) (k : ℕ) :
    τ (N.lv h₀ (5 * (k + 6) + 5)) = τ (N.lv h₀ (5 * k + 5)) :=
  congrArg τ ((FlatMargins.lv_eq_iff hN hL h6 _ _).2 (by omega))

theorem hex_tau_sum (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hT : Turning N h₀ z τ) : ∑ k ∈ range 6, τ (N.lv h₀ (5 * k + 5)) = 2 * π :=
  (sum_six_reindex (fun i => τ (N.lv h₀ i))
    fun k => congrArg τ ((FlatMargins.lv_eq_iff hN hL h6 (k + 6) k).2 (by omega))).trans hT.2

/-- (T) along the hexagon: the step `Hₖ₊₁ → Hₖ₊₂` is the step `Hₖ → Hₖ₊₁` turned left by `τ` at `Hₖ₊₁` and
scaled. -/
theorem hex_turns (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hT : Turning N h₀ z τ) :
    ∃ r : ℕ → ℝ, (∀ k, 0 < r k) ∧ ∀ k, z (N.lv h₀ (5 * (k + 2))) - z (N.lv h₀ (5 * (k + 1))) =
      r k * exp (τ (N.lv h₀ (5 * k + 5)) * I) * (z (N.lv h₀ (5 * (k + 1))) - z (N.lv h₀ (5 * k))) := by
  choose r hr hrT using fun i => (hT.1 i).2.2
  refine ⟨fun k => r (5 * k + 5), fun k => hr _, fun k => ?_⟩
  have e := hrT (5 * k + 5)
  rw [show 5 * (k + 2) = 5 * k + 5 + 5 by ring, show 5 * (k + 1) = 5 * k + 5 by ring,
    congrArg z ((FlatMargins.lv_eq_iff hN hL h6 (5 * k) (5 * k + 5 + 1)).2 (by omega))]
  exact e

/-- (CT) for the hexagon: each vertex lies strictly left of every edge line but the two edges at it. -/
theorem hex_convex (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) (hT : Turning N h₀ z τ) {k j : ℕ} (hkj : k + 2 ≤ j) (hjn : j < k + 6) :
    0 < orient (z (N.lv h₀ (5 * k))) (z (N.lv h₀ (5 * (k + 1)))) (z (N.lv h₀ (5 * j))) := by
  obtain ⟨r, hr, hturn⟩ := hex_turns hN hL h6 hT
  exact convex_of_turns (fun k => z (N.lv h₀ (5 * k))) r (fun k => τ (N.lv h₀ (5 * k + 5)))
    (hex_period hN hL h6) (ne_of_DF hD (hex_DF hN hL h6 0)).symm hr hturn (fun k => (hT.1 _).1)
    (fun k => (hT.1 _).2.1) (hex_tau_period hN hL h6) (hex_tau_sum hN hL h6 hT) hkj hjn

/-- Every hexagon vertex lies on the closed left of every hexagon edge line. -/
theorem hex_left (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) (hT : Turning N h₀ z τ) (k j : ℕ) :
    0 ≤ orient (z (N.lv h₀ (5 * k))) (z (N.lv h₀ (5 * (k + 1)))) (z (N.lv h₀ (5 * j))) := by
  rw [hex_eq (z := z) hN hL h6 (show j % 6 = (k + (j % 6 + 6 - k % 6) % 6) % 6 by omega)]
  set t := (j % 6 + 6 - k % 6) % 6
  have ht : t < 6 := Nat.mod_lt _ (by norm_num)
  rcases Nat.lt_or_ge t 2 with h2 | h2
  · interval_cases t
    · exact (orient_self_left _ _).ge
    · exact (orient_self_right _ _).ge
  · exact (hex_convex hN hL h6 hD hT (by omega) (by omega)).le

theorem hex_all (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6) {y : ℂ}
    (hy : InHex N h₀ z y) (k : ℕ) : 0 < orient (z (N.lv h₀ (5 * k))) (z (N.lv h₀ (5 * (k + 1)))) y := by
  rw [hex_eq (z := z) hN hL h6 (show k % 6 = k % 6 % 6 by omega),
    hex_eq (z := z) hN hL h6 (show (k + 1) % 6 = (k % 6 + 1) % 6 by omega)]
  exact hy _ (Nat.mod_lt _ (by norm_num))

/-- (WN) for the hexagon, inside. -/
theorem hex_inside (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hT : Turning N h₀ z τ) {y : ℂ} (hy : InHex N h₀ z y) :
    ∑ j ∈ range 6, arg ((z (N.lv h₀ (5 * (j + 1))) - y) / (z (N.lv h₀ (5 * j)) - y)) = 2 * π := by
  obtain ⟨r, hr, hturn⟩ := hex_turns hN hL h6 hT
  exact winding_turns_inside (fun k => z (N.lv h₀ (5 * k))) r (fun k => τ (N.lv h₀ (5 * k + 5)))
    (hex_period hN hL h6) hr hturn (fun k => (hT.1 _).1) (fun k => (hT.1 _).2.1) (hex_tau_sum hN hL h6 hT)
    (hex_all hN hL h6 hy)

/-- (WN) for the hexagon, outside: a point strictly right of a hexagon edge line. -/
theorem hex_outside (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hT : Turning N h₀ z τ) {y : ℂ} {k₀ : ℕ}
    (hy : orient (z (N.lv h₀ (5 * k₀))) (z (N.lv h₀ (5 * (k₀ + 1)))) y < 0) :
    ∑ j ∈ range 6, arg ((z (N.lv h₀ (5 * (j + 1))) - y) / (z (N.lv h₀ (5 * j)) - y)) = 0 := by
  obtain ⟨r, hr, hturn⟩ := hex_turns hN hL h6 hT
  exact winding_turns_outside (fun k => z (N.lv h₀ (5 * k))) r (fun k => τ (N.lv h₀ (5 * k + 5)))
    (hex_period hN hL h6) hr hturn (fun k => (hT.1 _).1) (fun k => (hT.1 _).2.1) (hex_tau_period hN hL h6)
    (hex_tau_sum hN hL h6 hT) hy

/-- A generic point is on no hexagon edge line `pₖ → pₖ₊₁`. -/
theorem hex_line (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6) {y : ℂ}
    (hy : ∀ x x', DF N h₀ x x' → orient (z x) (z x') y ≠ 0) (k : ℕ) :
    orient (z (N.lv h₀ k)) (z (N.lv h₀ (k + 1))) y ≠ 0 := by
  intro h0
  apply hy _ _ (DF_hex_rev hN hL h6 k)
  rw [orient_swap, h0, neg_zero]

/-! ## The angles subtended at a generic point -/

theorem angAt_of_ne {y : ℂ} {x x' : Fin N.V} (hx : x ≠ h₀) (hx' : x' ≠ h₀) :
    angAt N h₀ z y x x' = arg ((z x' - y) / (z x - y)) := by
  rw [angAt, if_neg (not_or.2 ⟨hx, hx'⟩)]

theorem angAt_hub_left {y : ℂ} (x' : Fin N.V) : angAt N h₀ z y h₀ x' = 0 := by
  rw [angAt, if_pos (Or.inl rfl)]

theorem angAt_hub_right {y : ℂ} (x : Fin N.V) : angAt N h₀ z y x h₀ = 0 := by
  rw [angAt, if_pos (Or.inr rfl)]

theorem angAt_swap (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6) {y : ℂ}
    (hy : ∀ x x', DF N h₀ x x' → orient (z x) (z x') y ≠ 0) {x x' : Fin N.V} (hd : (x, x') ∈ N.dedges) :
    angAt N h₀ z y x' x = -angAt N h₀ z y x x' := by
  by_cases hx : x = h₀
  · rw [hx, angAt_hub_left, angAt_hub_right, neg_zero]
  by_cases hx' : x' = h₀
  · rw [hx', angAt_hub_left, angAt_hub_right, neg_zero]
  rw [angAt_of_ne hx' hx, angAt_of_ne hx hx']
  rcases DF_or_hex hN hL hd hx hx' with h | ⟨k, rfl, rfl⟩
  · exact arg_div_swap (hy _ _ h)
  · exact arg_div_swap (hex_line hN hL h6 hy k)

theorem fin3_eq_add_one {j a : Fin 3} (h1 : j ≠ a) (h2 : j + 1 ≠ a) : j = a + 1 := by
  revert j a
  decide

theorem face_sum_rot (c : Fin N.V → Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    c f.1 f.2.1 + c f.2.1 f.2.2 + c f.2.2 f.1 =
      c (N.faceVertex f j) (N.faceVertex f (j + 1)) + c (N.faceVertex f (j + 1)) (N.faceVertex f (j + 2)) +
        c (N.faceVertex f (j + 2)) (N.faceVertex f j) := by
  rw [face_sum_eq c f, fsum_rot (fun k => c (N.faceVertex f k) (N.faceVertex f (k + 1))) j,
    fin3_add_one_add_one, fin3_add_two_add_one]

/-- A face's angle sum: its winding if it is a disk face, plus the angle of the hexagon edge it holds. -/
theorem face_split (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6) (y : ℂ)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    angAt N h₀ z y f.1 f.2.1 + angAt N h₀ z y f.2.1 f.2.2 + angAt N h₀ z y f.2.2 f.1 =
      (if ¬∃ a, N.faceVertex f a = h₀ then
        arg ((z f.2.1 - y) / (z f.1 - y)) + arg ((z f.2.2 - y) / (z f.2.1 - y)) + arg ((z f.1 - y) / (z f.2.2 - y))
        else 0) +
      ∑ k ∈ range 6, if (N.lv h₀ k, N.lv h₀ (k + 1)) ∈ fedges f then
        angAt N h₀ z y (N.lv h₀ k) (N.lv h₀ (k + 1)) else 0 := by
  by_cases hh : ∃ a, N.faceVertex f a = h₀
  · rw [if_neg (not_not.2 hh), zero_add]
    obtain ⟨a, ha⟩ := hh
    obtain ⟨k, hk6, hk1, hk2⟩ := hub_opposite hN hL hf ha
    rw [h6] at hk6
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
      have := (FlatMargins.lv_eq_iff hN hL h6 k k').1 hj1
      have := Finset.mem_range.1 hk'
      omega
    · intro hk
      exact absurd (Finset.mem_range.2 hk6) hk
  · rw [if_pos hh]
    have h1 : f.1 ≠ h₀ := fun e => hh ⟨0, e⟩
    have h2 : f.2.1 ≠ h₀ := fun e => hh ⟨1, e⟩
    have h3 : f.2.2 ≠ h₀ := fun e => hh ⟨2, e⟩
    rw [angAt_of_ne h1 h2, angAt_of_ne h2 h3, angAt_of_ne h3 h1, Finset.sum_eq_zero, add_zero]
    intro k _
    rw [if_neg]
    intro hm
    exact not_DF_hex hN hL k ⟨f, hf, hh, hm⟩

/-- The disk faces' windings and the hexagon edges' angles sum to 0. -/
theorem disk_sum (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6) {y : ℂ}
    (hy : ∀ x x', DF N h₀ x x' → orient (z x) (z x') y ≠ 0) :
    (N.faces.map fun f => if ¬∃ a, N.faceVertex f a = h₀ then
        arg ((z f.2.1 - y) / (z f.1 - y)) + arg ((z f.2.2 - y) / (z f.2.1 - y)) + arg ((z f.1 - y) / (z f.2.2 - y))
        else 0).sum + ∑ k ∈ range 6, angAt N h₀ z y (N.lv h₀ k) (N.lv h₀ (k + 1)) = 0 := by
  have e0 := sum_faces_eq_zero hN (angAt N h₀ z y) (fun x x' hd => angAt_swap hN hL h6 hy hd)
  rw [List.map_congr_left (fun f hf => face_split hN hL h6 y hf), List.sum_map_add, lsum_fsum] at e0
  refine Eq.trans ?_ e0
  congr 1
  exact Finset.sum_congr rfl fun k _ =>
    (sum_faces_ite hN (dedges_of_mem_linkArcs (lv_arc hN hL k)).2.1 _).symm

/-- The hexagon's winding at a generic point is minus the sum of the angles of the edges `pₖ → pₖ₊₁`. -/
theorem hex_sum (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6) {y : ℂ}
    (hy : ∀ x x', DF N h₀ x x' → orient (z x) (z x') y ≠ 0) :
    ∑ j ∈ range 6, arg ((z (N.lv h₀ (5 * (j + 1))) - y) / (z (N.lv h₀ (5 * j)) - y)) =
      -∑ k ∈ range 6, angAt N h₀ z y (N.lv h₀ k) (N.lv h₀ (k + 1)) := by
  have hF : ∀ k, arg ((z (N.lv h₀ (k + 6)) - y) / (z (N.lv h₀ (k + 6 + 1)) - y)) =
      arg ((z (N.lv h₀ k) - y) / (z (N.lv h₀ (k + 1)) - y)) := fun k => by
    rw [(FlatMargins.lv_eq_iff hN hL h6 (k + 6) k).2 (by omega),
      (FlatMargins.lv_eq_iff hN hL h6 (k + 6 + 1) (k + 1)).2 (by omega)]
  have e := sum_six_reindex (fun i => arg ((z (N.lv h₀ i) - y) / (z (N.lv h₀ (i + 1)) - y))) hF
  calc ∑ j ∈ range 6, arg ((z (N.lv h₀ (5 * (j + 1))) - y) / (z (N.lv h₀ (5 * j)) - y))
      = ∑ j ∈ range 6, arg ((z (N.lv h₀ (5 * j + 5)) - y) / (z (N.lv h₀ (5 * j + 5 + 1)) - y)) :=
        Finset.sum_congr rfl fun j _ => by
          rw [show 5 * (j + 1) = 5 * j + 5 by ring,
            (FlatMargins.lv_eq_iff hN hL h6 (5 * j) (5 * j + 5 + 1)).2 (by omega)]
    _ = ∑ k ∈ range 6, arg ((z (N.lv h₀ k) - y) / (z (N.lv h₀ (k + 1)) - y)) := e
    _ = ∑ k ∈ range 6, -angAt N h₀ z y (N.lv h₀ k) (N.lv h₀ (k + 1)) := Finset.sum_congr rfl fun k _ => by
          obtain ⟨h1, -, h2⟩ := lv_ne hN hL k
          rw [angAt_of_ne (Ne.symm h1) h2, arg_div_swap (hex_line hN hL h6 hy k)]
    _ = -∑ k ∈ range 6, angAt N h₀ z y (N.lv h₀ k) (N.lv h₀ (k + 1)) := Finset.sum_neg_distrib _

theorem sum_disk_winding (hD : Developed N h₀ z θ) {y : ℂ}
    (hy : ∀ x x', DF N h₀ x x' → orient (z x) (z x') y ≠ 0) :
    (N.faces.map fun f => if ¬∃ a, N.faceVertex f a = h₀ then
        arg ((z f.2.1 - y) / (z f.1 - y)) + arg ((z f.2.2 - y) / (z f.2.1 - y)) + arg ((z f.1 - y) / (z f.2.2 - y))
        else 0).sum =
      2 * π * (N.faces.filter fun f => (¬∃ a, N.faceVertex f a = h₀) ∧ InTri z y f).length := by
  rw [← list_sum_ite_const]
  congr 1
  refine List.map_congr_left fun f hf => ?_
  by_cases hh : ∃ a, N.faceVertex f a = h₀
  · rw [if_neg (not_not.2 hh), if_neg fun h => h.1 hh]
  · rw [if_pos hh, face_winding hD hf hh hy]
    by_cases hc : InTri z y f
    · rw [if_pos hc, if_pos ⟨hh, hc⟩]
    · rw [if_neg hc, if_neg fun h => hc h.2]

/-! ## (N) -/

/-- (N): at a point on no line through the ends of a disk edge, the number of disk faces whose open developed
triangle holds it is 1 inside the hexagon and 0 outside. -/
theorem disk_degree_one (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) (hT : Turning N h₀ z τ) {y : ℂ}
    (hy : ∀ x x', DF N h₀ x x' → orient (z x) (z x') y ≠ 0) :
    (N.faces.filter fun f => (¬∃ a, N.faceVertex f a = h₀) ∧ InTri z y f).length =
      if InHex N h₀ z y then 1 else 0 := by
  have e : 2 * π * ((N.faces.filter fun f => (¬∃ a, N.faceVertex f a = h₀) ∧ InTri z y f).length : ℝ) =
      ∑ j ∈ range 6, arg ((z (N.lv h₀ (5 * (j + 1))) - y) / (z (N.lv h₀ (5 * j)) - y)) := by
    have e1 := disk_sum hN hL h6 hy
    rw [sum_disk_winding hD hy] at e1
    rw [hex_sum hN hL h6 hy]
    linarith
  obtain ⟨L, hLe⟩ : ∃ L, (N.faces.filter fun f => (¬∃ a, N.faceVertex f a = h₀) ∧ InTri z y f).length = L :=
    ⟨_, rfl⟩
  rw [hLe] at e ⊢
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  split_ifs with hin
  · rw [hex_inside hN hL h6 hT hin] at e
    exact_mod_cast mul_left_cancel₀ hπ (e.trans (mul_one _).symm)
  · obtain ⟨k, -, hk⟩ : ∃ k < 6, orient (z (N.lv h₀ (5 * k))) (z (N.lv h₀ (5 * (k + 1)))) y ≤ 0 := by
      unfold InHex at hin
      push Not at hin
      exact hin
    rw [hex_outside hN hL h6 hT (lt_of_le_of_ne hk (hy _ _ (hex_DF hN hL h6 k)))] at e
    exact_mod_cast (mul_eq_zero.1 e).resolve_left hπ

/-- At a generic point, at most one disk face's open developed triangle holds it. -/
theorem face_unique (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) (hT : Turning N h₀ z τ) {y : ℂ}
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
  rw [disk_degree_one hN hL h6 hD hT hy] at hle
  split_ifs at hle <;> simp at hle

/-! ## More plane geometry -/

theorem orient_toward (a b c p : ℂ) (s : ℝ) :
    orient a b (p + s * (a + b + c - p - p - p)) = (1 - 3 * s) * orient a b p + s * orient a b c := by
  simp only [orient, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- A point on both lines at the corner `b` of a counterclockwise triangle is `b`. -/
theorem eq_of_orient_zero {a b c Q : ℂ} (h : 0 < orient a b c) (h1 : orient a b Q = 0) (h2 : orient b c Q = 0) :
    Q = b := by
  have e1 : orient a b c * (Q - b).re = (c - b).re * orient a b Q - (b - a).re * orient b c Q := by
    simp only [orient, Complex.sub_re, Complex.sub_im]; ring
  have e2 : orient a b c * (Q - b).im = (c - b).im * orient a b Q - (b - a).im * orient b c Q := by
    simp only [orient, Complex.sub_re, Complex.sub_im]; ring
  rw [h1, h2, mul_zero, mul_zero, sub_zero] at e1 e2
  have r0 := (mul_eq_zero.1 e1).resolve_left h.ne'
  have i0 := (mul_eq_zero.1 e2).resolve_left h.ne'
  exact sub_eq_zero.1 (Complex.ext (by rw [r0, Complex.zero_re]) (by rw [i0, Complex.zero_im]))

/-- Barycentric coordinates: the orientation against a line is affine. -/
theorem bary_orient (A B C P a b : ℂ) :
    orient A B C * orient a b P =
      orient B C P * orient a b A + orient C A P * orient a b B + orient A B P * orient a b C := by
  simp only [orient, Complex.sub_re, Complex.sub_im]; ring

theorem orient_split (A B C P : ℂ) : orient A B C = orient B C P + orient C A P + orient A B P := by
  simp only [orient, Complex.sub_re, Complex.sub_im]; ring

theorem eq_zero_of_bary {lA lB lC mA mB mC : ℝ} (hA : 0 ≤ lA) (hB : 0 ≤ lB) (hC : 0 ≤ lC) (hmA : 0 ≤ mA)
    (hmB : 0 ≤ mB) (hmC : 0 ≤ mC) (h : 0 = lA * mA + lB * mB + lC * mC) :
    lA * mA = 0 ∧ lB * mB = 0 ∧ lC * mC = 0 := by
  have := mul_nonneg hA hmA
  have := mul_nonneg hB hmB
  have := mul_nonneg hC hmC
  exact ⟨by linarith, by linarith, by linarith⟩

theorem isOpen_tri (a b c : ℂ) : IsOpen {y | 0 < orient a b y ∧ 0 < orient b c y ∧ 0 < orient c a y} :=
  (isOpen_lt continuous_const (continuous_orient a b)).inter
    ((isOpen_lt continuous_const (continuous_orient b c)).inter (isOpen_lt continuous_const (continuous_orient c a)))

/-- Near a point on the closed left of a line, there are points strictly right of it. -/
theorem exists_near_right {a b p : ℂ} (hab : a ≠ b) (hp : orient a b p ≤ 0) {δ : ℝ} (hδ : 0 < δ) :
    (Metric.ball p δ ∩ {y | orient a b y < 0}).Nonempty := by
  have hd : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hn : 0 < ‖b - a‖ := norm_pos_iff.2 hd
  have ht : 0 < δ / (2 * ‖b - a‖) := div_pos hδ (mul_pos two_pos hn)
  refine ⟨p + ((-(δ / (2 * ‖b - a‖)) : ℝ) : ℂ) * I * (b - a), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_perp, abs_neg, abs_of_pos ht,
      div_mul_eq_mul_div, mul_div_mul_right _ _ hn.ne']
    linarith
  · show orient a b _ < 0
    rw [orient_add_perp]
    have := mul_pos ht (Complex.normSq_pos.2 hd)
    linarith

/-- Near a point of a closed counterclockwise triangle, there are points of the open triangle. -/
theorem exists_near_inside {a b c p : ℂ} (h : 0 < orient a b c) (h1 : 0 ≤ orient a b p) (h2 : 0 ≤ orient b c p)
    (h3 : 0 ≤ orient c a p) {δ : ℝ} (hδ : 0 < δ) :
    (Metric.ball p δ ∩ {y | 0 < orient a b y ∧ 0 < orient b c y ∧ 0 < orient c a y}).Nonempty := by
  have hD0 : 0 ≤ ‖a + b + c - p - p - p‖ := norm_nonneg _
  obtain ⟨s, hs⟩ : ∃ s, s = min (1 / 3) (δ / (2 * (‖a + b + c - p - p - p‖ + 1))) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ lt_min (by norm_num) (div_pos hδ (by positivity))
  have hs3 : s ≤ 1 / 3 := hs ▸ min_le_left _ _
  have hsδ : s ≤ δ / (2 * (‖a + b + c - p - p - p‖ + 1)) := hs ▸ min_le_right _ _
  refine ⟨p + (s : ℂ) * (a + b + c - p - p - p), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs0]
    have hq : δ / (2 * (‖a + b + c - p - p - p‖ + 1)) * ‖a + b + c - p - p - p‖ < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsδ hD0) hq
  · show 0 < orient a b _ ∧ 0 < orient b c _ ∧ 0 < orient c a _
    refine ⟨?_, ?_, ?_⟩
    · rw [orient_toward]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h1) (mul_pos hs0 h)
    · rw [show a + b + c - p - p - p = b + c + a - p - p - p by ring, orient_toward, orient_cycle a b c]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h2) (mul_pos hs0 h)
    · rw [show a + b + c - p - p - p = c + a + b - p - p - p by ring, orient_toward, orient_cycle b c a,
        orient_cycle a b c]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h3) (mul_pos hs0 h)

theorem continuousAt_map_sum {ι : Type*} (l : List ι) (g : ι → ℂ → ℝ) {y₀ : ℂ}
    (hg : ∀ i ∈ l, ContinuousAt (g i) y₀) : ContinuousAt (fun y => (l.map fun i => g i y).sum) y₀ := by
  induction l with
  | nil => simpa using continuousAt_const
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hg i List.mem_cons_self).add (ih fun i' h => hg i' (List.mem_cons_of_mem _ h))

theorem list_sum_map_sub {ι : Type*} (l : List ι) (g h : ι → ℝ) :
    (l.map fun i => g i - h i).sum = (l.map g).sum - (l.map h).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-! ## The angles at a vertex -/

/-- The angles at the corners at `x`, seen from `y`: at each corner `j` at `x`, the angle subtended at `y` by the
opposite edge. -/
def starArg (N : Net) (z : Fin N.V → ℂ) (x : Fin N.V) (y : ℂ) : ℝ :=
  (N.faces.map fun f => ∑ j, if N.faceVertex f j = x then
    arg ((z (N.faceVertex f (j + 2)) - y) / (z (N.faceVertex f (j + 1)) - y)) else 0).sum

/-- At its own position, the angles at a free vertex are its corner angles. -/
theorem starArg_self (hN : N.ClosedOriented) (hD : Developed N h₀ z θ) {x : Fin N.V} (hx : x ≠ h₀)
    (hadj : N.adjB h₀ x = false) : starArg N z x (z x) = BlendLoad.cornerStar N θ x := by
  unfold starArg BlendLoad.cornerStar
  refine congrArg List.sum (List.map_congr_left fun f hf => Finset.sum_congr rfl fun j _ => ?_)
  by_cases hj : N.faceVertex f j = x
  · rw [if_pos hj, if_pos hj]
    subst hj
    obtain ⟨hne, h0, hπ, ρ, hρ, hrot⟩ := hD f hf (disk_of_free_corner hN hf hx hadj) j
    rw [hrot, mul_div_assoc, div_self (sub_ne_zero.2 hne), mul_one]
    exact arg_ofReal_mul_exp hρ (by linarith [Real.pi_pos]) hπ.le
  · rw [if_neg hj, if_neg hj]

theorem continuousAt_starArg (hN : N.ClosedOriented) (hD : Developed N h₀ z θ) {x : Fin N.V} (hx : x ≠ h₀)
    (hadj : N.adjB h₀ x = false) : ContinuousAt (starArg N z x) (z x) := by
  have term : ∀ f ∈ N.faces, ∀ j : Fin 3, ContinuousAt (fun y => if N.faceVertex f j = x then
      arg ((z (N.faceVertex f (j + 2)) - y) / (z (N.faceVertex f (j + 1)) - y)) else 0) (z x) := by
    intro f hf j
    by_cases hj : N.faceVertex f j = x
    · simp only [if_pos hj]
      subst hj
      obtain ⟨hne, h0, hπ, ρ, hρ, hrot⟩ := hD f hf (disk_of_free_corner hN hf hx hadj) j
      have hb : z (N.faceVertex f (j + 1)) - z (N.faceVertex f j) ≠ 0 := sub_ne_zero.2 hne
      have him : ((z (N.faceVertex f (j + 2)) - z (N.faceVertex f j)) /
          (z (N.faceVertex f (j + 1)) - z (N.faceVertex f j))).im ≠ 0 := by
        rw [hrot, mul_div_assoc, div_self hb, mul_one, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
        exact (mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi h0 hπ)).ne'
      exact ContinuousAt.comp_of_eq (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr him)))
        ((continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id) hb) rfl
    · simp only [if_neg hj]
      exact continuousAt_const
  refine continuousAt_map_sum N.faces (fun f y => ∑ j, if N.faceVertex f j = x then
      arg ((z (N.faceVertex f (j + 2)) - y) / (z (N.faceVertex f (j + 1)) - y)) else 0) fun f hf => ?_
  simp only [Fin.sum_univ_three]
  exact ((term f hf 0).add (term f hf 1)).add (term f hf 2)

/-- At a corner at a free vertex, the angle subtended by the opposite edge is the face's winding less the angles of
the two edges at the vertex. -/
theorem corner_split (hN : N.ClosedOriented) (hD : Developed N h₀ z θ) {x : Fin N.V} (hx : x ≠ h₀)
    (hadj : N.adjB h₀ x = false) {y : ℂ} (hy : ∀ x x', DF N h₀ x x' → orient (z x) (z x') y ≠ 0)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (j : Fin 3) :
    (if N.faceVertex f j = x then arg ((z (N.faceVertex f (j + 2)) - y) / (z (N.faceVertex f (j + 1)) - y))
      else 0) =
      (if N.faceVertex f j = x then (if InTri z y f then 2 * π else 0) else 0) -
        (if N.faceVertex f j = x then
          angAt N h₀ z y x (N.faceVertex f (j + 1)) + angAt N h₀ z y (N.faceVertex f (j + 2)) x else 0) := by
  by_cases hj : N.faceVertex f j = x
  · rw [if_pos hj, if_pos hj, if_pos hj]
    have hno := disk_of_free_corner hN hf (a := j) (by rw [hj]; exact hx) (by rw [hj]; exact hadj)
    have hc : ∀ i, N.faceVertex f i ≠ h₀ := fun i e => hno ⟨i, e⟩
    have h1 : f.1 ≠ h₀ := hc 0
    have h2 : f.2.1 ≠ h₀ := hc 1
    have h3 : f.2.2 ≠ h₀ := hc 2
    have hW : angAt N h₀ z y f.1 f.2.1 + angAt N h₀ z y f.2.1 f.2.2 + angAt N h₀ z y f.2.2 f.1 =
        arg ((z f.2.1 - y) / (z f.1 - y)) + arg ((z f.2.2 - y) / (z f.2.1 - y)) +
          arg ((z f.1 - y) / (z f.2.2 - y)) := by
      rw [angAt_of_ne h1 h2, angAt_of_ne h2 h3, angAt_of_ne h3 h1]
    rw [face_sum_rot (angAt N h₀ z y) f j, face_winding hD hf hno hy, hj] at hW
    rw [← hW, angAt_of_ne (hc (j + 1)) (hc (j + 2))]
    ring
  · rw [if_neg hj, if_neg hj, if_neg hj, sub_zero]

/-- At a generic point, the angles at a free vertex sum to `2π` times the number of its faces holding the point. -/
theorem starArg_eq (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) {x : Fin N.V} (hx : x ≠ h₀) (hadj : N.adjB h₀ x = false) {y : ℂ}
    (hy : ∀ x x', DF N h₀ x x' → orient (z x) (z x') y ≠ 0) :
    starArg N z x y = (N.faces.map fun f => ∑ j, if N.faceVertex f j = x then
      (if InTri z y f then 2 * π else 0) else 0).sum := by
  have e0 := sum_corners_eq_zero hN (angAt N h₀ z y) (fun a b hd => angAt_swap hN hL h6 hy hd) x
  unfold starArg
  rw [List.map_congr_left fun f hf => Finset.sum_congr rfl fun j _ => corner_split hN hD hx hadj hy hf j]
  simp only [Finset.sum_sub_distrib]
  rw [list_sum_map_sub, e0, sub_zero]

/-- Generic points near a free vertex lie in the open triangle of a face at it. -/
theorem exists_face_near (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π)
    {x : Fin N.V} (hx : x ≠ h₀) (hadj : N.adjB h₀ x = false) :
    ∃ δ > 0, ∀ y, dist y (z x) < δ → (∀ a b, DF N h₀ a b → orient (z a) (z b) y ≠ 0) →
      ∃ f ∈ N.faces, (∃ j, N.faceVertex f j = x) ∧ InTri z y f := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (continuousAt_starArg hN hD hx hadj) π Real.pi_pos
  refine ⟨δ, hδ, fun y hyd hy => ?_⟩
  have hclose := hball hyd
  rw [starArg_self hN hD hx hadj, hflat x hx hadj] at hclose
  by_contra hno
  push Not at hno
  have h0 : starArg N z x y = 0 := by
    rw [starArg_eq hN hL h6 hD hx hadj hy]
    refine List.sum_eq_zero fun s hs => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : N.faceVertex f j = x
    · rw [if_pos hj, if_neg (hno f hf ⟨j, hj⟩)]
    · rw [if_neg hj]
  rw [h0, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hclose
  linarith [Real.pi_pos]

/-! ## (E) -/

/-- (E), first part: every free vertex lies strictly inside the hexagon. -/
theorem free_inside (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) (hT : Turning N h₀ z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π)
    {x : Fin N.V} (hx : x ≠ h₀) (hadj : N.adjB h₀ x = false) : InHex N h₀ z (z x) := by
  intro k _
  by_contra hle
  push Not at hle
  obtain ⟨δ, hδ, hnear⟩ := exists_face_near hN hL h6 hD hflat hx hadj
  obtain ⟨y, ⟨hyb, hyo⟩, hy⟩ := exists_generic (fun a b hab => ne_of_DF hD hab)
    (Metric.isOpen_ball.inter (isOpen_lt (continuous_orient _ _) continuous_const))
    (exists_near_right (ne_of_DF hD (hex_DF hN hL h6 k)) hle hδ)
  have hyo' : orient (z (N.lv h₀ (5 * k))) (z (N.lv h₀ (5 * (k + 1)))) y < 0 := hyo
  obtain ⟨f, hf, ⟨j, hj⟩, hin⟩ := hnear y (Metric.mem_ball.1 hyb) hy
  have hno := disk_of_free_corner hN hf (a := j) (by rw [hj]; exact hx) (by rw [hj]; exact hadj)
  have hmem : f ∈ N.faces.filter fun g => (¬∃ a, N.faceVertex g a = h₀) ∧ InTri z y g :=
    List.mem_filter.2 ⟨hf, decide_eq_true ⟨hno, hin⟩⟩
  have hlen := List.length_pos_of_mem hmem
  rw [disk_degree_one hN hL h6 hD hT hy] at hlen
  split_ifs at hlen with hin'
  · exact absurd (hex_all hN hL h6 hin' k) (not_lt.2 hyo'.le)
  · exact lt_irrefl 0 hlen

/-- Distinct corners of a disk face have distinct positions. -/
theorem corner_pos_ne (hD : Developed N h₀ z θ) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (hno : ¬∃ a, N.faceVertex f a = h₀) {j j' : Fin 3} (h : j ≠ j') :
    z (N.faceVertex f j) ≠ z (N.faceVertex f j') := by
  rcases (show j' = j + 1 ∨ j' = j + 2 by revert j j'; decide) with rfl | rfl
  · exact (hD f hf hno j).1.symm
  · have e := (hD f hf hno (j + 2)).1
    rwa [fin3_add_two_add_one] at e

/-- Hexagon vertices with distinct indices mod 6 have distinct positions. -/
theorem hex_inj (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) (hT : Turning N h₀ z τ) {m n : ℕ} (h : m % 6 ≠ n % 6) :
    z (N.lv h₀ (5 * m)) ≠ z (N.lv h₀ (5 * n)) := by
  intro e
  rw [hex_eq (z := z) hN hL h6 (show n % 6 = (m + (n % 6 + 6 - m % 6) % 6) % 6 by omega)] at e
  obtain ⟨d, hd⟩ : ∃ d, d = (n % 6 + 6 - m % 6) % 6 := ⟨_, rfl⟩
  rw [← hd] at e
  have hd6 : d < 6 := hd ▸ Nat.mod_lt _ (by norm_num)
  have hd0 : d ≠ 0 := by omega
  rcases Nat.lt_or_ge d 2 with h2 | h2
  · obtain rfl : d = 1 := by omega
    exact ne_of_DF hD (hex_DF hN hL h6 m) e
  · have := hex_convex hN hL h6 hD hT (k := m) (j := m + d) (by omega) (by omega)
    rw [← e, orient_self_left] at this
    exact lt_irrefl 0 this

theorem free_ne_pin (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) (hT : Turning N h₀ z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π)
    {x : Fin N.V} (hx : x ≠ h₀) (hadj : N.adjB h₀ x = false) (i : ℕ) : z x ≠ z (N.lv h₀ i) := by
  intro e
  have h1 := hex_all hN hL h6 (free_inside hN hL h6 hD hT hflat hx hadj) (5 * i)
  rw [e, show z (N.lv h₀ i) = z (N.lv h₀ (5 * (5 * i))) from
    congrArg z ((FlatMargins.lv_eq_iff hN hL h6 _ _).2 (by omega)), orient_self_left] at h1
  exact lt_irrefl 0 h1

/-- (E), second part: distinct vertices other than `h₀` have distinct positions. -/
theorem pos_inj (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) (hT : Turning N h₀ z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π)
    {x x' : Fin N.V} (hx : x ≠ h₀) (hx' : x' ≠ h₀) (h : z x = z x') : x = x' := by
  by_contra hne
  cases hax : N.adjB h₀ x <;> cases hax' : N.adjB h₀ x'
  · obtain ⟨δ, hδ, hn⟩ := exists_face_near hN hL h6 hD hflat hx hax
    obtain ⟨δ', hδ', hn'⟩ := exists_face_near hN hL h6 hD hflat hx' hax'
    obtain ⟨y, hyU, hy⟩ := exists_generic (fun a b hab => ne_of_DF hD hab) Metric.isOpen_ball
      ⟨z x, Metric.mem_ball_self (lt_min hδ hδ')⟩
    have hyd : dist y (z x) < min δ δ' := Metric.mem_ball.1 hyU
    obtain ⟨f, hf, ⟨j, hj⟩, hin⟩ := hn y (lt_of_lt_of_le hyd (min_le_left _ _)) hy
    obtain ⟨f', hf', ⟨j', hj'⟩, hin'⟩ := hn' y (by rw [← h]; exact lt_of_lt_of_le hyd (min_le_right _ _)) hy
    have hno := disk_of_free_corner hN hf (a := j) (by rw [hj]; exact hx) (by rw [hj]; exact hax)
    have hno' := disk_of_free_corner hN hf' (a := j') (by rw [hj']; exact hx') (by rw [hj']; exact hax')
    obtain rfl := face_unique hN hL h6 hD hT hy hf hf' hno hno' hin hin'
    have hjj : j ≠ j' := fun e => hne (by rw [← hj, ← hj', e])
    exact corner_pos_ne hD hf hno hjj (by rw [hj, hj', h])
  · obtain ⟨i', -, rfl⟩ := (FlatMargins.adjB_hub_iff hN hL h6 x').1 hax'
    exact free_ne_pin hN hL h6 hD hT hflat hx hax i' h
  · obtain ⟨i, -, rfl⟩ := (FlatMargins.adjB_hub_iff hN hL h6 x).1 hax
    exact free_ne_pin hN hL h6 hD hT hflat hx' hax' i h.symm
  · obtain ⟨i, hi, rfl⟩ := (FlatMargins.adjB_hub_iff hN hL h6 x).1 hax
    obtain ⟨i', hi', rfl⟩ := (FlatMargins.adjB_hub_iff hN hL h6 x').1 hax'
    have hii : i ≠ i' := fun e => hne (by rw [e])
    apply hex_inj hN hL h6 hD hT (m := 5 * i) (n := 5 * i') (by omega)
    rw [← congrArg z ((FlatMargins.lv_eq_iff hN hL h6 i (5 * (5 * i))).2 (by omega)),
      ← congrArg z ((FlatMargins.lv_eq_iff hN hL h6 i' (5 * (5 * i'))).2 (by omega))]
    exact h

/-- Every vertex other than `h₀` lies on the closed left of every hexagon edge line. -/
theorem closed_hex (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) (hT : Turning N h₀ z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π)
    {v : Fin N.V} (hv : v ≠ h₀) (k : ℕ) :
    0 ≤ orient (z (N.lv h₀ (5 * k))) (z (N.lv h₀ (5 * (k + 1)))) (z v) := by
  cases hadj : N.adjB h₀ v
  · exact (hex_all hN hL h6 (free_inside hN hL h6 hD hT hflat hv hadj) k).le
  · obtain ⟨i, -, rfl⟩ := (FlatMargins.adjB_hub_iff hN hL h6 v).1 hadj
    rw [show z (N.lv h₀ i) = z (N.lv h₀ (5 * (5 * i))) from
      congrArg z ((FlatMargins.lv_eq_iff hN hL h6 _ _).2 (by omega))]
    exact hex_left hN hL h6 hD hT k (5 * i)

/-- (E), third part: a vertex other than `h₀` in the closed developed triangle of a disk face is a corner of it. -/
theorem corner_of_closed (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) (hT : Turning N h₀ z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hno : ¬∃ a, N.faceVertex f a = h₀) {x : Fin N.V}
    (hx : x ≠ h₀) (h1 : 0 ≤ orient (z f.1) (z f.2.1) (z x)) (h2 : 0 ≤ orient (z f.2.1) (z f.2.2) (z x))
    (h3 : 0 ≤ orient (z f.2.2) (z f.1) (z x)) : ∃ j, N.faceVertex f j = x := by
  have hpos := orient_face_pos hD hf hno
  cases hadj : N.adjB h₀ x
  · obtain ⟨δ, hδ, hnear⟩ := exists_face_near hN hL h6 hD hflat hx hadj
    obtain ⟨y, ⟨hyb, hyin⟩, hy⟩ := exists_generic (fun a b hab => ne_of_DF hD hab)
      (Metric.isOpen_ball.inter (isOpen_tri _ _ _)) (exists_near_inside hpos h1 h2 h3 hδ)
    obtain ⟨f', hf', ⟨j, hj⟩, hin'⟩ := hnear y (Metric.mem_ball.1 hyb) hy
    have hno' := disk_of_free_corner hN hf' (a := j) (by rw [hj]; exact hx) (by rw [hj]; exact hadj)
    obtain rfl := face_unique hN hL h6 hD hT hy hf' hf hno' hno hin' hyin
    exact ⟨j, hj⟩
  · obtain ⟨i, -, rfl⟩ := (FlatMargins.adjB_hub_iff hN hL h6 x).1 hadj
    have hP : z (N.lv h₀ i) = z (N.lv h₀ (5 * (5 * i + 5 + 1))) :=
      congrArg z ((FlatMargins.lv_eq_iff hN hL h6 _ _).2 (by omega))
    rw [hP] at h1 h2 h3
    have hK := hex_convex hN hL h6 hD hT (k := 5 * i + 5) (j := 5 * i + 5 + 1 + 1) (by omega) (by omega)
    have hA0 : f.1 ≠ h₀ := fun e => hno ⟨0, e⟩
    have hB0 : f.2.1 ≠ h₀ := fun e => hno ⟨1, e⟩
    have hC0 : f.2.2 ≠ h₀ := fun e => hno ⟨2, e⟩
    have fin : ∀ v : Fin N.V, v ≠ h₀ →
        orient (z (N.lv h₀ (5 * (5 * i + 5)))) (z (N.lv h₀ (5 * (5 * i + 5 + 1)))) (z v) = 0 →
        orient (z (N.lv h₀ (5 * (5 * i + 5 + 1)))) (z (N.lv h₀ (5 * (5 * i + 5 + 1 + 1)))) (z v) = 0 →
        v = N.lv h₀ i := fun v hv e1 e2 =>
      pos_inj hN hL h6 hD hT hflat hv hx ((eq_of_orient_zero hK e1 e2).trans hP.symm)
    have b1 := bary_orient (z f.1) (z f.2.1) (z f.2.2) (z (N.lv h₀ (5 * (5 * i + 5 + 1))))
      (z (N.lv h₀ (5 * (5 * i + 5)))) (z (N.lv h₀ (5 * (5 * i + 5 + 1))))
    have b2 := bary_orient (z f.1) (z f.2.1) (z f.2.2) (z (N.lv h₀ (5 * (5 * i + 5 + 1))))
      (z (N.lv h₀ (5 * (5 * i + 5 + 1)))) (z (N.lv h₀ (5 * (5 * i + 5 + 1 + 1))))
    rw [orient_self_right (z (N.lv h₀ (5 * (5 * i + 5)))) (z (N.lv h₀ (5 * (5 * i + 5 + 1)))), mul_zero] at b1
    rw [orient_self_left (z (N.lv h₀ (5 * (5 * i + 5 + 1)))) (z (N.lv h₀ (5 * (5 * i + 5 + 1 + 1)))),
      mul_zero] at b2
    obtain ⟨pA, pB, pC⟩ := eq_zero_of_bary h2 h3 h1 (closed_hex hN hL h6 hD hT hflat hA0 _)
      (closed_hex hN hL h6 hD hT hflat hB0 _) (closed_hex hN hL h6 hD hT hflat hC0 _) b1
    obtain ⟨qA, qB, qC⟩ := eq_zero_of_bary h2 h3 h1 (closed_hex hN hL h6 hD hT hflat hA0 _)
      (closed_hex hN hL h6 hD hT hflat hB0 _) (closed_hex hN hL h6 hD hT hflat hC0 _) b2
    have hs := orient_split (z f.1) (z f.2.1) (z f.2.2) (z (N.lv h₀ (5 * (5 * i + 5 + 1))))
    rcases (show 0 < orient (z f.2.1) (z f.2.2) (z (N.lv h₀ (5 * (5 * i + 5 + 1)))) ∨
        0 < orient (z f.2.2) (z f.1) (z (N.lv h₀ (5 * (5 * i + 5 + 1)))) ∨
        0 < orient (z f.1) (z f.2.1) (z (N.lv h₀ (5 * (5 * i + 5 + 1)))) by
      by_contra hc
      push Not at hc
      obtain ⟨c1, c2, c3⟩ := hc
      linarith) with hA | hB | hC
    · exact ⟨0, fin _ hA0 ((mul_eq_zero.1 pA).resolve_left hA.ne') ((mul_eq_zero.1 qA).resolve_left hA.ne')⟩
    · exact ⟨1, fin _ hB0 ((mul_eq_zero.1 pB).resolve_left hB.ne') ((mul_eq_zero.1 qB).resolve_left hB.ne')⟩
    · exact ⟨2, fin _ hC0 ((mul_eq_zero.1 pC).resolve_left hC.ne') ((mul_eq_zero.1 qC).resolve_left hC.ne')⟩

/-- (E): every free vertex lies strictly inside the hexagon; distinct vertices other than `h₀` have distinct
positions; and a vertex other than `h₀` in the closed developed triangle of a disk face is a corner of it. -/
theorem development_embeds (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) (hT : Turning N h₀ z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π) :
    (∀ x, x ≠ h₀ → N.adjB h₀ x = false → InHex N h₀ z (z x)) ∧
      (∀ x x', x ≠ h₀ → x' ≠ h₀ → z x = z x' → x = x') ∧
      ∀ f ∈ N.faces, (¬∃ a, N.faceVertex f a = h₀) → ∀ x, x ≠ h₀ → 0 ≤ orient (z f.1) (z f.2.1) (z x) →
        0 ≤ orient (z f.2.1) (z f.2.2) (z x) → 0 ≤ orient (z f.2.2) (z f.1) (z x) → ∃ j, N.faceVertex f j = x :=
  ⟨fun _ hx hadj => free_inside hN hL h6 hD hT hflat hx hadj,
    fun _ _ hx hx' h => pos_inj hN hL h6 hD hT hflat hx hx' h,
    fun _ hf hno _ hx h1 h2 h3 => corner_of_closed hN hL h6 hD hT hflat hf hno hx h1 h2 h3⟩

end

end FixedSep.Embed
