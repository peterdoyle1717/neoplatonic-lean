import FixedSep.Matching

/-!
# E1c, packet 5, part 1: the blend, its loads, and the path dual bound

Fixed-base §4's collar for any net and any rows; part 2 puts it on the net about a cone point. Two rows, `q` (outer)
and `q'` (inner), are blended by weights `χ` into `blendRow q q' χ = q + χ (q' − q)` (fixed-base (16)). Two
families of reference angles, `α` (outer) and `β` (inner), are blended face by face into
`blendRef α β θ̄ = α + θ̄ (β − α)`, with `θ̄ = meanBlend N χ` the mean of `χ` over the face's corners. The
references' corner sum at `v`, minus `2π`, is `α`'s, plus `χ v` times the difference of `β`'s and `α`'s, plus the
load `blendLoad = Σ_{T ∋ v} (θ̄_T − χ_v)(β − α)_{T,v}` (fixed-base (22)); the loads sum to zero when `β` and `α`
have equal face sums wherever `θ̄ ≠ 0` and equal corner sums wherever `χ ≠ 0` (fixed-base (23)). On one face,
`face_margin_persist` bounds the blended row's angles against `q`'s, and so against the references. Loads of zero sum
whose support is joined to a root by face paths of at most `n` edges, all vertices but the last distinct, have dual size
at most `√(3n) Σ|x|/τ`, which replaces fixed-base's annular Poincaré, (21) and (24) (E1c's plan, departure (c)).

The math desk's note 1 on E1c's plan: E1c's departures from fixed-base §4 make the cones' share of `e`
`O(K^{−1/4} log³K)`, not the proof's `K^{−1/2} log³K`, so the Lean proof gives `e → 0`, not the proof's rate.

* `cornerStar`, `angleExcess_eq_cornerStar`, `cornerStar_add`, `cornerStar_sub`, `cornerStar_mul_left`,
  `cornerStar_congr`, `cornerStar_le_cornerStar`, `abs_cornerStar_le`, `sum_cornerStar`, `cornerStar_one`: sums of a
  corner function over the corners at a vertex;
* `blendRow`, `meanBlend`, `blendRef`, `blendLoad`: the blend;
* `sum_blendRef`, `cornerStar_blendRef`, `refDefect_eq_blendLoad`, `sum_blendLoad`, `abs_blendLoad_le`,
  `blendLoad_eq_zero`: the references and the loads;
* `meanBlend_const`, `meanBlend_mem_Icc`, `abs_meanBlend_sub_le`: the mean;
* `angle_blendRow_of_one`, `angle_blendRow_of_zero`, `blendRow_face_bounds`, `blendRef_face_bounds`: one face;
* `abs_sub_le_path`, `dualLe_rootPaths`: the path dual bound.
-/

set_option autoImplicit false

namespace FixedSep.BlendLoad

noncomputable section

open FixedSep Net Set SeamLoad ConeNet
open scoped Real

variable {N : Net}

/-! ## Corner sums at a vertex -/

/-- The sum at `v` of a corner function `θ`: its values at the corners at `v` of `N`'s faces. -/
def cornerStar (N : Net) (θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ) (v : Fin N.V) : ℝ :=
  (N.faces.map fun f => ∑ j, if N.faceVertex f j = v then θ f j else 0).sum

theorem angleExcess_eq_cornerStar (q : Fin N.V → ℝ) (v : Fin N.V) :
    N.angleExcess q v = cornerStar N (N.angle q) v - 2 * π := rfl

theorem cornerStar_add (θ θ' : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ) (v : Fin N.V) :
    cornerStar N (fun f j => θ f j + θ' f j) v = cornerStar N θ v + cornerStar N θ' v := by
  unfold cornerStar
  rw [← lsum_add]
  refine lsum_congr fun f _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem cornerStar_sub (θ θ' : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ) (v : Fin N.V) :
    cornerStar N (fun f j => θ f j - θ' f j) v = cornerStar N θ v - cornerStar N θ' v := by
  unfold cornerStar
  rw [← lsum_sub]
  refine lsum_congr fun f _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem cornerStar_mul_left (c : ℝ) (θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ) (v : Fin N.V) :
    cornerStar N (fun f j => c * θ f j) v = c * cornerStar N θ v := by
  unfold cornerStar
  rw [← lsum_mul_left]
  refine lsum_congr fun f _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem cornerStar_congr {θ θ' : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ} {v : Fin N.V}
    (h : ∀ f ∈ N.faces, ∀ j, N.faceVertex f j = v → θ f j = θ' f j) :
    cornerStar N θ v = cornerStar N θ' v := by
  unfold cornerStar
  refine lsum_congr fun f hf => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · exact h f hf j hj
  · rfl

theorem cornerStar_le_cornerStar {θ θ' : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ} {v : Fin N.V}
    (h : ∀ f ∈ N.faces, ∀ j, N.faceVertex f j = v → θ f j ≤ θ' f j) :
    cornerStar N θ v ≤ cornerStar N θ' v := by
  unfold cornerStar
  refine lsum_le_lsum fun f hf => Finset.sum_le_sum fun j _ => ?_
  split_ifs with hj
  · exact h f hf j hj
  · exact le_rfl

/-- A corner function bounded by `b` at the corners at `v` has corner sum at most `b` times their number. -/
theorem abs_cornerStar_le {θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ} {v : Fin N.V} {b : ℝ}
    (hb : ∀ f ∈ N.faces, ∀ j, N.faceVertex f j = v → |θ f j| ≤ b) :
    |cornerStar N θ v| ≤ b * cornerStar N (fun _ _ => 1) v := by
  have e1 : cornerStar N (fun _ _ => b) v = b * cornerStar N (fun _ _ => 1) v := by
    rw [← cornerStar_mul_left]
    simp
  have e2 : cornerStar N (fun _ _ => -b) v = -(b * cornerStar N (fun _ _ => 1) v) := by
    rw [← e1, ← neg_one_mul (cornerStar N (fun _ _ => b) v), ← cornerStar_mul_left]
    simp
  have h1 := cornerStar_le_cornerStar (θ := θ) (θ' := fun _ _ => b) (v := v)
    fun f hf j hj => (le_abs_self _).trans (hb f hf j hj)
  have h2 := cornerStar_le_cornerStar (θ := fun _ _ => -b) (θ' := θ) (v := v)
    fun f hf j hj => neg_le_of_abs_le (hb f hf j hj)
  rw [e1] at h1
  rw [e2] at h2
  exact abs_le.2 ⟨h2, h1⟩

/-- Summed over the vertices, corner sums give the face sums. -/
theorem sum_cornerStar (θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ) :
    ∑ v, cornerStar N θ v = (N.faces.map fun f => ∑ j, θ f j).sum := by
  have h := incidence_pairing θ (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  exact h

/-- On a closed triangulated surface, `v` is a corner of `deg v` faces. -/
theorem cornerStar_one (h : N.IsTriSurface) (v : Fin N.V) :
    cornerStar N (fun _ _ => 1) v = N.deg v := by
  have e := vertex_star_sum h v (fun _ _ => (1 : ℝ)) (fun _ => 1) (fun _ _ _ _ _ _ => rfl)
  rw [cornerStar, e]
  simp

/-! ## The blend -/

/-- The blended row `q + χ (q' − q)` (fixed-base (16)): `q'` where `χ = 1`, `q` where `χ = 0`. -/
def blendRow {ι : Type*} (q q' χ : ι → ℝ) : ι → ℝ := fun v => q v + χ v * (q' v - q v)

/-- The mean of `χ` over the three corners of `f` (fixed-base's `θ_T`). -/
def meanBlend (N : Net) (χ : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) : ℝ :=
  (∑ j, χ (N.faceVertex f j)) / 3

/-- The blended reference `α + θ̄ (β − α)` on each face (fixed-base's references). -/
def blendRef {F : Type*} (α β : F → Fin 3 → ℝ) (θbar : F → ℝ) : F → Fin 3 → ℝ :=
  fun f j => α f j + θbar f * (β f j - α f j)

/-- The load at `v` (fixed-base (22)): `Σ_{T ∋ v} (θ̄_T − χ_v) (β − α)_{T,v}`. -/
def blendLoad (N : Net) (α β : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ)
    (θbar : Fin N.V × Fin N.V × Fin N.V → ℝ) (χ : Fin N.V → ℝ) (v : Fin N.V) : ℝ :=
  cornerStar N (fun f j => (θbar f - χ v) * (β f j - α f j)) v

/-- The references sum to `π` on a face where `α` does, and `β` does unless `θ̄ = 0`. -/
theorem sum_blendRef {F : Type*} {α β : F → Fin 3 → ℝ} {θbar : F → ℝ} {f : F}
    (hα : ∑ j, α f j = π) (hβ : θbar f = 0 ∨ ∑ j, β f j = π) : ∑ j, blendRef α β θbar f j = π := by
  have e : ∑ j, blendRef α β θbar f j = ∑ j, α f j + θbar f * (∑ j, β f j - ∑ j, α f j) := by
    simp only [blendRef, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [e, hα]
  rcases hβ with h | h
  · rw [h]; ring
  · rw [h]; ring

/-- **The defect identity** (fixed-base (22)–(23)): the references' corner sum at `v` minus `2π` is `α`'s, plus
`χ v` times the difference of `β`'s and `α`'s, plus the load. -/
theorem cornerStar_blendRef (α β : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ)
    (θbar : Fin N.V × Fin N.V × Fin N.V → ℝ) (χ : Fin N.V → ℝ) (v : Fin N.V) :
    cornerStar N (blendRef α β θbar) v - 2 * π = (cornerStar N α v - 2 * π) +
      χ v * (cornerStar N β v - cornerStar N α v) + blendLoad N α β θbar χ v := by
  have e : blendRef α β θbar = fun f j => (α f j + χ v * (β f j - α f j)) +
      (θbar f - χ v) * (β f j - α f j) := by
    funext f j
    simp only [blendRef]
    ring
  rw [e, cornerStar_add, cornerStar_add, cornerStar_mul_left, cornerStar_sub, blendLoad]
  ring

/-- Where `α`'s star is flat, and `β`'s is too unless `χ v = 0`, the references' defect is the load. -/
theorem refDefect_eq_blendLoad {α β : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ}
    {θbar : Fin N.V × Fin N.V × Fin N.V → ℝ} {χ : Fin N.V → ℝ} {v : Fin N.V}
    (hα : cornerStar N α v = 2 * π) (hβ : χ v = 0 ∨ cornerStar N β v = 2 * π) :
    cornerStar N (blendRef α β θbar) v - 2 * π = blendLoad N α β θbar χ v := by
  rw [cornerStar_blendRef α β θbar χ v, hα]
  rcases hβ with h | h
  · rw [h]; ring
  · rw [h]; ring

/-- **The zero sum** (fixed-base (23)): the loads sum to `0` when `β` and `α` have equal face sums wherever
`θ̄ ≠ 0`, and equal corner sums wherever `χ ≠ 0`. -/
theorem sum_blendLoad {α β : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ}
    {θbar : Fin N.V × Fin N.V × Fin N.V → ℝ} {χ : Fin N.V → ℝ}
    (hf : ∀ f ∈ N.faces, θbar f = 0 ∨ ∑ j, β f j = ∑ j, α f j)
    (hv : ∀ v, χ v = 0 ∨ cornerStar N β v = cornerStar N α v) :
    ∑ v, blendLoad N α β θbar χ v = 0 := by
  have e : ∀ v, blendLoad N α β θbar χ v =
      cornerStar N (fun f j => θbar f * (β f j - α f j)) v -
        χ v * (cornerStar N β v - cornerStar N α v) := by
    intro v
    rw [blendLoad, ← cornerStar_sub, ← cornerStar_mul_left, ← cornerStar_sub]
    refine cornerStar_congr fun f _ j _ => ?_
    ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, sum_cornerStar]
  have h1 : (N.faces.map fun f => ∑ j, θbar f * (β f j - α f j)).sum = 0 := by
    have h0 : ∀ f ∈ N.faces, ∑ j, θbar f * (β f j - α f j) = 0 := by
      intro f hf'
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      rcases hf f hf' with h | h
      · rw [h, zero_mul]
      · rw [h, sub_self, mul_zero]
    rw [lsum_congr h0]
    simp
  have h2 : ∑ v, χ v * (cornerStar N β v - cornerStar N α v) = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rcases hv v with h | h
    · rw [h, zero_mul]
    · rw [h, sub_self, mul_zero]
  rw [h1, h2, sub_zero]

/-- The load at `v` is at most `b` times the number of corners at `v`, `b` bounding each corner's term. -/
theorem abs_blendLoad_le {α β : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ}
    {θbar : Fin N.V × Fin N.V × Fin N.V → ℝ} {χ : Fin N.V → ℝ} {v : Fin N.V} {b : ℝ}
    (hb : ∀ f ∈ N.faces, ∀ j, N.faceVertex f j = v → |θbar f - χ v| * |β f j - α f j| ≤ b) :
    |blendLoad N α β θbar χ v| ≤ b * cornerStar N (fun _ _ => 1) v :=
  abs_cornerStar_le fun f hf j hj => by rw [abs_mul]; exact hb f hf j hj

/-- The load vanishes at `v` when `θ̄ = χ v` on every face at `v`. -/
theorem blendLoad_eq_zero {α β : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ}
    {θbar : Fin N.V × Fin N.V × Fin N.V → ℝ} {χ : Fin N.V → ℝ} {v : Fin N.V}
    (h : ∀ f ∈ N.faces, ∀ j, N.faceVertex f j = v → θbar f = χ v) :
    blendLoad N α β θbar χ v = 0 := by
  have := abs_blendLoad_le (α := α) (β := β) (θbar := θbar) (χ := χ) (v := v) (b := 0) fun f hf j hj => by
    rw [h f hf j hj, sub_self, abs_zero, zero_mul]
  rw [zero_mul] at this
  exact abs_nonpos_iff.1 this

/-! ## The mean of the blend on a face -/

theorem meanBlend_const {χ : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V} {c : ℝ}
    (h : ∀ j, χ (N.faceVertex f j) = c) : meanBlend N χ f = c := by
  simp only [meanBlend, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem meanBlend_mem_Icc {χ : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (h : ∀ j, χ (N.faceVertex f j) ∈ Icc (0 : ℝ) 1) : meanBlend N χ f ∈ Icc (0 : ℝ) 1 := by
  simp only [meanBlend, Fin.sum_univ_three]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [mem_Icc] at h0 h1 h2 ⊢
  constructor <;> linarith

/-- The mean of `χ` on a face is within `2κ/3` of `χ` at each corner, `κ` bounding `χ`'s differences there. -/
theorem abs_meanBlend_sub_le {χ : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V} {κ : ℝ}
    (hκ : ∀ j k, |χ (N.faceVertex f j) - χ (N.faceVertex f k)| ≤ κ) (j : Fin 3) :
    |meanBlend N χ f - χ (N.faceVertex f j)| ≤ 2 * κ / 3 := by
  have e : meanBlend N χ f - χ (N.faceVertex f j) =
      (∑ k, (χ (N.faceVertex f k) - χ (N.faceVertex f j))) / 3 := by
    simp only [meanBlend, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hj : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rw [Fin.sum_univ_three]
  rcases hj j with rfl | rfl | rfl
  · rw [sub_self, zero_add]
    have := abs_add_le (χ (N.faceVertex f 1) - χ (N.faceVertex f 0)) (χ (N.faceVertex f 2) - χ (N.faceVertex f 0))
    linarith [hκ 1 0, hκ 2 0]
  · rw [sub_self, add_zero]
    have := abs_add_le (χ (N.faceVertex f 0) - χ (N.faceVertex f 1)) (χ (N.faceVertex f 2) - χ (N.faceVertex f 1))
    linarith [hκ 0 1, hκ 2 1]
  · rw [sub_self, add_zero]
    have := abs_add_le (χ (N.faceVertex f 0) - χ (N.faceVertex f 2)) (χ (N.faceVertex f 1) - χ (N.faceVertex f 2))
    linarith [hκ 0 2, hκ 1 2]

/-! ## The blended row on a face -/

theorem angle_blendRow_of_one {q q' χ : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (h : ∀ j, χ (N.faceVertex f j) = 1) (j : Fin 3) : N.angle (blendRow q q' χ) f j = N.angle q' f j := by
  refine rowAngle_congr (fun i => ?_) j
  show blendRow q q' χ (N.faceVertex f i) = q' (N.faceVertex f i)
  simp only [blendRow, h]
  ring

theorem angle_blendRow_of_zero {q q' χ : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (h : ∀ j, χ (N.faceVertex f j) = 0) (j : Fin 3) : N.angle (blendRow q q' χ) f j = N.angle q f j := by
  refine rowAngle_congr (fun i => ?_) j
  show blendRow q q' χ (N.faceVertex f i) = q (N.faceVertex f i)
  simp only [blendRow, h]
  ring

/-- **The blended row on one face** (`face_margin_persist`): from a face where `q`'s sines are at least `τ`, with
`q' − q` varying by at most `η` and bounded by `G` there, and `χ` in `[0, 1]` varying by at most `κ`, the blended
row's angles are within `(4/τ)(η + κ G)` of `q`'s and its sines at least `3τ/4`, once `η + κ G ≤ τ²/16`. -/
theorem blendRow_face_bounds {q q' χ : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V} {τ η G κ : ℝ}
    (hτ : 0 < τ) (hf : ∀ j, τ ≤ Real.sin (N.angle q f j))
    (hη : ∀ j k, |(q' (N.faceVertex f j) - q (N.faceVertex f j)) -
      (q' (N.faceVertex f k) - q (N.faceVertex f k))| ≤ η)
    (hG : ∀ j, |q' (N.faceVertex f j) - q (N.faceVertex f j)| ≤ G)
    (hχ : ∀ j, χ (N.faceVertex f j) ∈ Icc (0 : ℝ) 1)
    (hκ : ∀ j k, |χ (N.faceVertex f j) - χ (N.faceVertex f k)| ≤ κ)
    (hsmall : η + κ * G ≤ τ ^ 2 / 16) (j : Fin 3) :
    3 * τ / 4 ≤ Real.sin (N.angle (blendRow q q' χ) f j) ∧
      |N.angle (blendRow q q' χ) f j - N.angle q f j| ≤ 4 / τ * (η + κ * G) := by
  set φ : Fin N.V → ℝ := fun v => χ v * (q' v - q v) with hφ
  have hB : ∀ j k, |φ (N.faceVertex f j) - φ (N.faceVertex f k)| ≤ η + κ * G := by
    intro j k
    have e : φ (N.faceVertex f j) - φ (N.faceVertex f k) =
        χ (N.faceVertex f j) * ((q' (N.faceVertex f j) - q (N.faceVertex f j)) -
          (q' (N.faceVertex f k) - q (N.faceVertex f k))) +
        (χ (N.faceVertex f j) - χ (N.faceVertex f k)) * (q' (N.faceVertex f k) - q (N.faceVertex f k)) := by
      simp only [hφ]
      ring
    rw [e]
    have hχj := hχ j
    rw [mem_Icc] at hχj
    have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG k)
    calc _ ≤ |χ (N.faceVertex f j) * ((q' (N.faceVertex f j) - q (N.faceVertex f j)) -
            (q' (N.faceVertex f k) - q (N.faceVertex f k)))| +
          |(χ (N.faceVertex f j) - χ (N.faceVertex f k)) * (q' (N.faceVertex f k) - q (N.faceVertex f k))| :=
          abs_add_le _ _
      _ = |χ (N.faceVertex f j)| * |(q' (N.faceVertex f j) - q (N.faceVertex f j)) -
            (q' (N.faceVertex f k) - q (N.faceVertex f k))| +
          |χ (N.faceVertex f j) - χ (N.faceVertex f k)| * |q' (N.faceVertex f k) - q (N.faceVertex f k)| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * η + κ * G := by
          gcongr
          · rw [abs_of_nonneg hχj.1]; exact hχj.2
          · exact hη j k
          · exact (abs_nonneg _).trans (hκ j k)
          · exact hκ j k
          · exact hG k
      _ = η + κ * G := by ring
  have e : blendRow q q' χ = q + (1 : ℝ) • φ := by
    funext v
    simp [blendRow, hφ]
  obtain ⟨h1, h2⟩ := face_margin_persist (N := N) (s := 1) hτ hf hB hsmall ⟨zero_le_one, le_rfl⟩
  rw [e]
  refine ⟨h1 j, ?_⟩
  have := h2 j
  rwa [mul_one] at this

/-- **Trial minus reference on one face**: with `β = angle q'` and `q`'s angles within `ε` of `α` there, the
blended row's angles are within `(4/τ)(η + κ G) + (4/τ) η + 2ε` of the references `α + θ̄ (β − α)`, `θ̄ ∈ [0, 1]`,
and `β − α` is within `(4/τ) η + ε` of `0`. -/
theorem blendRef_face_bounds {q q' χ : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    {α : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ} {θbar : Fin N.V × Fin N.V × Fin N.V → ℝ} {τ η G κ ε : ℝ}
    (hτ : 0 < τ) (hf : ∀ j, τ ≤ Real.sin (N.angle q f j))
    (hη : ∀ j k, |(q' (N.faceVertex f j) - q (N.faceVertex f j)) -
      (q' (N.faceVertex f k) - q (N.faceVertex f k))| ≤ η)
    (hG : ∀ j, |q' (N.faceVertex f j) - q (N.faceVertex f j)| ≤ G)
    (hχ : ∀ j, χ (N.faceVertex f j) ∈ Icc (0 : ℝ) 1)
    (hκ : ∀ j k, |χ (N.faceVertex f j) - χ (N.faceVertex f k)| ≤ κ)
    (hsmall : η + κ * G ≤ τ ^ 2 / 16) (hα : ∀ j, |N.angle q f j - α f j| ≤ ε)
    (hθ : θbar f ∈ Icc (0 : ℝ) 1) (j : Fin 3) :
    |N.angle q' f j - α f j| ≤ 4 / τ * η + ε ∧
      3 * τ / 4 ≤ Real.sin (N.angle q' f j) ∧
      |N.angle (blendRow q q' χ) f j - blendRef α (N.angle q') θbar f j| ≤
        4 / τ * (η + κ * G) + (4 / τ * η + ε) + ε := by
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0)
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ 0 0)
  -- `β`: the blend with `χ = 1`
  have hone : blendRow q q' (fun _ => (1 : ℝ)) = q' := by
    funext v; simp [blendRow]
  obtain ⟨hs1, hb1⟩ := blendRow_face_bounds (χ := fun _ => (1 : ℝ)) (κ := 0) hτ hf hη hG
    (fun _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ => by simp) (by nlinarith) j
  rw [hone] at hs1 hb1
  rw [zero_mul, add_zero] at hb1
  have hd : |N.angle q' f j - α f j| ≤ 4 / τ * η + ε := by
    calc |N.angle q' f j - α f j| ≤ |N.angle q' f j - N.angle q f j| + |N.angle q f j - α f j| :=
          abs_sub_le _ _ _
      _ ≤ 4 / τ * η + ε := add_le_add hb1 (hα j)
  refine ⟨hd, hs1, ?_⟩
  obtain ⟨-, hb⟩ := blendRow_face_bounds hτ hf hη hG hχ hκ hsmall j
  rw [mem_Icc] at hθ
  have e : N.angle (blendRow q q' χ) f j - blendRef α (N.angle q') θbar f j =
      (N.angle (blendRow q q' χ) f j - N.angle q f j) + (N.angle q f j - α f j) -
        θbar f * (N.angle q' f j - α f j) := by
    simp only [blendRef]; ring
  have h3 : |θbar f * (N.angle q' f j - α f j)| ≤ 4 / τ * η + ε := by
    rw [abs_mul, abs_of_nonneg hθ.1]
    calc θbar f * |N.angle q' f j - α f j| ≤ 1 * (4 / τ * η + ε) :=
          mul_le_mul hθ.2 hd (abs_nonneg _) zero_le_one
      _ = 4 / τ * η + ε := one_mul _
  have h2 := hα j
  rw [e]
  rw [abs_le] at hb h2 h3 ⊢
  constructor <;> linarith [hb.1, hb.2, h2.1, h2.2, h3.1, h3.2]

/-! ## The path dual bound -/

/-- Along a path of `m` edges whose first `m` vertices are distinct, consecutive vertices corners of a common face, a
row's end values differ by at most `√(3m) √(energy)/τ`. -/
theorem abs_sub_le_path {q : Fin N.V → ℝ} {τ : ℝ} (hτ : 0 < τ) (hq : N.SineMargin q τ) (φ : Fin N.V → ℝ)
    {m : ℕ} {w : ℕ → Fin N.V} (hw : ∀ i < m, ∀ j < m, w i = w j → i = j)
    (hadj : ∀ i < m, ∃ f ∈ N.faces, ∃ a b : Fin 3,
      N.faceVertex f a = w i ∧ N.faceVertex f b = w (i + 1)) :
    |φ (w 0) - φ (w m)| ≤ √(3 * m) * √(N.energy q φ) / τ := by
  haveI : Nonempty (Fin N.V × Fin N.V × Fin N.V) := ⟨(w 0, w 0, w 0)⟩
  choose! F hF a b ha hb using hadj
  have htel : φ (w 0) - φ (w m) = ∑ i ∈ Finset.range m, (φ (w i) - φ (w (i + 1))) := by
    exact (Finset.sum_range_sub' (fun i => φ (w i)) m).symm
  have hd : ∀ i ∈ Finset.range m, (φ (w i) - φ (w (i + 1))) ^ 2 ≤ N.energyFormT q φ φ (F i) / τ ^ 2 := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [← ha i hi', ← hb i hi']
    exact sq_sub_le_energyFormT φ hτ (hq _ (hF i hi')) _ _
  have hsumE : ∑ i ∈ Finset.range m, N.energyFormT q φ φ (F i) ≤ 3 * N.energy q φ :=
    sum_energyFormT_path_le hτ hq φ hw F hF (fun i hi => ⟨_, ha i hi⟩)
  rw [htel]
  calc |∑ i ∈ Finset.range m, (φ (w i) - φ (w (i + 1)))|
      ≤ ∑ i ∈ Finset.range m, 1 * |φ (w i) - φ (w (i + 1))| := by
        simp only [one_mul]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ √(∑ _i ∈ Finset.range m, (1 : ℝ) ^ 2) *
          √(∑ i ∈ Finset.range m, |φ (w i) - φ (w (i + 1))| ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(m : ℝ) * √(3 * N.energy q φ / τ ^ 2) := by
        gcongr
        · simp
        · simp_rw [sq_abs]
          calc ∑ i ∈ Finset.range m, (φ (w i) - φ (w (i + 1))) ^ 2
              ≤ ∑ i ∈ Finset.range m, N.energyFormT q φ φ (F i) / τ ^ 2 := Finset.sum_le_sum hd
            _ = (∑ i ∈ Finset.range m, N.energyFormT q φ φ (F i)) / τ ^ 2 := by rw [Finset.sum_div]
            _ ≤ 3 * N.energy q φ / τ ^ 2 := by gcongr
    _ = √(3 * m) * √(N.energy q φ) / τ := by
        rw [Real.sqrt_div' _ (sq_nonneg τ), Real.sqrt_sq hτ.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
        ring

/-- **The path dual bound**: loads of zero sum, each vertex where the load is nonzero joined to a root `o` by a path of
at most `n` edges whose vertices before the last are distinct and whose consecutive vertices are corners of a common
face, have dual size at most `√(3n) · Σ|x| / τ` (`Σ x φ = Σ x (φ − φ o)`, and `abs_sub_le_path`). -/
theorem dualLe_rootPaths {q : Fin N.V → ℝ} {free : Finset (Fin N.V)} {τ : ℝ} (hτ : 0 < τ)
    (hq : N.SineMargin q τ) {x : Fin N.V → ℝ} (hsum : ∑ v, x v = 0) {o : Fin N.V} {n : ℕ}
    (hpath : ∀ v, x v ≠ 0 → ∃ m ≤ n, ∃ w : ℕ → Fin N.V, w 0 = v ∧ w m = o ∧
      (∀ i < m, ∀ j < m, w i = w j → i = j) ∧
      ∀ i < m, ∃ f ∈ N.faces, ∃ a b : Fin 3, N.faceVertex f a = w i ∧ N.faceVertex f b = w (i + 1)) :
    N.DualLe free q x (√(3 * n) * (∑ v, |x v|) / τ) := by
  intro φ _
  have hE0 : 0 ≤ N.energy q φ := energy_nonneg hτ hq φ
  have e : ∑ v, x v * φ v = ∑ v, x v * (φ v - φ o) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero]
  rw [e]
  have hv : ∀ v, x v * (φ v - φ o) ≤ |x v| * (√(3 * n) * √(N.energy q φ) / τ) := by
    intro v
    by_cases hx : x v = 0
    · rw [hx, zero_mul, abs_zero, zero_mul]
    obtain ⟨m, hmn, w, hw0, hwm, hw, hadj⟩ := hpath v hx
    have h := abs_sub_le_path hτ hq φ hw hadj
    rw [hw0, hwm] at h
    have hmn' : √(3 * (m : ℝ)) ≤ √(3 * n) := Real.sqrt_le_sqrt (by gcongr)
    calc x v * (φ v - φ o) ≤ |x v * (φ v - φ o)| := le_abs_self _
      _ = |x v| * |φ v - φ o| := abs_mul _ _
      _ ≤ |x v| * (√(3 * n) * √(N.energy q φ) / τ) := by
          gcongr
          exact h.trans (by gcongr)
  calc ∑ v, x v * (φ v - φ o) ≤ ∑ v, |x v| * (√(3 * n) * √(N.energy q φ) / τ) := Finset.sum_le_sum fun v _ => hv v
    _ = √(3 * n) * (∑ v, |x v|) / τ * √(N.energy q φ) := by
        rw [← Finset.sum_mul]
        ring

end

end FixedSep.BlendLoad
