import FixedSep.Embed

/-!
# F, packet 6: empty circles

For a counterclockwise developed face `(a, b, c)`: `liftA a b c` is the affine function equal to `|·|²` at the corners
(the plan's `A_t`), and `powDet a b c y` is `orient a b c` times the power `|y|² − liftA a b c y` of `y` for the
circumcircle. (LD), `local_empty`: across an edge whose two opposite angles sum to less than `π`, the far apex has
positive power. (EC), `empty_circle`: every vertex `x ≠ h₀` off a disk face has positive power for it.

(EC) departs from the plan's walk along a segment. If `z x` lies strictly right of an edge of a disk face, that edge is
not on the hexagon (`closed_hex`), and crossing it strictly increases `liftA` at `z x` (`lift_step`). So a disk face
maximizing `liftA` at `z x` has `z x` in its closed triangle, hence `x` as a corner (`corner_of_closed`), where `liftA`
is `|z x|²`; and a face off `x` falls strictly below that maximum.
-/

set_option autoImplicit false

namespace FixedSep.EmptyCircle

open FixedSep Net Develop ConvexTurn Embed
open Complex
open scoped Real ComplexConjugate

noncomputable section

variable {N : Net}

/-- `orient a b c` times the power of `y` for the circumcircle of `(a, b, c)`. -/
def powDet (a b c y : ℂ) : ℝ :=
  orient a b c * normSq y - orient y b c * normSq a - orient a y c * normSq b - orient a b y * normSq c

/-- The affine function equal to `|·|²` at `a`, `b` and `c`, in barycentric coordinates. -/
def liftA (a b c y : ℂ) : ℝ :=
  (orient y b c * normSq a + orient a y c * normSq b + orient a b y * normSq c) / orient a b c

/-- `liftA` of a face, at its listed rotation. -/
def liftF (z : Fin N.V → ℂ) (f : Fin N.V × Fin N.V × Fin N.V) (y : ℂ) : ℝ :=
  liftA (z f.1) (z f.2.1) (z f.2.2) y

/-- The two angles opposite an edge held both ways by disk faces sum to less than `π`. -/
def DiskGap (N : Net) (h₀ : Fin N.V) (θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ) : Prop :=
  ∀ f ∈ N.faces, ∀ f' ∈ N.faces, ∀ j j' : Fin 3, (¬∃ a, N.faceVertex f a = h₀) → (¬∃ a, N.faceVertex f' a = h₀) →
    N.faceVertex f' (j' + 1) = N.faceVertex f (j + 2) → N.faceVertex f' (j' + 2) = N.faceVertex f (j + 1) →
    θ f j + θ f' j' < π

/-! ## The power and the lift, in the plane -/

theorem powDet_eq_mul {a b c : ℂ} (h : orient a b c ≠ 0) (y : ℂ) :
    powDet a b c y = orient a b c * (normSq y - liftA a b c y) := by
  unfold powDet liftA
  field_simp
  ring

theorem liftA_rotate (a b c y : ℂ) : liftA b c a y = liftA a b c y := by
  unfold liftA
  rw [orient_cycle a b c, orient_cycle a y c, orient_cycle a b y, orient_cycle y b c]
  ring

theorem liftA_third {a b c : ℂ} (h : orient a b c ≠ 0) : liftA a b c c = normSq c := by
  have h1 : orient c b c = 0 := orient_self_left c b
  have h2 : orient a c c = 0 := orient_self_right a c
  unfold liftA
  rw [h1, h2, zero_mul, zero_mul, zero_add, zero_add, mul_div_cancel_left₀ _ h]

theorem liftF_corner (z : Fin N.V → ℂ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) (y : ℂ) :
    liftF z f y = liftA (z (N.faceVertex f (j + 1))) (z (N.faceVertex f (j + 2))) (z (N.faceVertex f j)) y := by
  obtain ⟨a, b, c⟩ := f
  fin_cases j
  · exact (liftA_rotate (z a) (z b) (z c) y).symm
  · exact ((liftA_rotate (z b) (z c) (z a) y).trans (liftA_rotate (z a) (z b) (z c) y)).symm
  · rfl

/-- Across the edge `a → b`, the difference of the two lifts vanishes on the edge's line and at `d` is the power. -/
theorem lift_cross {a b c d : ℂ} (hc : orient a b c ≠ 0) (hd : orient a b d ≠ 0) (y : ℂ) :
    liftA b a d y - liftA a b c y = orient a b y * powDet a b c d / (orient a b d * orient a b c) := by
  have key : -(orient y a d * normSq b + orient b y d * normSq a + orient b a y * normSq d) * orient a b c -
      (orient y b c * normSq a + orient a y c * normSq b + orient a b y * normSq c) * orient a b d =
      orient a b y * powDet a b c d := by
    simp only [powDet, orient, normSq_apply, sub_re, sub_im]; ring
  unfold liftA
  rw [orient_swap a b d, ← key]
  field_simp

theorem lift_lt {a b c d y : ℂ} (hc : 0 < orient a b c) (hd : 0 < orient b a d) (hy : orient a b y < 0)
    (hp : 0 < powDet a b c d) : liftA a b c y < liftA b a d y := by
  have hd' : orient a b d < 0 := by rw [orient_swap a b d] at hd; linarith
  have e := lift_cross hc.ne' hd'.ne y
  have hpos : 0 < orient a b y * powDet a b c d / (orient a b d * orient a b c) :=
    div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hy hp) (mul_neg_of_neg_of_pos hd' hc)
  linarith

theorem powDet_eq_im (a b c d : ℂ) :
    powDet a b c d = -(((a - c) * (b - d)) * conj ((b - c) * (a - d))).im := by
  simp only [powDet, orient, normSq_apply, mul_im, mul_re, conj_re, conj_im, sub_re, sub_im]
  ring

/-- (LD) in the plane: `b − c` is `a − c` turned by `α`, `a − d` is `b − d` turned by `β`, and `α + β < π`. -/
theorem powDet_pos_of_angles {a b c d : ℂ} {α β ρ σ : ℝ} (hac : a ≠ c) (hbd : b ≠ d) (hρ : 0 < ρ) (hσ : 0 < σ)
    (h1 : b - c = ρ * exp (α * I) * (a - c)) (h2 : a - d = σ * exp (β * I) * (b - d))
    (hα : 0 < α) (hβ : 0 < β) (hs : α + β < π) : 0 < powDet a b c d := by
  have hw0 : (a - c) * (b - d) ≠ 0 := mul_ne_zero (sub_ne_zero.2 hac) (sub_ne_zero.2 hbd)
  have hv : (b - c) * (a - d) = ((ρ * σ : ℝ) : ℂ) * exp (((α + β : ℝ) : ℂ) * I) * ((a - c) * (b - d)) := by
    rw [h1, h2]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  have hsin : 0 < Real.sin (α + β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hs
  have e : powDet a b c d = ρ * σ * Real.sin (α + β) * normSq ((a - c) * (b - d)) := by
    rw [powDet_eq_im, hv]
    generalize (a - c) * (b - d) = w
    simp only [mul_im, mul_re, conj_re, conj_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
      normSq_apply]
    ring
  rw [e]
  have := normSq_pos.2 hw0
  positivity

/-! ## On the net -/

section

variable {h₀ : Fin N.V} {z : Fin N.V → ℂ} {θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ} {τ : Fin N.V → ℝ}

theorem orient_corner_pos (hD : Developed N h₀ z θ) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (hno : ¬∃ a, N.faceVertex f a = h₀) (j : Fin 3) :
    0 < orient (z (N.faceVertex f (j + 1))) (z (N.faceVertex f (j + 2))) (z (N.faceVertex f j)) := by
  have h := orient_face_pos hD hf hno
  obtain ⟨a, b, c⟩ := f
  fin_cases j
  · exact (orient_cycle (z a) (z b) (z c)).symm ▸ h
  · have e := (orient_cycle (z b) (z c) (z a)).trans (orient_cycle (z a) (z b) (z c))
    exact e.symm ▸ h
  · exact h

/-- (LD): the far apex across an edge of a disk face has positive power for it. -/
theorem local_empty (hD : Developed N h₀ z θ) {f f' : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (hno : ¬∃ a, N.faceVertex f a = h₀) (hf' : f' ∈ N.faces) (hno' : ¬∃ a, N.faceVertex f' a = h₀) {j j' : Fin 3}
    (h1 : N.faceVertex f' (j' + 1) = N.faceVertex f (j + 2)) (h2 : N.faceVertex f' (j' + 2) = N.faceVertex f (j + 1))
    (hs : θ f j + θ f' j' < π) :
    0 < powDet (z (N.faceVertex f (j + 1))) (z (N.faceVertex f (j + 2))) (z (N.faceVertex f j))
      (z (N.faceVertex f' j')) := by
  obtain ⟨hne, hα, -, ρ, hρ, e⟩ := hD f hf hno j
  obtain ⟨hne', hβ, -, σ, hσ, e'⟩ := hD f' hf' hno' j'
  rw [h1, h2] at e'
  rw [h1] at hne'
  exact powDet_pos_of_angles hne hne' hρ hσ e e' hα hβ hs

/-- An edge held both ways by disk faces does not join two pins. -/
theorem interior_of_disks (hP : N.IsPrimeSixNet) (h6 : N.deg h₀ = 6) {f f' : Fin N.V × Fin N.V × Fin N.V}
    (hf : f ∈ N.faces) (hno : ¬∃ a, N.faceVertex f a = h₀) (hf' : f' ∈ N.faces)
    (hno' : ¬∃ a, N.faceVertex f' a = h₀) {j j' : Fin 3}
    (h1 : N.faceVertex f' (j' + 1) = N.faceVertex f (j + 2)) (h2 : N.faceVertex f' (j' + 2) = N.faceVertex f (j + 1)) :
    N.adjB h₀ (N.faceVertex f (j + 1)) = false ∨ N.adjB h₀ (N.faceVertex f (j + 2)) = false := by
  obtain ⟨hN, -, hL, -, -, -⟩ := isPrimeSixNet_parts hP
  by_contra hc
  simp only [not_or, Bool.not_eq_false] at hc
  obtain ⟨i, hi, hie⟩ := (FlatMargins.adjB_hub_iff hN (hL h₀) h6 _).1 hc.1
  obtain ⟨i', hi', hie'⟩ := (FlatMargins.adjB_hub_iff hN (hL h₀) h6 _).1 hc.2
  have hadj : N.adjB (N.lv h₀ i) (N.lv h₀ i') = true := by
    rw [hie, hie']
    exact FlatMargins.adjB_corners hN hf (show j + 1 ≠ j + 2 by fin_cases j <;> decide)
  have hab : DF N h₀ (N.faceVertex f (j + 1)) (N.faceVertex f (j + 2)) := by
    have := DF_corner hf hno (j + 1)
    rwa [fin3_add_one_add_one] at this
  have hba : DF N h₀ (N.faceVertex f (j + 2)) (N.faceVertex f (j + 1)) := by
    have := DF_corner hf' hno' (j' + 1)
    rwa [fin3_add_one_add_one, h1, h2] at this
  have key := FlatMargins.lv_eq_iff hN (hL h₀) h6
  rcases FlatMargins.pin_adj hP h6 hi hi' hadj with e | e
  · have : N.lv h₀ i' = N.lv h₀ (i + 1) := (key _ _).2 (by omega)
    rw [← hie, ← hie', this] at hab
    exact not_DF_hex hN (hL h₀) i hab
  · have : N.lv h₀ i = N.lv h₀ (i' + 1) := (key _ _).2 (by omega)
    rw [← hie, ← hie', this] at hba
    exact not_DF_hex hN (hL h₀) i' hba

/-- Strictly right of an edge of a disk face, some disk face has a larger lift. -/
theorem lift_step (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) (hT : Turning N h₀ z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π) (hgap : DiskGap N h₀ θ)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hno : ¬∃ a, N.faceVertex f a = h₀) {x : Fin N.V}
    (hx : x ≠ h₀) {j : Fin 3}
    (hj : orient (z (N.faceVertex f (j + 1))) (z (N.faceVertex f (j + 2))) (z x) < 0) :
    ∃ f' ∈ N.faces, (¬∃ a, N.faceVertex f' a = h₀) ∧ liftF z f (z x) < liftF z f' (z x) := by
  have hDF : DF N h₀ (N.faceVertex f (j + 1)) (N.faceVertex f (j + 2)) := by
    have := DF_corner hf hno (j + 1)
    rwa [fin3_add_one_add_one] at this
  obtain ⟨ha, hb⟩ := DF_ne hDF
  have hd : (N.faceVertex f (j + 2), N.faceVertex f (j + 1)) ∈ N.dedges :=
    (closedOriented_parts hN).2.1 _ (mem_dedges_of_DF hDF)
  rcases DF_or_hex hN hL hd hb ha with hdf | ⟨k, hk1, hk2⟩
  · obtain ⟨f', hf', hno', hm⟩ := hdf
    obtain ⟨i, hi1, hi2⟩ := exists_corner_of_mem_fedges hm
    have h1 : N.faceVertex f' (i + 2 + 1) = N.faceVertex f (j + 2) := by rwa [fin3_add_two_add_one]
    have h2 : N.faceVertex f' (i + 2 + 2) = N.faceVertex f (j + 1) := by rwa [fin3_add_two_add_two]
    refine ⟨f', hf', hno', ?_⟩
    rw [liftF_corner z f j, liftF_corner z f' (i + 2), h1, h2]
    have hpos := orient_corner_pos hD hf' hno' (i + 2)
    rw [h1, h2] at hpos
    exact lift_lt (orient_corner_pos hD hf hno j) hpos hj
      (local_empty hD hf hno hf' hno' h1 h2 (hgap f hf f' hf' j (i + 2) hno hno' h1 h2))
  · exfalso
    have key := FlatMargins.lv_eq_iff hN hL h6
    have hc := closed_hex hN hL h6 hD hT hflat hx (5 * (k + 1))
    rw [(key (5 * (5 * (k + 1))) (k + 1)).2 (by omega), (key (5 * (5 * (k + 1) + 1)) k).2 (by omega), ← hk1, ← hk2]
      at hc
    linarith

/-- Off a disk face's corners, a vertex other than `h₀` is strictly right of one of its edges. -/
theorem exists_edge_right (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) (hT : Turning N h₀ z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hno : ¬∃ a, N.faceVertex f a = h₀) {x : Fin N.V}
    (hx : x ≠ h₀) (hoff : ¬∃ j, N.faceVertex f j = x) :
    ∃ j : Fin 3, orient (z (N.faceVertex f (j + 1))) (z (N.faceVertex f (j + 2))) (z x) < 0 := by
  by_contra h
  push Not at h
  exact hoff (corner_of_closed hN hL h6 hD hT hflat hf hno hx (h 2) (h 0) (h 1))

/-- `A_t(z x) < |z x|²` for a vertex `x ≠ h₀` off a disk face `t`: the maximum of the lifts at `z x` is `|z x|²`. -/
theorem lift_lt_normSq (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) (hT : Turning N h₀ z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π) (hgap : DiskGap N h₀ θ)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hno : ¬∃ a, N.faceVertex f a = h₀) {x : Fin N.V}
    (hx : x ≠ h₀) (hoff : ¬∃ j, N.faceVertex f j = x) : liftF z f (z x) < normSq (z x) := by
  classical
  have hmem : ∀ {g : Fin N.V × Fin N.V × Fin N.V}, g ∈ N.faces → (¬∃ a, N.faceVertex g a = h₀) →
      g ∈ N.faces.toFinset.filter fun g => ¬∃ a, N.faceVertex g a = h₀ :=
    fun hg hgno => Finset.mem_filter.2 ⟨List.mem_toFinset.2 hg, hgno⟩
  obtain ⟨g, hgs, hmax⟩ := Finset.exists_max_image (N.faces.toFinset.filter fun g => ¬∃ a, N.faceVertex g a = h₀)
    (fun g => liftF z g (z x)) ⟨f, hmem hf hno⟩
  obtain ⟨hg, hgno⟩ := Finset.mem_filter.1 hgs
  have hg' := List.mem_toFinset.1 hg
  have hcorner : ∃ j, N.faceVertex g j = x := by
    by_contra hc
    obtain ⟨j, hj⟩ := exists_edge_right hN hL h6 hD hT hflat hg' hgno hx hc
    obtain ⟨f', hf', hno', hlt⟩ := lift_step hN hL h6 hD hT hflat hgap hg' hgno hx hj
    exact absurd (hmax f' (hmem hf' hno')) (not_le.2 hlt)
  obtain ⟨j, rfl⟩ := hcorner
  have hval : liftF z g (z (N.faceVertex g j)) = normSq (z (N.faceVertex g j)) := by
    rw [liftF_corner z g j]
    exact liftA_third (orient_corner_pos hD hg' hgno j).ne'
  obtain ⟨j', hj'⟩ := exists_edge_right hN hL h6 hD hT hflat hf hno hx hoff
  obtain ⟨f', hf', hno', hlt⟩ := lift_step hN hL h6 hD hT hflat hgap hf hno hx hj'
  have hle := hmax f' (hmem hf' hno')
  simp only at hle
  linarith

/-- (EC): every vertex `x ≠ h₀` off a disk face has positive power for it. -/
theorem empty_circle (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (hD : Developed N h₀ z θ) (hT : Turning N h₀ z τ)
    (hflat : ∀ x, x ≠ h₀ → N.adjB h₀ x = false → BlendLoad.cornerStar N θ x = 2 * π) (hgap : DiskGap N h₀ θ)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hno : ¬∃ a, N.faceVertex f a = h₀) {x : Fin N.V}
    (hx : x ≠ h₀) (hoff : ¬∃ j, N.faceVertex f j = x) : 0 < powDet (z f.1) (z f.2.1) (z f.2.2) (z x) := by
  have ho := orient_face_pos hD hf hno
  rw [powDet_eq_mul ho.ne']
  exact mul_pos ho (sub_pos.2 (lift_lt_normSq hN hL h6 hD hT hflat hgap hf hno hx hoff))

end

end

end FixedSep.EmptyCircle
