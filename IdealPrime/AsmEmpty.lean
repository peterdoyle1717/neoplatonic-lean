import FixedSep.EmptyCircle
import IdealPrime.AsmEmbed

/-!
# The assembly, packet A5: empty circles, non-strict

Spec `notes/g1-specs/2026-11-06-idealprime-assembly.md`, A5 (G1 16:41, fix 4). (EC≤), `empty_circle_le`: every vertex
`x ≠ h₀` off a disk face `t` has `powDet ≥ 0` for it. F's maximum argument (`FixedSep/EmptyCircle.lean`) needs a strict
increase of the lift across each edge and fails for cocircular neighbours; here the lift is followed along the segment
`γ s = y₀ + s (z x − y₀)` from a generic point `y₀` inside `t`:

* `powDet_nonneg_of_angles`, `local_empty_le`, `lift_le`: (LD≤) and the non-strict crossing;
* `exit_edge`: if `s < 1` is the last parameter in the closed triangle of a face, `γ s` lies on an edge that `z x` is
  strictly right of;
* `cross_edge`: through that edge, which is not on the boundary (`closed_poly`'s form), the face across meets the
  segment at a larger parameter, and its lift at `z x` is no smaller;
* `walk`: induction on the number of faces met at larger parameters; at parameter `1`, `x` is a corner (A4).

Change from the spec's sketch: the exit is never through a boundary edge because `z x` is strictly right of the exited
edge and every position is on the closed left of every boundary edge (A4's last clause), as in F's `lift_step`; the
claim that `γ s` stays strictly inside the polygon is not needed. Generic `y₀` is needed only off the lines through
`z x` and another position, which keeps the segment off every vertex before its end.
-/

set_option autoImplicit false

namespace IdealPrime.AsmEmpty

open FixedSep Net FixedSep.Develop FixedSep.ConvexTurn FixedSep.Embed FixedSep.EmptyCircle IdealPrime.AsmEmb
open Complex Filter Topology
open scoped Real ComplexConjugate

noncomputable section

variable {N : Net}

/-! ## In the plane -/

/-- (LD≤) in the plane: `b − c` is `a − c` turned by `α`, `a − d` is `b − d` turned by `β`, and `α + β ≤ π`. -/
theorem powDet_nonneg_of_angles {a b c d : ℂ} {α β ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (h1 : b - c = ρ * exp (α * I) * (a - c)) (h2 : a - d = σ * exp (β * I) * (b - d))
    (hα : 0 < α) (hβ : 0 < β) (hs : α + β ≤ π) : 0 ≤ powDet a b c d := by
  have hv : (b - c) * (a - d) = ((ρ * σ : ℝ) : ℂ) * exp (((α + β : ℝ) : ℂ) * I) * ((a - c) * (b - d)) := by
    rw [h1, h2]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  have hsin : 0 ≤ Real.sin (α + β) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hs
  have e : powDet a b c d = ρ * σ * Real.sin (α + β) * normSq ((a - c) * (b - d)) := by
    rw [powDet_eq_im, hv]
    generalize (a - c) * (b - d) = w
    simp only [mul_im, mul_re, conj_re, conj_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
      normSq_apply]
    ring
  rw [e]
  exact mul_nonneg (mul_nonneg (mul_nonneg hρ.le hσ.le) hsin) (normSq_nonneg _)

/-- Across the edge `a → b`, with the far apex of nonnegative power, the lift does not decrease at points on the closed
right of the edge. -/
theorem lift_le {a b c d y : ℂ} (hc : 0 < orient a b c) (hd : 0 < orient b a d) (hy : orient a b y ≤ 0)
    (hp : 0 ≤ powDet a b c d) : liftA a b c y ≤ liftA b a d y := by
  have hd' : orient a b d < 0 := by rw [orient_swap a b d] at hd; linarith
  have e := lift_cross hc.ne' hd'.ne y
  have h0 : 0 ≤ orient a b y * powDet a b c d / (orient a b d * orient a b c) :=
    div_nonneg_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hy hp) (mul_neg_of_neg_of_pos hd' hc).le
  linarith

/-- `orient` along the segment from `y₀` to `w` is affine in the parameter. -/
theorem orient_seg (p q y₀ w : ℂ) (s : ℝ) :
    orient p q (y₀ + (s : ℂ) * (w - y₀)) = (1 - s) * orient p q y₀ + s * orient p q w := by
  simp only [orient, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im]
  ring

theorem orient_seg_collinear (y₀ w : ℂ) (s : ℝ) : orient (y₀ + (s : ℂ) * (w - y₀)) w y₀ = 0 := by
  simp only [orient, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im]
  ring

/-- Barycentric coordinates. -/
theorem bary (a b c p : ℂ) :
    (orient a b c : ℂ) * p = orient b c p * a + orient c a p * b + orient a b p * c := by
  apply Complex.ext <;> simp only [orient, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, sub_re, sub_im] <;>
    ring

/-- The lines `a b` and `b c` of a nondegenerate triangle meet only at `b`. -/
theorem eq_of_two_lines_b {a b c p : ℂ} (h : orient a b c ≠ 0) (h1 : orient a b p = 0) (h2 : orient b c p = 0) :
    p = b := by
  have hs := orient_split a b c p
  have e := bary a b c p
  rw [h1, h2] at e
  have hca : orient c a p = orient a b c := by linarith
  rw [hca] at e
  simp only [ofReal_zero, zero_mul, zero_add, add_zero] at e
  exact mul_left_cancel₀ (ofReal_ne_zero.2 h) e

/-- The lines `a b` and `c a` of a nondegenerate triangle meet only at `a`. -/
theorem eq_of_two_lines_a {a b c p : ℂ} (h : orient a b c ≠ 0) (h1 : orient a b p = 0) (h2 : orient c a p = 0) :
    p = a := by
  have hs := orient_split a b c p
  have e := bary a b c p
  rw [h1, h2] at e
  have hbc : orient b c p = orient a b c := by linarith
  rw [hbc] at e
  simp only [ofReal_zero, zero_mul, add_zero] at e
  exact mul_left_cancel₀ (ofReal_ne_zero.2 h) e

theorem orient_far_a (a b c d p : ℂ) :
    orient a b c * orient a d p = orient c a p * orient a d b + orient a b p * orient a d c := by
  simp only [orient, sub_re, sub_im]; ring

theorem orient_far_b (a b c d p : ℂ) :
    orient a b c * orient d b p = orient b c p * orient d b a + orient a b p * orient d b c := by
  simp only [orient, sub_re, sub_im]; ring

/-- Just after `s`, an affine function of the parameter stays nonnegative if it is positive at `s`, or zero at `s` and
nonnegative at `1`. -/
theorem eventually_orient_nonneg {p q y₀ w : ℂ} {s : ℝ} (hs : s < 1)
    (h0 : 0 ≤ orient p q (y₀ + (s : ℂ) * (w - y₀))) (h1 : orient p q (y₀ + (s : ℂ) * (w - y₀)) = 0 → 0 ≤ orient p q w) :
    ∀ᶠ t in 𝓝[>] s, 0 ≤ orient p q (y₀ + ((t : ℝ) : ℂ) * (w - y₀)) := by
  simp only [orient_seg] at h0 h1 ⊢
  set A := orient p q y₀
  set B := orient p q w
  rcases h0.lt_or_eq with hp | hp
  · have hc : Continuous fun t : ℝ => (1 - t) * A + t * B := by fun_prop
    exact (((hc.tendsto s).eventually (eventually_gt_nhds hp)).filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.le
  · have hB := h1 hp.symm
    have hBA : 0 ≤ B - A := by
      by_contra hn
      push Not at hn
      nlinarith
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : s < t := ht
    nlinarith

/-- The crossing in the plane: `γ s` on the edge `a → b` of `(a, b, c)` and at neither end, `w` strictly right of it;
just after `s` the segment is in the closed triangle `(b, a, d)` across. -/
theorem cross_plane {a b c d y₀ w : ℂ} {s : ℝ} (hs : s < 1) (hg0 : 0 < orient a b c) (hf0 : 0 < orient b a d)
    (hpa : y₀ + (s : ℂ) * (w - y₀) ≠ a) (hpb : y₀ + (s : ℂ) * (w - y₀) ≠ b)
    (hab : orient a b (y₀ + (s : ℂ) * (w - y₀)) = 0) (hbc : 0 ≤ orient b c (y₀ + (s : ℂ) * (w - y₀)))
    (hca : 0 ≤ orient c a (y₀ + (s : ℂ) * (w - y₀))) (hw : orient a b w < 0) :
    ∃ t : ℝ, s < t ∧ t ≤ 1 ∧ 0 ≤ orient b a (y₀ + (t : ℂ) * (w - y₀)) ∧ 0 ≤ orient a d (y₀ + (t : ℂ) * (w - y₀)) ∧
      0 ≤ orient d b (y₀ + (t : ℂ) * (w - y₀)) := by
  generalize hp : y₀ + (s : ℂ) * (w - y₀) = p at *
  have hbc' : 0 < orient b c p := hbc.lt_of_ne fun h => hpb (eq_of_two_lines_b hg0.ne' hab h.symm)
  have hca' : 0 < orient c a p := hca.lt_of_ne fun h => hpa (eq_of_two_lines_a hg0.ne' hab h.symm)
  have hadb : orient a d b = orient b a d := orient_cycle b a d
  have hdba : orient d b a = orient b a d := (orient_cycle a d b).trans hadb
  have had : 0 < orient a d p := by
    have e := orient_far_a a b c d p
    rw [hab, zero_mul, add_zero, hadb] at e
    by_contra hn
    push Not at hn
    nlinarith [mul_pos hca' hf0, mul_nonpos_of_nonneg_of_nonpos hg0.le hn]
  have hdb : 0 < orient d b p := by
    have e := orient_far_b a b c d p
    rw [hab, zero_mul, add_zero, hdba] at e
    by_contra hn
    push Not at hn
    nlinarith [mul_pos hbc' hf0, mul_nonpos_of_nonneg_of_nonpos hg0.le hn]
  subst hp
  have e1 := eventually_orient_nonneg (p := b) (q := a) hs (by rw [orient_swap, hab, neg_zero])
    (fun _ => by rw [orient_swap]; linarith)
  have e2 := eventually_orient_nonneg (p := a) (q := d) (w := w) hs had.le fun h => absurd h had.ne'
  have e3 := eventually_orient_nonneg (p := d) (q := b) (w := w) hs hdb.le fun h => absurd h hdb.ne'
  have e4 : ∀ᶠ t in 𝓝[>] s, t < 1 := (eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds
  have e5 : ∀ᶠ t in 𝓝[>] s, s < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, ht2, ht3, ht4, ht5⟩ := (e1.and (e2.and (e3.and (e4.and e5)))).exists
  exact ⟨t, ht5, ht4.le, ht1, ht2, ht3⟩

/-! ## The walk -/

section

variable {h₀ : Fin N.V} {z : Fin N.V → ℂ} {θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ}

/-- (LD≤): the far apex across an edge of a disk face has nonnegative power for it. -/
theorem local_empty_le (hD : Developed N h₀ z θ) {f f' : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (hno : ¬∃ a, N.faceVertex f a = h₀) (hf' : f' ∈ N.faces) (hno' : ¬∃ a, N.faceVertex f' a = h₀) {j j' : Fin 3}
    (h1 : N.faceVertex f' (j' + 1) = N.faceVertex f (j + 2)) (h2 : N.faceVertex f' (j' + 2) = N.faceVertex f (j + 1))
    (hs : θ f j + θ f' j' ≤ π) :
    0 ≤ powDet (z (N.faceVertex f (j + 1))) (z (N.faceVertex f (j + 2))) (z (N.faceVertex f j))
      (z (N.faceVertex f' j')) := by
  obtain ⟨-, hα, -, ρ, hρ, e⟩ := hD f hf hno j
  obtain ⟨-, hβ, -, σ, hσ, e'⟩ := hD f' hf' hno' j'
  rw [h1, h2] at e'
  exact powDet_nonneg_of_angles hρ hσ e e' hα hβ hs

/-- The parameters of the segment in the closed triangle of a face have a largest one past any given one. -/
theorem exists_last (f : Fin N.V × Fin N.V × Fin N.V) (y₀ w : ℂ) {s₀ : ℝ} (h0 : 0 ≤ s₀) (h1 : s₀ ≤ 1)
    (hC : ∀ j : Fin 3, 0 ≤ orient (z (N.faceVertex f (j + 1))) (z (N.faceVertex f (j + 2))) (y₀ + (s₀ : ℂ) * (w - y₀))) :
    ∃ s : ℝ, s₀ ≤ s ∧ s ≤ 1 ∧
      (∀ j : Fin 3, 0 ≤ orient (z (N.faceVertex f (j + 1))) (z (N.faceVertex f (j + 2))) (y₀ + (s : ℂ) * (w - y₀))) ∧
      ∀ t : ℝ, s < t → t ≤ 1 →
        ¬∀ j : Fin 3, 0 ≤ orient (z (N.faceVertex f (j + 1))) (z (N.faceVertex f (j + 2))) (y₀ + (t : ℂ) * (w - y₀)) := by
  have hcl : IsClosed {t : ℝ | ∀ j : Fin 3,
      0 ≤ orient (z (N.faceVertex f (j + 1))) (z (N.faceVertex f (j + 2))) (y₀ + (t : ℂ) * (w - y₀))} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun j => by simp only [orient_seg]; exact isClosed_le continuous_const (by fun_prop)
  obtain ⟨s, ⟨⟨hs0, hs1⟩, hsC⟩, hmax⟩ := (isCompact_Icc.inter_right hcl).exists_isGreatest ⟨s₀, ⟨h0, h1⟩, hC⟩
  refine ⟨s, hmax ⟨⟨h0, h1⟩, hC⟩, hs1, hsC, fun t hst ht1 hCt => ?_⟩
  have := hmax ⟨⟨by linarith, ht1⟩, hCt⟩
  linarith

/-- If `s < 1` is the last parameter in the closed triangle of `f`, then `γ s` is on an edge line of `f` that `w` is
strictly right of. -/
theorem exit_edge {f : Fin N.V × Fin N.V × Fin N.V} {y₀ w : ℂ} {s : ℝ} (hs : s < 1)
    (hC : ∀ j : Fin 3, 0 ≤ orient (z (N.faceVertex f (j + 1))) (z (N.faceVertex f (j + 2))) (y₀ + (s : ℂ) * (w - y₀)))
    (hlast : ∀ t : ℝ, s < t → t ≤ 1 →
      ¬∀ j : Fin 3, 0 ≤ orient (z (N.faceVertex f (j + 1))) (z (N.faceVertex f (j + 2))) (y₀ + (t : ℂ) * (w - y₀))) :
    ∃ j : Fin 3, orient (z (N.faceVertex f (j + 1))) (z (N.faceVertex f (j + 2))) (y₀ + (s : ℂ) * (w - y₀)) = 0 ∧
      orient (z (N.faceVertex f (j + 1))) (z (N.faceVertex f (j + 2))) w < 0 := by
  by_contra hn
  push Not at hn
  have hev := eventually_all.2 fun j => eventually_orient_nonneg hs (hC j) (hn j)
  have h1 : ∀ᶠ t in 𝓝[>] s, t < 1 := (eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ t in 𝓝[>] s, s < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht1, ht2⟩ := (hev.and (h1.and h2)).exists
  exact hlast t ht2 ht1.le ht

/-- Crossing the exit edge: it is not on the boundary, and the disk face across has a lift at `z x` no smaller and
meets the segment at a larger parameter. -/
theorem cross_edge (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (hD : Developed N h₀ z θ)
    (hgap : DiskGapLe N h₀ θ)
    (hcl : ∀ v, v ≠ h₀ → ∀ k, 0 ≤ orient (z (N.lv h₀ (k + 1))) (z (N.lv h₀ k)) (z v))
    {g : Fin N.V × Fin N.V × Fin N.V} (hg : g ∈ N.faces) (hgno : ¬∃ a, N.faceVertex g a = h₀) {x : Fin N.V}
    (hx : x ≠ h₀) {y₀ : ℂ} {s : ℝ} (hav : ∀ v, y₀ + (s : ℂ) * (z x - y₀) ≠ z v) (hs : s < 1)
    (hC : ∀ j : Fin 3, 0 ≤ orient (z (N.faceVertex g (j + 1))) (z (N.faceVertex g (j + 2))) (y₀ + (s : ℂ) * (z x - y₀)))
    {j : Fin 3}
    (hj0 : orient (z (N.faceVertex g (j + 1))) (z (N.faceVertex g (j + 2))) (y₀ + (s : ℂ) * (z x - y₀)) = 0)
    (hjw : orient (z (N.faceVertex g (j + 1))) (z (N.faceVertex g (j + 2))) (z x) < 0) :
    ∃ f' ∈ N.faces, (¬∃ a, N.faceVertex f' a = h₀) ∧ liftF z g (z x) ≤ liftF z f' (z x) ∧
      ∃ t : ℝ, s < t ∧ t ≤ 1 ∧ ∀ m : Fin 3,
        0 ≤ orient (z (N.faceVertex f' (m + 1))) (z (N.faceVertex f' (m + 2))) (y₀ + (t : ℂ) * (z x - y₀)) := by
  have hDF : DF N h₀ (N.faceVertex g (j + 1)) (N.faceVertex g (j + 2)) := by
    have := DF_corner hg hgno (j + 1)
    rwa [fin3_add_one_add_one] at this
  obtain ⟨ha, hb⟩ := DF_ne hDF
  have hd : (N.faceVertex g (j + 2), N.faceVertex g (j + 1)) ∈ N.dedges :=
    (closedOriented_parts hN).2.1 _ (mem_dedges_of_DF hDF)
  rcases DF_or_hex hN hL hd hb ha with hdf | ⟨k, hk1, hk2⟩
  swap
  · have := hcl x hx k
    rw [← hk1, ← hk2] at this
    linarith
  obtain ⟨f', hf', hno', hm⟩ := hdf
  obtain ⟨i, hi1, hi2⟩ := exists_corner_of_mem_fedges hm
  have h1 : N.faceVertex f' (i + 2 + 1) = N.faceVertex g (j + 2) := by rwa [fin3_add_two_add_one]
  have h2 : N.faceVertex f' (i + 2 + 2) = N.faceVertex g (j + 1) := by rwa [fin3_add_two_add_two]
  have hg0 := orient_corner_pos hD hg hgno j
  have hf0 := orient_corner_pos hD hf' hno' (i + 2)
  rw [h1, h2] at hf0
  have hlift : liftF z g (z x) ≤ liftF z f' (z x) := by
    rw [liftF_corner z g j, liftF_corner z f' (i + 2), h1, h2]
    exact lift_le hg0 hf0 hjw.le
      (local_empty_le hD hg hgno hf' hno' h1 h2 (hgap g hg f' hf' j (i + 2) hgno hno' h1 h2))
  have hbc0 := hC (j + 1)
  rw [fin3_add_one_add_one, fin3_add_one_add_two] at hbc0
  have hca0 := hC (j + 2)
  rw [fin3_add_two_add_one, fin3_add_two_add_two] at hca0
  obtain ⟨t, hst, ht1, ht2, ht3, ht4⟩ := cross_plane hs hg0 hf0 (hav _) (hav _) hj0 hbc0 hca0 hjw
  refine ⟨f', hf', hno', hlift, t, hst, ht1, fun m => ?_⟩
  have hm : m = i + 2 ∨ m = i + 2 + 1 ∨ m = i + 2 + 2 := by
    have key : ∀ m i : Fin 3, m = i + 2 ∨ m = i + 2 + 1 ∨ m = i + 2 + 2 := by decide
    exact key m i
  rcases hm with rfl | rfl | rfl
  · rw [h1, h2]; exact ht2
  · rw [fin3_add_one_add_one, fin3_add_one_add_two, h2]; exact ht3
  · rw [fin3_add_two_add_one, fin3_add_two_add_two, h1]; exact ht4


/-- **(EC≤)**: given A4's embedding facts, every vertex `x ≠ h₀` off a disk face `t` has nonnegative power for it. The
lift of the faces met by the segment from a generic `y₀` inside `t` to `z x` is followed, by induction on the number
of faces met at larger parameters. -/
theorem empty_circle_le (hN : N.ClosedOriented) (hL : N.linkCycleB h₀ = true) (hD : Developed N h₀ z θ)
    (hgap : DiskGapLe N h₀ θ)
    (hcorner : ∀ f ∈ N.faces, (¬∃ a, N.faceVertex f a = h₀) → ∀ x, x ≠ h₀ → 0 ≤ orient (z f.1) (z f.2.1) (z x) →
      0 ≤ orient (z f.2.1) (z f.2.2) (z x) → 0 ≤ orient (z f.2.2) (z f.1) (z x) → ∃ j, N.faceVertex f j = x)
    (hcl : ∀ v, v ≠ h₀ → ∀ k, 0 ≤ orient (z (N.lv h₀ (k + 1))) (z (N.lv h₀ k)) (z v))
    {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ N.faces) (hno : ¬∃ a, N.faceVertex t a = h₀) {x : Fin N.V}
    (hx : x ≠ h₀) (hoff : ¬∃ j, N.faceVertex t j = x) : 0 ≤ powDet (z t.1) (z t.2.1) (z t.2.2) (z x) := by
  classical
  have ho := orient_face_pos hD ht hno
  -- a generic point `y₀` in the open triangle of `t`
  have hUo : IsOpen {y | 0 < orient (z t.1) (z t.2.1) y ∧ 0 < orient (z t.2.1) (z t.2.2) y ∧
      0 < orient (z t.2.2) (z t.1) y} :=
    (isOpen_lt continuous_const (continuous_orient _ _)).inter
      ((isOpen_lt continuous_const (continuous_orient _ _)).inter (isOpen_lt continuous_const (continuous_orient _ _)))
  have hUn := (exists_near_inside ho (p := z t.1) (orient_self_left _ _).ge
    (by rw [orient_cycle]; exact ho.le) (orient_self_right _ _).ge one_pos).mono Set.inter_subset_right
  obtain ⟨y₀, hy₀U, hy₀⟩ := exists_off_lines (((List.finRange N.V).filter fun v => z v ≠ z x).map fun v => (z v, z x))
    _ hUo hUn (fun q hq => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq
      exact of_decide_eq_true (List.mem_filter.1 hv).2)
  have hgen : ∀ v, z v ≠ z x → orient (z v) (z x) y₀ ≠ 0 := fun v hv =>
    hy₀ _ (List.mem_map.2 ⟨v, List.mem_filter.2 ⟨List.mem_finRange v, decide_eq_true hv⟩, rfl⟩)
  have hyw : y₀ ≠ z x := by
    intro e
    rw [e] at hy₀U
    exact hoff (hcorner t ht hno x hx hy₀U.1.le hy₀U.2.1.le hy₀U.2.2.le)
  -- the segment meets no position before its end
  have hav : ∀ s : ℝ, s < 1 → ∀ v, y₀ + (s : ℂ) * (z x - y₀) ≠ z v := by
    intro s hs v hv
    by_cases hvx : z v = z x
    · rw [hvx] at hv
      have e : (1 - (s : ℂ)) * (y₀ - z x) = 0 := by linear_combination hv
      rcases mul_eq_zero.1 e with e | e
      · have : (s : ℂ) = 1 := by linear_combination -e
        exact absurd (ofReal_eq_one.1 this) hs.ne
      · exact hyw (sub_eq_zero.1 e)
    · exact hgen v hvx (hv ▸ orient_seg_collinear y₀ (z x) s)
  -- the walk
  have key : ∀ n : ℕ, ∀ g ∈ N.faces, (¬∃ a, N.faceVertex g a = h₀) → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      (∀ j : Fin 3, 0 ≤ orient (z (N.faceVertex g (j + 1))) (z (N.faceVertex g (j + 2))) (y₀ + (s : ℂ) * (z x - y₀))) →
      (∀ u : ℝ, s < u → u ≤ 1 → ¬∀ j : Fin 3,
        0 ≤ orient (z (N.faceVertex g (j + 1))) (z (N.faceVertex g (j + 2))) (y₀ + (u : ℂ) * (z x - y₀))) →
      ((N.faces.toFinset.filter fun g' => (¬∃ a, N.faceVertex g' a = h₀) ∧ ∃ u : ℝ, s < u ∧ u ≤ 1 ∧ ∀ j : Fin 3,
        0 ≤ orient (z (N.faceVertex g' (j + 1))) (z (N.faceVertex g' (j + 2))) (y₀ + (u : ℂ) * (z x - y₀))).card < n) →
      liftF z g (z x) ≤ normSq (z x) := by
    intro n
    induction n with
    | zero => intro g _ _ s _ _ _ _ hM; exact absurd hM (Nat.not_lt_zero _)
    | succ n ih =>
      intro g hg hgno s hs0 hs1 hC hlast hM
      rcases hs1.lt_or_eq with hs1 | rfl
      · obtain ⟨j, hj0, hjw⟩ := exit_edge hs1 hC hlast
        obtain ⟨f', hf', hno', hle, u, hsu, hu1, hCu⟩ :=
          cross_edge hN hL hD hgap hcl hg hgno hx (hav s hs1) hs1 hC hj0 hjw
        obtain ⟨u', huu, hu'1, hCu', hlast'⟩ := exists_last f' y₀ (z x) (by linarith) hu1 hCu
        refine hle.trans (ih f' hf' hno' u' (by linarith) hu'1 hCu' hlast' (lt_of_lt_of_le ?_ (Nat.lt_succ_iff.1 hM)))
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨f', Finset.mem_filter.2 ⟨List.mem_toFinset.2 hf', hno', u', by linarith, hu'1, hCu'⟩, fun h => ?_⟩
          obtain ⟨-, -, v, hv, hv1, hCv⟩ := Finset.mem_filter.1 h
          exact hlast' v hv hv1 hCv
        · intro g' hg'
          obtain ⟨hg'm, hg'no, v, hv, hv1, hCv⟩ := Finset.mem_filter.1 hg'
          exact Finset.mem_filter.2 ⟨hg'm, hg'no, v, by linarith, hv1, hCv⟩
      · have e : y₀ + ((1 : ℝ) : ℂ) * (z x - y₀) = z x := by push_cast; ring
        have h0 := hC 0
        have h1 := hC 1
        have h2 := hC 2
        rw [e] at h0 h1 h2
        obtain ⟨j, hj⟩ := hcorner g hg hgno x hx h2 h0 h1
        rw [← hj, liftF_corner z g j]
        exact (liftA_third (orient_corner_pos hD hg hgno j).ne').le
  have hC0 : ∀ j : Fin 3, 0 ≤ orient (z (N.faceVertex t (j + 1))) (z (N.faceVertex t (j + 2)))
      (y₀ + ((0 : ℝ) : ℂ) * (z x - y₀)) := by
    simp only [ofReal_zero, zero_mul, add_zero]
    intro j
    fin_cases j
    · exact hy₀U.2.1.le
    · exact hy₀U.2.2.le
    · exact hy₀U.1.le
  obtain ⟨s, hs0, hs1, hC, hlast⟩ := exists_last t y₀ (z x) le_rfl zero_le_one hC0
  have hle := key _ t ht hno s hs0 hs1 hC hlast (Nat.lt_succ_self _)
  rw [powDet_eq_mul ho.ne']
  exact mul_nonneg ho.le (sub_nonneg.2 hle)

end

end

end IdealPrime.AsmEmpty

namespace IdealPrime.Realizable

open FixedSep FixedSep.ConvexTurn FixedSep.EmptyCircle AsmEmb AsmEmpty
open scoped Real

variable {N : Net} (R : Realizable N)

/-- **A5, empty circles.** A4's embedding, and every vertex other than `vinf` off a disk face has nonnegative power
for its circumcircle. -/
theorem exists_empty :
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
      (∀ v, v ≠ R.vinf → ∀ k, 0 ≤ orient (z (R.M.lv R.vinf (k + 1))) (z (R.M.lv R.vinf k)) (z v)) ∧
      ∀ t ∈ R.M.faces, (¬∃ a, R.M.faceVertex t a = R.vinf) → ∀ x, x ≠ R.vinf → (¬∃ j, R.M.faceVertex t j = x) →
        0 ≤ powDet (z t.1) (z t.2.1) (z t.2.2) (z x) := by
  obtain ⟨z, hD, hlen, hT, hin, hinj, hcor, hcl⟩ := R.exists_embedding
  exact ⟨z, hD, hlen, hT, hin, hinj, hcor, hcl, fun t ht hno x hx hoff =>
    empty_circle_le R.closed (R.linkCycleM R.vinf) hD R.diskGapLe hcor hcl ht hno hx hoff⟩

end IdealPrime.Realizable
