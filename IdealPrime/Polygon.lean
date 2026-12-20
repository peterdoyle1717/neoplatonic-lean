import IdealPrime.SinHalf

/-!
# Lemma M, the polygon inequality

`notes/g1-specs/2026-11-05-idealprime-lemma-m.md`. A convex polygon around `0` is `b : ℕ → ℂ` with period `M`,
counterclockwise, `0` strictly left of every edge, every vertex on the closed left of every edge, the angles the
edges subtend at `0` adding up to `2π`. The boundary point `bd b ψ` at each lifted angle `ψ` and its arclength
position `arc b ψ` carry the proof: `‖bd b ψ' - bd b ψ‖ ≤ arc b ψ' - arc b ψ` for `ψ ≤ ψ'`.
-/

namespace IdealPrime

open Complex Finset FixedSep.ConvexTurn
open scoped Real

noncomputable section

/-! ## Definitions -/

/-- The inverse of `z` in the unit circle: `z / |z|²`. -/
def inv (z : ℂ) : ℂ := z / ((‖z‖ ^ 2 : ℝ) : ℂ)

/-- A convex polygon around `0`, counterclockwise, traversed once: `0` strictly left of every edge, every vertex on
the closed left of every edge, and the angles the edges subtend at `0` adding up to `2π`. Vertices on a side (flat
vertices) are allowed. -/
structure ConvexAround (b : ℕ → ℂ) (M : ℕ) : Prop where
  pos : 0 < M
  periodic : ∀ k, b (k + M) = b k
  inside : ∀ k, 0 < orient (b k) (b (k + 1)) 0
  convex : ∀ k j, 0 ≤ orient (b k) (b (k + 1)) (b j)
  wind : ∑ k ∈ range M, arg (b (k + 1) / b k) = 2 * π

/-- The perimeter. -/
def perim (b : ℕ → ℂ) (M : ℕ) : ℝ := ∑ k ∈ range M, ‖b (k + 1) - b k‖

/-- The length of the boundary from vertex `a` to vertex `c`. -/
def arcLen (b : ℕ → ℂ) (a c : ℕ) : ℝ := ∑ k ∈ Ico a c, ‖b (k + 1) - b k‖

/-- `k` is a corner: the polygon turns strictly left there. -/
def IsCorner (b : ℕ → ℂ) (M k : ℕ) : Prop := 0 < orient (b (k + M - 1)) (b k) (b (k + 1))

open Classical in
/-- The next corner after `k` (`k` itself if there is none, which does not happen on a `ConvexAround`). -/
def nextCorner (b : ℕ → ℂ) (M k : ℕ) : ℕ :=
  if h : ∃ j, k < j ∧ IsCorner b M j then Nat.find h else k

/-- The angle at `0` of the side from corner `k` to the next corner. -/
def gap (b : ℕ → ℂ) (M k : ℕ) : ℝ := ∑ j ∈ Ico k (nextCorner b M k), arg (b (j + 1) / b j)

open Classical in
/-- `S`: the sum over the sides of `sin (gap / 2)`. -/
def sinSum (b : ℕ → ℂ) (M : ℕ) : ℝ := ∑ k ∈ (range M).filter (IsCorner b M), Real.sin (gap b M k / 2)

/-- Six marks at unit arclength, as vertices `b (idx j)`; `P_0 = b (idx 0)` free, the other five at radius `≥ 1`. -/
structure Marks (b : ℕ → ℂ) (M : ℕ) (idx : ℕ → ℕ) : Prop where
  mono : StrictMono idx
  periodic : ∀ j, idx (j + 6) = idx j + M
  unit : ∀ j, arcLen b (idx j) (idx (j + 1)) = 1
  far : ∀ j, j % 6 ≠ 0 → 1 ≤ ‖b (idx j)‖

/-- `z` lies in the polygon `c`. -/
def Contains (c : ℕ → ℂ) (m : ℕ) (z : ℂ) : Prop := ∀ j, 0 ≤ orient (c j) (c (j + 1)) z

/-! ## Plane basics -/

/-- The unit vector at angle `ψ`. -/
def cis (ψ : ℝ) : ℂ := ⟨Real.cos ψ, Real.sin ψ⟩

theorem cis_eq_exp (ψ : ℝ) : cis ψ = exp (ψ * I) := by
  apply Complex.ext <;> simp [cis, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem norm_cis (ψ : ℝ) : ‖cis ψ‖ = 1 := by
  rw [cis_eq_exp]; exact Complex.norm_exp_ofReal_mul_I ψ

theorem polar (z : ℂ) : z = (‖z‖ : ℂ) * cis (arg z) := by rw [cis_eq_exp, norm_mul_exp_arg_mul_I]

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  simp only [cis_eq_exp]; push_cast; rw [add_mul, exp_add]

theorem cis_add_two_pi (x : ℝ) : cis (x + 2 * π) = cis x := by
  apply Complex.ext <;> simp [cis]

/-- The cross product, `|u| |v| sin` of the angle from `u` to `v`. -/
def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

theorem orient_zero (a b : ℂ) : orient a b 0 = cross a b := by
  simp only [orient, cross, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im]; ring

theorem cross_polar (r s α β : ℝ) :
    cross ((r : ℂ) * cis α) ((s : ℂ) * cis β) = r * s * Real.sin (β - α) := by
  simp only [cross, cis, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Real.sin_sub]
  ring

theorem re_mul_conj_polar (r s α β : ℝ) :
    (((r : ℂ) * cis α) * (starRingEnd ℂ) ((s : ℂ) * cis β)).re = r * s * Real.cos (β - α) := by
  simp only [cis, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Real.cos_sub]
  ring

/-- `orient` is affine in its third argument. -/
theorem orient_affine (a b x y : ℂ) (t : ℝ) :
    orient a b (x + (t : ℂ) * (y - x)) = (1 - t) * orient a b x + t * orient a b y := by
  simp only [orient, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
  ring

/-- The sine rule for a point on a chord: the combination below is the point at angle `ψ`. -/
theorem chord_identity (r s α β ψ : ℝ) :
    ((s * Real.sin (β - ψ) : ℝ) : ℂ) * ((r : ℂ) * cis α) + ((r * Real.sin (ψ - α) : ℝ) : ℂ) * ((s : ℂ) * cis β) =
      ((r * s * Real.sin (β - α) : ℝ) : ℂ) * cis ψ := by
  apply Complex.ext <;>
  · simp only [cis, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Real.sin_sub]
    ring

/-! ## Lifted vertex angles -/

/-- The lifted angle of vertex `k`. -/
def ang (b : ℕ → ℂ) (k : ℕ) : ℝ := arg (b 0) + ∑ j ∈ range k, arg (b (j + 1) / b j)

theorem sum_range_add_period {f : ℕ → ℝ} {M : ℕ} (hf : ∀ k, f (k + M) = f k) (k : ℕ) :
    ∑ j ∈ range (k + M), f j = ∑ j ∈ range k, f j + ∑ j ∈ range M, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + M = (k + M) + 1 by omega, sum_range_succ, ih, sum_range_succ, hf]; ring

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

theorem cross_pos (k : ℕ) : 0 < cross (b k) (b (k + 1)) := by
  rw [← orient_zero]; exact hb.inside k

theorem ne_zero (k : ℕ) : b k ≠ 0 := by
  intro h; have := hb.cross_pos k; simp [cross, h] at this

theorem ratio_im_pos (k : ℕ) : 0 < (b (k + 1) / b k).im := by
  rw [Complex.div_im]
  have h := hb.cross_pos k
  have hn := Complex.normSq_pos.2 (hb.ne_zero k)
  have : (b (k + 1) / b k).im = cross (b k) (b (k + 1)) / Complex.normSq (b k) := by
    rw [Complex.div_im]; simp only [cross]; field_simp
  rw [← Complex.div_im, this]; exact div_pos h hn

theorem step_mem (k : ℕ) : 0 < arg (b (k + 1) / b k) ∧ arg (b (k + 1) / b k) < π :=
  arg_mem_of_im_pos (hb.ratio_im_pos k)

omit hb in
theorem ang_succ (k : ℕ) : ang b (k + 1) = ang b k + arg (b (k + 1) / b k) := by
  simp only [ang, sum_range_succ]; ring

theorem ang_lt_succ (k : ℕ) : ang b k < ang b (k + 1) := by
  rw [ang_succ]; linarith [(hb.step_mem k).1]

theorem ang_succ_lt (k : ℕ) : ang b (k + 1) < ang b k + π := by
  rw [ang_succ]; linarith [(hb.step_mem k).2]

theorem ang_strictMono : StrictMono (ang b) := strictMono_nat_of_lt_succ hb.ang_lt_succ

theorem ang_add_period (k : ℕ) : ang b (k + M) = ang b k + 2 * π := by
  simp only [ang]
  rw [sum_range_add_period (f := fun j => arg (b (j + 1) / b j)) (fun j => by
    simp only [show j + M + 1 = (j + 1) + M by omega, hb.periodic]) k, hb.wind]
  ring

theorem ang_add_mul_period (k n : ℕ) : ang b (k + n * M) = ang b k + n * (2 * π) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show k + (n + 1) * M = (k + n * M) + M by ring, hb.ang_add_period, ih]; push_cast; ring

theorem polar_ang (k : ℕ) : b k = (‖b k‖ : ℂ) * cis (ang b k) := by
  induction k with
  | zero => simp only [ang, range_zero, sum_empty, add_zero]; exact polar _
  | succ k ih =>
    have hk := hb.ne_zero k
    have hr := polar (b (k + 1) / b k)
    have hn : ‖b (k + 1)‖ = ‖b k‖ * ‖b (k + 1) / b k‖ := by
      rw [norm_div]; field_simp [norm_ne_zero_iff.2 hk]
    rw [ang_succ, cis_add, hn]
    calc b (k + 1) = b k * (b (k + 1) / b k) := by field_simp
      _ = ((‖b k‖ : ℂ) * cis (ang b k)) * ((‖b (k + 1) / b k‖ : ℂ) * cis (arg (b (k + 1) / b k))) := by
          rw [← ih, ← hr]
      _ = _ := by push_cast; ring

theorem exists_ang_gt (ψ : ℝ) : ∃ k, ψ < ang b (k + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((ψ - ang b 1) / (2 * π))
  refine ⟨1 + n * M - 1, ?_⟩
  have hM := hb.pos
  rw [show 1 + n * M - 1 + 1 = 1 + n * M by omega, hb.ang_add_mul_period]
  have := Real.pi_pos
  rw [div_lt_iff₀ (by positivity)] at hn
  linarith

end ConvexAround

/-! ## The boundary point at each angle -/

open Classical in
/-- The edge whose angular range `[ang k, ang (k+1))` contains `ψ`. -/
def edgeIdx (b : ℕ → ℂ) (ψ : ℝ) : ℕ := if h : ∃ k, ψ < ang b (k + 1) then Nat.find h else 0

/-- The weight of the far end of edge `k` at the point of angle `ψ`. -/
def lam (b : ℕ → ℂ) (k : ℕ) (ψ : ℝ) : ℝ :=
  ‖b k‖ * Real.sin (ψ - ang b k) /
    (‖b k‖ * Real.sin (ψ - ang b k) + ‖b (k + 1)‖ * Real.sin (ang b (k + 1) - ψ))

/-- The point of edge `k` at weight `t`. -/
def edgePt (b : ℕ → ℂ) (k : ℕ) (t : ℝ) : ℂ := b k + (t : ℂ) * (b (k + 1) - b k)

/-- The boundary point at angle `ψ`. -/
def bd (b : ℕ → ℂ) (ψ : ℝ) : ℂ := edgePt b (edgeIdx b ψ) (lam b (edgeIdx b ψ) ψ)

/-- The arclength position of vertex `k`. -/
def cum (b : ℕ → ℂ) (k : ℕ) : ℝ := arcLen b 0 k

/-- The arclength position of the point of edge `k` at weight `t`. -/
def edgeArc (b : ℕ → ℂ) (k : ℕ) (t : ℝ) : ℝ := cum b k + t * ‖b (k + 1) - b k‖

/-- The arclength position of the boundary point at angle `ψ`. -/
def arc (b : ℕ → ℂ) (ψ : ℝ) : ℝ := edgeArc b (edgeIdx b ψ) (lam b (edgeIdx b ψ) ψ)

theorem cum_succ (b : ℕ → ℂ) (k : ℕ) : cum b (k + 1) = cum b k + ‖b (k + 1) - b k‖ := by
  simp only [cum, arcLen, Nat.Ico_zero_eq_range, sum_range_succ]

theorem norm_sub_le_arcLen (b : ℕ → ℂ) {a c : ℕ} (h : a ≤ c) : ‖b c - b a‖ ≤ arcLen b a c := by
  induction c, h using Nat.le_induction with
  | base => simp [arcLen]
  | succ c hac ih =>
    rw [arcLen, sum_Ico_succ_top hac, ← arcLen]
    calc ‖b (c + 1) - b a‖ = ‖(b c - b a) + (b (c + 1) - b c)‖ := by ring_nf
      _ ≤ ‖b c - b a‖ + ‖b (c + 1) - b c‖ := norm_add_le _ _
      _ ≤ _ := by linarith

theorem arcLen_eq_cum (b : ℕ → ℂ) {a c : ℕ} (h : a ≤ c) : arcLen b a c = cum b c - cum b a := by
  simp only [cum, arcLen]
  rw [← sum_Ico_consecutive _ (Nat.zero_le a) h]; ring

theorem sin_chord_id (x x' Δ : ℝ) :
    Real.sin x' * Real.sin (Δ - x) - Real.sin x * Real.sin (Δ - x') = Real.sin Δ * Real.sin (x' - x) := by
  simp only [Real.sin_sub]; ring

/-- Points of edges in order: distance at most the arclength between. -/
theorem norm_edgePt_sub_le (b : ℕ → ℂ) {k k' : ℕ} {t t' : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (ht' : 0 ≤ t')
    (ht1' : t' ≤ 1) (h : k < k' ∨ (k = k' ∧ t ≤ t')) :
    ‖edgePt b k' t' - edgePt b k t‖ ≤ edgeArc b k' t' - edgeArc b k t := by
  rcases h with h | ⟨rfl, h⟩
  · have e1 : ‖b (k + 1) - edgePt b k t‖ = (1 - t) * ‖b (k + 1) - b k‖ := by
      rw [show b (k + 1) - edgePt b k t = ((1 - t : ℝ) : ℂ) * (b (k + 1) - b k) by
        simp only [edgePt]; push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have e2 : ‖edgePt b k' t' - b k'‖ = t' * ‖b (k' + 1) - b k'‖ := by
      rw [show edgePt b k' t' - b k' = (t' : ℂ) * (b (k' + 1) - b k') by simp only [edgePt]; ring, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ht']
    have e3 := norm_sub_le_arcLen b (show k + 1 ≤ k' by omega)
    rw [arcLen_eq_cum b (show k + 1 ≤ k' by omega), cum_succ] at e3
    calc ‖edgePt b k' t' - edgePt b k t‖
        = ‖(edgePt b k' t' - b k') + (b k' - b (k + 1)) + (b (k + 1) - edgePt b k t)‖ := by ring_nf
      _ ≤ ‖edgePt b k' t' - b k'‖ + ‖b k' - b (k + 1)‖ + ‖b (k + 1) - edgePt b k t‖ := norm_add₃_le
      _ ≤ _ := by rw [e1, e2]; simp only [edgeArc]; linarith
  · rw [show edgePt b k t' - edgePt b k t = ((t' - t : ℝ) : ℂ) * (b (k + 1) - b k) by
      simp only [edgePt]; push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    simp only [edgeArc]; ring_nf; rfl

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

theorem edgeIdx_spec {ψ : ℝ} (hψ : ang b 0 ≤ ψ) :
    ang b (edgeIdx b ψ) ≤ ψ ∧ ψ < ang b (edgeIdx b ψ + 1) := by
  have h := hb.exists_ang_gt ψ
  simp only [edgeIdx, dif_pos h]
  refine ⟨?_, Nat.find_spec h⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
  · rw [h0]; exact hψ
  · have := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
    rw [show Nat.find h - 1 + 1 = Nat.find h by omega] at this
    exact not_lt.1 this

theorem edgeIdx_eq {ψ : ℝ} {k : ℕ} (h1 : ang b k ≤ ψ) (h2 : ψ < ang b (k + 1)) : edgeIdx b ψ = k := by
  have h0 : ang b 0 ≤ ψ := le_trans (hb.ang_strictMono.monotone (Nat.zero_le k)) h1
  obtain ⟨a1, a2⟩ := hb.edgeIdx_spec h0
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hb.ang_strictMono.monotone (show edgeIdx b ψ + 1 ≤ k by omega); linarith
  · have := hb.ang_strictMono.monotone (show k + 1 ≤ edgeIdx b ψ by omega); linarith

theorem edgeIdx_mono {ψ ψ' : ℝ} (hψ : ang b 0 ≤ ψ) (h : ψ ≤ ψ') : edgeIdx b ψ ≤ edgeIdx b ψ' := by
  obtain ⟨a1, a2⟩ := hb.edgeIdx_spec hψ
  obtain ⟨b1, b2⟩ := hb.edgeIdx_spec (le_trans hψ h)
  by_contra hlt
  have := hb.ang_strictMono.monotone (show edgeIdx b ψ' + 1 ≤ edgeIdx b ψ by omega); linarith

/-- On edge `k`, between its angles: the weight is in `[0, 1]`, the denominator positive, and the point is at
angle `ψ`. -/
theorem edge_at {k : ℕ} {ψ : ℝ} (h1 : ang b k ≤ ψ) (h2 : ψ ≤ ang b (k + 1)) :
    0 < ‖b k‖ * Real.sin (ψ - ang b k) + ‖b (k + 1)‖ * Real.sin (ang b (k + 1) - ψ) ∧
    0 ≤ lam b k ψ ∧ lam b k ψ ≤ 1 ∧
    edgePt b k (lam b k ψ) = ((‖b k‖ * ‖b (k + 1)‖ * Real.sin (ang b (k + 1) - ang b k) /
      (‖b k‖ * Real.sin (ψ - ang b k) + ‖b (k + 1)‖ * Real.sin (ang b (k + 1) - ψ)) : ℝ) : ℂ) * cis ψ := by
  have hr := norm_pos_iff.2 (hb.ne_zero k)
  have hs := norm_pos_iff.2 (hb.ne_zero (k + 1))
  have hΔ := hb.ang_succ_lt k
  have hpi := Real.pi_pos
  have sx : 0 ≤ Real.sin (ψ - ang b k) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have sy : 0 ≤ Real.sin (ang b (k + 1) - ψ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have sΔ : 0 < Real.sin (ang b (k + 1) - ang b k) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hb.ang_lt_succ k]) (by linarith)
  set D := ‖b k‖ * Real.sin (ψ - ang b k) + ‖b (k + 1)‖ * Real.sin (ang b (k + 1) - ψ) with hD
  have hDpos : 0 < D := by
    rcases eq_or_lt_of_le h1 with e | e
    · rw [hD, ← e]; simp only [sub_self, Real.sin_zero, mul_zero, zero_add]; positivity
    · have : 0 < Real.sin (ψ - ang b k) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [hD]; nlinarith
  have hl0 : 0 ≤ lam b k ψ := div_nonneg (by positivity) hDpos.le
  have hl1 : lam b k ψ ≤ 1 := by
    rw [lam, ← hD, div_le_one hDpos, hD]; nlinarith
  refine ⟨hDpos, hl0, hl1, ?_⟩
  have key := chord_identity ‖b k‖ ‖b (k + 1)‖ (ang b k) (ang b (k + 1)) ψ
  rw [← hb.polar_ang k, ← hb.polar_ang (k + 1)] at key
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have e : edgePt b k (lam b k ψ) = ((1 / D : ℝ) : ℂ) * (((‖b (k + 1)‖ * Real.sin (ang b (k + 1) - ψ) : ℝ) : ℂ) *
      b k + ((‖b k‖ * Real.sin (ψ - ang b k) : ℝ) : ℂ) * b (k + 1)) := by
    have hl : lam b k ψ = ‖b k‖ * Real.sin (ψ - ang b k) / D := rfl
    simp only [edgePt, hl]
    have hD' : (D : ℂ) = ((‖b k‖ * Real.sin (ψ - ang b k) : ℝ) : ℂ) +
        ((‖b (k + 1)‖ * Real.sin (ang b (k + 1) - ψ) : ℝ) : ℂ) := by rw [hD]; push_cast; ring
    push_cast
    field_simp
    rw [hD']; push_cast; ring
  rw [e, key]; push_cast; ring

/-- The boundary point at an angle: on edge `edgeIdx b ψ`, at that angle, at positive radius. -/
theorem bd_spec {ψ : ℝ} (hψ : ang b 0 ≤ ψ) :
    0 ≤ lam b (edgeIdx b ψ) ψ ∧ lam b (edgeIdx b ψ) ψ ≤ 1 ∧ 0 < ‖bd b ψ‖ ∧
      bd b ψ = (‖bd b ψ‖ : ℂ) * cis ψ := by
  obtain ⟨a1, a2⟩ := hb.edgeIdx_spec hψ
  obtain ⟨hD, hl0, hl1, he⟩ := hb.edge_at a1 a2.le
  set k := edgeIdx b ψ
  have hr := norm_pos_iff.2 (hb.ne_zero k)
  have hs := norm_pos_iff.2 (hb.ne_zero (k + 1))
  have sΔ : 0 < Real.sin (ang b (k + 1) - ang b k) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hb.ang_lt_succ k]) (by linarith [hb.ang_succ_lt k])
  have hρ : 0 < ‖b k‖ * ‖b (k + 1)‖ * Real.sin (ang b (k + 1) - ang b k) /
      (‖b k‖ * Real.sin (ψ - ang b k) + ‖b (k + 1)‖ * Real.sin (ang b (k + 1) - ψ)) := by positivity
  have hn : ‖bd b ψ‖ = ‖b k‖ * ‖b (k + 1)‖ * Real.sin (ang b (k + 1) - ang b k) /
      (‖b k‖ * Real.sin (ψ - ang b k) + ‖b (k + 1)‖ * Real.sin (ang b (k + 1) - ψ)) := by
    rw [bd, he, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  refine ⟨hl0, hl1, by rw [hn]; exact hρ, ?_⟩
  rw [hn]; exact he

theorem bd_ang (k : ℕ) : bd b (ang b k) = b k := by
  rw [bd, hb.edgeIdx_eq le_rfl (hb.ang_lt_succ k)]
  simp [edgePt, lam]

theorem arc_ang (k : ℕ) : arc b (ang b k) = cum b k := by
  rw [arc, hb.edgeIdx_eq le_rfl (hb.ang_lt_succ k)]
  simp [edgeArc, lam]

/-- The boundary is `1`-Lipschitz in arclength, in the order of the angles. -/
theorem norm_bd_sub_le {ψ ψ' : ℝ} (hψ : ang b 0 ≤ ψ) (h : ψ ≤ ψ') :
    ‖bd b ψ' - bd b ψ‖ ≤ arc b ψ' - arc b ψ := by
  have hψ' : ang b 0 ≤ ψ' := le_trans hψ h
  obtain ⟨l0, l1, -⟩ := hb.bd_spec hψ
  obtain ⟨l0', l1', -⟩ := hb.bd_spec hψ'
  refine norm_edgePt_sub_le b l0 l1 l0' l1' ?_
  rcases lt_or_eq_of_le (hb.edgeIdx_mono hψ h) with hk | hk
  · exact Or.inl hk
  refine Or.inr ⟨hk, ?_⟩
  obtain ⟨a1, a2⟩ := hb.edgeIdx_spec hψ
  obtain ⟨b1, b2⟩ := hb.edgeIdx_spec hψ'
  rw [← hk] at b1 b2 ⊢
  set k := edgeIdx b ψ
  obtain ⟨hD, -⟩ := hb.edge_at a1 a2.le
  obtain ⟨hD', -⟩ := hb.edge_at b1 b2.le
  simp only [lam]
  rw [div_le_div_iff₀ hD hD']
  have hr := norm_pos_iff.2 (hb.ne_zero k)
  have hs := norm_pos_iff.2 (hb.ne_zero (k + 1))
  have hpi := Real.pi_pos
  have id := sin_chord_id (ψ - ang b k) (ψ' - ang b k) (ang b (k + 1) - ang b k)
  rw [show ang b (k + 1) - ang b k - (ψ - ang b k) = ang b (k + 1) - ψ by ring,
    show ang b (k + 1) - ang b k - (ψ' - ang b k) = ang b (k + 1) - ψ' by ring,
    show ψ' - ang b k - (ψ - ang b k) = ψ' - ψ by ring] at id
  have sΔ : 0 ≤ Real.sin (ang b (k + 1) - ang b k) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hb.ang_lt_succ k]) (by linarith [hb.ang_succ_lt k])
  have sd : 0 ≤ Real.sin (ψ' - ψ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hb.ang_succ_lt k])
  nlinarith [mul_nonneg sΔ sd, mul_pos hr hs]

end ConvexAround

/-! ## Periodicity, containment, the half-turn lemma -/

/-- The cosine rule in polar form. -/
theorem norm_sub_polar_sq (r s α β : ℝ) :
    ‖(r : ℂ) * cis α - (s : ℂ) * cis β‖ ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (β - α) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [cis, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq α, Real.sin_sq_add_cos_sq β]

theorem orient_edgePt_self (b : ℕ → ℂ) (k : ℕ) (t : ℝ) : orient (b k) (b (k + 1)) (edgePt b k t) = 0 := by
  rw [edgePt, orient_affine, orient_self_left, orient_self_right]; ring

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

theorem cum_add_period (k : ℕ) : cum b (k + M) = cum b k + perim b M := by
  simp only [cum, arcLen, Nat.Ico_zero_eq_range, perim]
  exact sum_range_add_period (f := fun j => ‖b (j + 1) - b j‖) (fun j => by
    simp only [show j + M + 1 = (j + 1) + M by omega, hb.periodic]) k

theorem edgeIdx_add_period {ψ : ℝ} (hψ : ang b 0 ≤ ψ) : edgeIdx b (ψ + 2 * π) = edgeIdx b ψ + M := by
  obtain ⟨a1, a2⟩ := hb.edgeIdx_spec hψ
  refine hb.edgeIdx_eq ?_ ?_
  · rw [hb.ang_add_period]; linarith
  · rw [show edgeIdx b ψ + M + 1 = (edgeIdx b ψ + 1) + M by omega, hb.ang_add_period]; linarith

theorem lam_add_period (k : ℕ) (ψ : ℝ) : lam b (k + M) (ψ + 2 * π) = lam b k ψ := by
  simp only [lam, show k + M + 1 = (k + 1) + M by omega, hb.periodic, hb.ang_add_period]
  ring_nf

theorem bd_add_period {ψ : ℝ} (hψ : ang b 0 ≤ ψ) : bd b (ψ + 2 * π) = bd b ψ := by
  simp only [bd, hb.edgeIdx_add_period hψ, hb.lam_add_period, edgePt,
    show edgeIdx b ψ + M + 1 = (edgeIdx b ψ + 1) + M by omega, hb.periodic]

theorem arc_add_period {ψ : ℝ} (hψ : ang b 0 ≤ ψ) : arc b (ψ + 2 * π) = arc b ψ + perim b M := by
  simp only [arc, edgeArc, hb.edgeIdx_add_period hψ, hb.lam_add_period, hb.cum_add_period,
    show edgeIdx b ψ + M + 1 = (edgeIdx b ψ + 1) + M by omega, hb.periodic]
  ring

theorem contains_edgePt (k : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Contains b M (edgePt b k t) := by
  intro j
  rw [edgePt, orient_affine]
  have := hb.convex j k
  have := hb.convex j (k + 1)
  nlinarith

theorem contains_bd {ψ : ℝ} (hψ : ang b 0 ≤ ψ) : Contains b M (bd b ψ) := by
  obtain ⟨l0, l1, -⟩ := hb.bd_spec hψ
  exact hb.contains_edgePt _ l0 l1

/-- Radial maximality: a point of the polygon at angle `ψ` is no farther out than the boundary point. -/
theorem le_norm_bd {ψ t : ℝ} (hψ : ang b 0 ≤ ψ) (ht : 0 ≤ t) (hz : Contains b M ((t : ℂ) * cis ψ)) :
    t ≤ ‖bd b ψ‖ := by
  obtain ⟨-, -, hρ, he⟩ := hb.bd_spec hψ
  set k := edgeIdx b ψ
  have h := hz k
  set ρ := ‖bd b ψ‖ with hρdef
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have e : (t : ℂ) * cis ψ = 0 + ((t / ρ : ℝ) : ℂ) * (bd b ψ - 0) := by
    rw [he]; push_cast; field_simp; ring
  rw [e, orient_affine, orient_zero] at h
  have h0 : orient (b k) (b (k + 1)) (bd b ψ) = 0 := orient_edgePt_self b k _
  rw [h0, mul_zero, add_zero] at h
  have hc := hb.cross_pos k
  have : t / ‖bd b ψ‖ ≤ 1 := by nlinarith
  rwa [div_le_one hρ] at this

/-- The half-turn lemma: the boundary from angle `ψ` to `ψ' ≥ ψ + π` is at least as long as the two radii. -/
theorem half_turn {ψ ψ' : ℝ} (hψ : ang b 0 ≤ ψ) (h : ψ + π ≤ ψ') :
    ‖bd b ψ‖ + ‖bd b ψ'‖ ≤ arc b ψ' - arc b ψ := by
  have hpi := Real.pi_pos
  have hz0 : ang b 0 ≤ ψ + π := by linarith
  have h1 := hb.norm_bd_sub_le hψ (show ψ ≤ ψ + π by linarith)
  have h2 := hb.norm_bd_sub_le hz0 h
  obtain ⟨-, -, -, ex⟩ := hb.bd_spec hψ
  obtain ⟨-, -, -, ez⟩ := hb.bd_spec hz0
  have e : ‖bd b (ψ + π) - bd b ψ‖ = ‖bd b ψ‖ + ‖bd b (ψ + π)‖ := by
    set ρx := ‖bd b ψ‖
    set ρz := ‖bd b (ψ + π)‖
    have : bd b (ψ + π) - bd b ψ = -(((ρx + ρz : ℝ) : ℂ) * cis ψ) := by
      have hc : cis π = -1 := by apply Complex.ext <;> simp [cis]
      rw [ex, ez, cis_add, hc]; push_cast; ring
    rw [this, norm_neg, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h3 : ‖bd b ψ'‖ - ‖bd b (ψ + π)‖ ≤ ‖bd b ψ' - bd b (ψ + π)‖ := norm_sub_norm_le _ _
  linarith

/-- The half-turn lemma, strict form: past a half turn (and short of three), strictly longer. -/
theorem half_turn_strict {ψ ψ' : ℝ} (hψ : ang b 0 ≤ ψ) (h : ψ + π < ψ') (h' : ψ' < ψ + 3 * π) :
    ‖bd b ψ‖ + ‖bd b ψ'‖ < arc b ψ' - arc b ψ := by
  have hpi := Real.pi_pos
  have hz0 : ang b 0 ≤ ψ + π := by linarith
  have h1 := hb.norm_bd_sub_le hψ (show ψ ≤ ψ + π by linarith)
  have h2 := hb.norm_bd_sub_le hz0 h.le
  obtain ⟨-, -, -, ex⟩ := hb.bd_spec hψ
  obtain ⟨-, -, hzp, ez⟩ := hb.bd_spec hz0
  obtain ⟨-, -, hyp, ey⟩ := hb.bd_spec (show ang b 0 ≤ ψ' by linarith)
  have e : ‖bd b (ψ + π) - bd b ψ‖ = ‖bd b ψ‖ + ‖bd b (ψ + π)‖ := by
    set ρx := ‖bd b ψ‖
    set ρz := ‖bd b (ψ + π)‖
    have : bd b (ψ + π) - bd b ψ = -(((ρx + ρz : ℝ) : ℂ) * cis ψ) := by
      have hc : cis π = -1 := by apply Complex.ext <;> simp [cis]
      rw [ex, ez, cis_add, hc]; push_cast; ring
    rw [this, norm_neg, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hcos : Real.cos (ψ' - (ψ + π)) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun hc => ?_
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 hc
    linarith
  have hsq := norm_sub_polar_sq ‖bd b ψ'‖ ‖bd b (ψ + π)‖ ψ' (ψ + π)
  rw [← ey, ← ez] at hsq
  have h3 : ‖bd b ψ'‖ - ‖bd b (ψ + π)‖ < ‖bd b ψ' - bd b (ψ + π)‖ := by
    have hpos : 0 < 2 * ‖bd b ψ'‖ * ‖bd b (ψ + π)‖ * (1 - Real.cos ((ψ + π) - ψ'))  := by
      rw [show (ψ + π) - ψ' = -(ψ' - (ψ + π)) by ring, Real.cos_neg]
      have := mul_pos hyp hzp; nlinarith
    have : (‖bd b ψ'‖ - ‖bd b (ψ + π)‖) ^ 2 < ‖bd b ψ' - bd b (ψ + π)‖ ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by
      rcases le_or_gt 0 (‖bd b ψ'‖ - ‖bd b (ψ + π)‖) with hh | hh
      · exact this
      · nlinarith [norm_nonneg (bd b ψ' - bd b (ψ + π))]) |>.trans_le' le_rfl
  linarith

end ConvexAround

/-! ## Corners and sides -/

/-- The dot product. -/
def dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

theorem lagrange (u v : ℂ) : dot u v ^ 2 + cross u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; simp only [dot, cross]; ring

theorem sq_norm_eq (d : ℂ) : ‖d‖ ^ 2 = d.re ^ 2 + d.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem eq_mul_of_cross_eq_zero {d v : ℂ} (hd : d ≠ 0) (h : cross d v = 0) :
    v = ((dot d v / ‖d‖ ^ 2 : ℝ) : ℂ) * d := by
  have hpos : 0 < ‖d‖ ^ 2 := by have := norm_pos_iff.2 hd; positivity
  have hn := sq_norm_eq d
  simp only [cross] at h
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, dot]
    rw [div_mul_eq_mul_div, eq_div_iff hpos.ne', hn]; linear_combination (-d.im) * h
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, dot]
    rw [div_mul_eq_mul_div, eq_div_iff hpos.ne', hn]; linear_combination d.re * h

theorem cross_mul_right (u v : ℂ) (c : ℝ) : cross u ((c : ℂ) * v) = c * cross u v := by
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

theorem cross_mul_left (u v : ℂ) (c : ℝ) : cross ((c : ℂ) * u) v = c * cross u v := by
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

theorem cross_add_right (u v w : ℂ) : cross u (v + w) = cross u v + cross u w := by
  simp only [cross, Complex.add_re, Complex.add_im]; ring

theorem cross_add_left (u v w : ℂ) : cross (u + v) w = cross u w + cross v w := by
  simp only [cross, Complex.add_re, Complex.add_im]; ring

theorem cross_self (u : ℂ) : cross u u = 0 := by simp only [cross]; ring

theorem cross_sub_self (u v : ℂ) : cross u (v - u) = cross u v := by
  simp only [cross, Complex.sub_re, Complex.sub_im]; ring

theorem orient_eq_cross (a b z : ℂ) : orient a b z = cross (b - a) (z - a) := rfl

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

theorem periodic_mul (k n : ℕ) : b (k + n * M) = b k := by
  induction n with
  | zero => simp
  | succ n ih => rw [show k + (n + 1) * M = (k + n * M) + M by ring, hb.periodic, ih]

theorem eq_mod (k : ℕ) : b k = b (k % M) := by
  conv_lhs => rw [← Nat.mod_add_div k M, mul_comm, hb.periodic_mul]

theorem prev_succ (k : ℕ) : b (k + 1 + M - 1) = b k := by
  have := hb.pos
  rw [show k + 1 + M - 1 = k + M by omega, hb.periodic]

theorem isCorner_add_period (k : ℕ) : IsCorner b M (k + M) ↔ IsCorner b M k := by
  have := hb.pos
  simp only [IsCorner, show k + M + M - 1 = (k + M - 1) + M by omega, hb.periodic,
    show k + M + 1 = (k + 1) + M by omega]

theorem isCorner_add_mul_period (k n : ℕ) : IsCorner b M (k + n * M) ↔ IsCorner b M k := by
  induction n with
  | zero => simp
  | succ n ih => rw [show k + (n + 1) * M = (k + n * M) + M by ring, hb.isCorner_add_period, ih]

/-- At a vertex that is not a corner, the polygon goes straight on: the next edge is a positive multiple of the
previous one. -/
theorem flat_step {k : ℕ} (hk : ¬ IsCorner b M (k + 1)) :
    ∃ c : ℝ, 0 < c ∧ b (k + 2) - b (k + 1) = (c : ℂ) * (b (k + 1) - b k) := by
  have hflat : orient (b k) (b (k + 1)) (b (k + 2)) = 0 := by
    have h1 := hb.convex (k + 1 + M - 1) (k + 2)
    rw [show k + 1 + M - 1 + 1 = k + 1 + M by have := hb.pos; omega, hb.periodic, hb.prev_succ] at h1
    simp only [IsCorner, hb.prev_succ, not_lt] at hk
    linarith
  have hd : b (k + 1) - b k ≠ 0 := by
    intro h; have := hb.cross_pos k; rw [← cross_sub_self, h] at this; simp [cross] at this
  have hc : cross (b (k + 1) - b k) (b (k + 2) - b (k + 1)) = 0 := by
    rw [← hflat, orient_eq_cross]; simp only [cross, Complex.sub_re, Complex.sub_im]; ring
  have e := eq_mul_of_cross_eq_zero hd hc
  refine ⟨_, ?_, e⟩
  have p1 := hb.cross_pos (k + 1)
  have p0 := hb.cross_pos k
  rw [← cross_sub_self, e, cross_mul_right] at p1
  have : cross (b (k + 1)) (b (k + 1) - b k) = cross (b k) (b (k + 1)) := by
    simp only [cross, Complex.sub_re, Complex.sub_im]; ring
  rw [this] at p1
  exact pos_of_mul_pos_left p1 p0.le |> fun h => by nlinarith

end ConvexAround

open Classical in
/-- The first corner at or after `a`. -/
def firstCorner (b : ℕ → ℂ) (M a : ℕ) : ℕ :=
  if h : ∃ j, a ≤ j ∧ IsCorner b M j then Nat.find h else a

theorem sum_arg_eq_ang (b : ℕ → ℂ) {a c : ℕ} (h : a ≤ c) :
    ∑ j ∈ Ico a c, arg (b (j + 1) / b j) = ang b c - ang b a := by
  simp only [ang]; rw [← sum_range_add_sum_Ico _ h]; ring

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

open Classical

/-- A farthest vertex is a corner. -/
theorem exists_corner : ∃ k, IsCorner b M k := by
  have hM := hb.pos
  obtain ⟨k0, -, hmax⟩ := (range M).exists_max_image (fun k => ‖b k‖) ⟨0, mem_range.2 hM⟩
  have hmax' : ∀ j, ‖b j‖ ≤ ‖b k0‖ := fun j => by
    rw [hb.eq_mod j]; exact hmax _ (mem_range.2 (Nat.mod_lt _ hM))
  refine ⟨k0 + M, by_contra fun hk => ?_⟩
  have hk' : ¬ IsCorner b M (k0 + M - 1 + 1) := by rwa [show k0 + M - 1 + 1 = k0 + M by omega]
  obtain ⟨c, hc, he⟩ := hb.flat_step hk'
  rw [show k0 + M - 1 + 2 = (k0 + 1) + M by omega, show k0 + M - 1 + 1 = k0 + M by omega, hb.periodic,
    hb.periodic] at he
  set p := b (k0 + M - 1)
  have hd : b k0 - p ≠ 0 := by
    intro h
    have := hb.cross_pos (k0 + M - 1)
    rw [show k0 + M - 1 + 1 = k0 + M by omega, hb.periodic, ← cross_sub_self] at this
    rw [h] at this; simp [cross] at this
  have h1 := hmax' (k0 + 1)
  have h2 := hmax' (k0 + M - 1)
  have e1 : b (k0 + 1) = b k0 + (c : ℂ) * (b k0 - p) := by rw [← he]; ring
  have hp : p = b k0 - (b k0 - p) := by ring
  rw [e1] at h1
  change ‖p‖ ≤ ‖b k0‖ at h2
  rw [hp] at h2
  have s1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have s2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hdn : 0 < ‖b k0 - p‖ ^ 2 := by have := norm_pos_iff.2 hd; positivity
  rw [sq_norm_eq, sq_norm_eq] at s1 s2
  rw [sq_norm_eq] at hdn
  set e := b k0 - p
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at s1 s2
  nlinarith [mul_pos hc hdn]

theorem exists_corner_ge (a : ℕ) : ∃ j, a ≤ j ∧ IsCorner b M j := by
  obtain ⟨k, hk⟩ := hb.exists_corner
  refine ⟨k + a * M, ?_, (hb.isCorner_add_mul_period k a).2 hk⟩
  have := hb.pos; nlinarith

theorem firstCorner_spec (a : ℕ) : a ≤ firstCorner b M a ∧ IsCorner b M (firstCorner b M a) := by
  simp only [firstCorner, dif_pos (hb.exists_corner_ge a)]; exact Nat.find_spec (hb.exists_corner_ge a)

theorem firstCorner_le {a j : ℕ} (h : a ≤ j) (hj : IsCorner b M j) : firstCorner b M a ≤ j := by
  simp only [firstCorner, dif_pos (hb.exists_corner_ge a)]; exact Nat.find_min' _ ⟨h, hj⟩

theorem not_corner_of_lt_firstCorner {a j : ℕ} (h : a ≤ j) (hj : j < firstCorner b M a) : ¬ IsCorner b M j :=
  fun hc => absurd (hb.firstCorner_le h hc) (not_le.2 hj)

theorem firstCorner_of_corner {a : ℕ} (ha : IsCorner b M a) : firstCorner b M a = a :=
  le_antisymm (hb.firstCorner_le le_rfl ha) (hb.firstCorner_spec a).1

theorem firstCorner_succ_of_not {a : ℕ} (ha : ¬ IsCorner b M a) : firstCorner b M (a + 1) = firstCorner b M a := by
  obtain ⟨s1, s2⟩ := hb.firstCorner_spec a
  have hlt : a < firstCorner b M a := lt_of_le_of_ne s1 (fun h => ha (by rw [h]; exact s2))
  have t1 := (hb.firstCorner_spec (a + 1)).1
  exact le_antisymm (hb.firstCorner_le (by omega) s2)
    (hb.firstCorner_le (by omega) (hb.firstCorner_spec (a + 1)).2)

theorem firstCorner_add_period (a : ℕ) : firstCorner b M (a + M) = firstCorner b M a + M := by
  obtain ⟨s1, s2⟩ := hb.firstCorner_spec a
  obtain ⟨t1, t2⟩ := hb.firstCorner_spec (a + M)
  refine le_antisymm (hb.firstCorner_le (by omega) ((hb.isCorner_add_period _).2 s2)) ?_
  have : firstCorner b M a ≤ firstCorner b M (a + M) - M := by
    refine hb.firstCorner_le (by omega) ?_
    rw [← hb.isCorner_add_period, show firstCorner b M (a + M) - M + M = firstCorner b M (a + M) by omega]
    exact t2
  omega

theorem nextCorner_eq (k : ℕ) : nextCorner b M k = firstCorner b M (k + 1) := by
  have h : ∃ j, k < j ∧ IsCorner b M j := by
    obtain ⟨j, hj, hc⟩ := hb.exists_corner_ge (k + 1); exact ⟨j, by omega, hc⟩
  simp only [nextCorner, firstCorner, dif_pos h, dif_pos (hb.exists_corner_ge (k + 1))]
  congr 1

theorem nextCorner_spec (k : ℕ) : k < nextCorner b M k ∧ IsCorner b M (nextCorner b M k) := by
  rw [hb.nextCorner_eq]; obtain ⟨h1, h2⟩ := hb.firstCorner_spec (k + 1); exact ⟨by omega, h2⟩

theorem nextCorner_le_period {k : ℕ} (hk : IsCorner b M k) : nextCorner b M k ≤ k + M := by
  rw [hb.nextCorner_eq]
  exact hb.firstCorner_le (by have := hb.pos; omega) ((hb.isCorner_add_period k).2 hk)

theorem nextCorner_add_period (k : ℕ) : nextCorner b M (k + M) = nextCorner b M k + M := by
  rw [hb.nextCorner_eq, hb.nextCorner_eq, show k + M + 1 = (k + 1) + M by omega, hb.firstCorner_add_period]

/-- Telescoping over the corners. -/
theorem sum_corners_telescope (f : ℕ → ℝ) {a c : ℕ} (h : a ≤ c) :
    ∑ k ∈ (Ico a c).filter (IsCorner b M), (f (nextCorner b M k) - f k) =
      f (firstCorner b M c) - f (firstCorner b M a) := by
  classical
  induction c, h using Nat.le_induction with
  | base => simp
  | succ c hac ih =>
    rw [Nat.Ico_succ_right_eq_insert_Ico hac, filter_insert]
    by_cases hc : IsCorner b M c
    · rw [if_pos hc, sum_insert (by simp), ih, hb.nextCorner_eq, hb.firstCorner_of_corner hc]; ring
    · rw [if_neg hc, ih, hb.firstCorner_succ_of_not hc]

theorem sum_corners_period (f : ℕ → ℝ) (L : ℝ) (hf : ∀ k, f (k + M) = f k + L) :
    ∑ k ∈ (range M).filter (IsCorner b M), (f (nextCorner b M k) - f k) = L := by
  have h0 := hb.firstCorner_add_period 0
  rw [zero_add] at h0
  rw [← Nat.Ico_zero_eq_range, hb.sum_corners_telescope f (Nat.zero_le M), h0, hf]
  ring

/-- Along a side the edges are positive multiples of the first. -/
theorem side_edges {k j : ℕ} (hkj : k ≤ j) (hj : j < nextCorner b M k) :
    ∃ c : ℝ, 0 < c ∧ b (j + 1) - b j = (c : ℂ) * (b (k + 1) - b k) := by
  induction j, hkj using Nat.le_induction with
  | base => exact ⟨1, one_pos, by push_cast; ring⟩
  | succ j hkj ih =>
    obtain ⟨c, hc, he⟩ := ih (by omega)
    have hnc : ¬ IsCorner b M (j + 1) := by
      rw [hb.nextCorner_eq] at hj
      exact hb.not_corner_of_lt_firstCorner (by omega) hj
    obtain ⟨c', hc', he'⟩ := hb.flat_step hnc
    refine ⟨c' * c, mul_pos hc' hc, ?_⟩
    rw [show j + 1 + 1 = j + 2 by ring, he', he]; push_cast; ring

/-- Along a side the vertices advance along the first edge, arclength with them. -/
theorem side_pos {k j : ℕ} (hkj : k ≤ j) (hj : j ≤ nextCorner b M k) :
    ∃ s : ℝ, 0 ≤ s ∧ (k < j → 0 < s) ∧ b j - b k = (s : ℂ) * (b (k + 1) - b k) ∧
      arcLen b k j = s * ‖b (k + 1) - b k‖ := by
  induction j, hkj using Nat.le_induction with
  | base => exact ⟨0, le_rfl, fun h => absurd h (lt_irrefl _), by simp, by simp [arcLen]⟩
  | succ j hkj ih =>
    obtain ⟨s, hs, -, he, ha⟩ := ih (by omega)
    obtain ⟨c, hc, hce⟩ := hb.side_edges hkj (by omega)
    refine ⟨s + c, by linarith, fun _ => by linarith, ?_, ?_⟩
    · rw [show b (j + 1) - b k = (b j - b k) + (b (j + 1) - b j) by ring, he, hce]; push_cast; ring
    · rw [arcLen, sum_Ico_succ_top hkj, ← arcLen, ha, hce, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc.le]; ring

theorem side_arcLen (k : ℕ) : arcLen b k (nextCorner b M k) = ‖b (nextCorner b M k) - b k‖ := by
  obtain ⟨s, hs, -, he, ha⟩ := hb.side_pos (hb.nextCorner_spec k).1.le le_rfl
  rw [ha, he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]

theorem side_on_line {k j : ℕ} (hkj : k ≤ j) (hj : j ≤ nextCorner b M k) : orient (b k) (b (k + 1)) (b j) = 0 := by
  obtain ⟨s, -, -, he, -⟩ := hb.side_pos hkj hj
  rw [orient_eq_cross, he, cross_mul_right, cross_self, mul_zero]

theorem side_cross_pos (k : ℕ) : 0 < cross (b k) (b (nextCorner b M k)) := by
  obtain ⟨s, -, hs, he, -⟩ := hb.side_pos (hb.nextCorner_spec k).1.le le_rfl
  have := hs (hb.nextCorner_spec k).1
  rw [← cross_sub_self, he, cross_mul_right, cross_sub_self]
  exact mul_pos this (hb.cross_pos k)

theorem gap_eq (k : ℕ) : gap b M k = ang b (nextCorner b M k) - ang b k :=
  sum_arg_eq_ang b (hb.nextCorner_spec k).1.le

/-- A side subtends an angle in `(0, π)`. -/
theorem gap_mem {k : ℕ} (hk : IsCorner b M k) : 0 < gap b M k ∧ gap b M k < π := by
  rw [hb.gap_eq]
  set n := nextCorner b M k
  have h1 := hb.ang_strictMono (hb.nextCorner_spec k).1
  have h2 : ang b n ≤ ang b k + 2 * π := by
    rw [← hb.ang_add_period]; exact hb.ang_strictMono.monotone (hb.nextCorner_le_period hk)
  refine ⟨by linarith, ?_⟩
  have hc := hb.side_cross_pos k
  rw [hb.polar_ang k, hb.polar_ang n, cross_polar] at hc
  have hr := norm_pos_iff.2 (hb.ne_zero k)
  have hs := norm_pos_iff.2 (hb.ne_zero n)
  have hsin : 0 < Real.sin (ang b n - ang b k) := by
    by_contra hh; push Not at hh
    have : 0 < ‖b k‖ * ‖b n‖ := mul_pos hr hs
    nlinarith
  by_contra hh; push Not at hh
  have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := ang b n - ang b k - 2 * π) (by linarith) (by linarith)
  rw [show ang b n - ang b k - 2 * π = (ang b n - ang b k) - 2 * π by ring, Real.sin_sub_two_pi] at this
  linarith

end ConvexAround

/-! ## Step 1: `4 S² ≤ perim Q · perim C` -/

/-- A chord between points at angles `α`, `β` and radii `r`, `r'`. -/
theorem chord_ge {r r' α β : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (hs : 0 ≤ Real.sin ((β - α) / 2)) :
    2 * Real.sin ((β - α) / 2) * Real.sqrt (r * r') ≤ ‖(r' : ℂ) * cis β - (r : ℂ) * cis α‖ := by
  have h := norm_sub_polar_sq r' r β α
  have hc : Real.cos (α - β) = 1 - 2 * Real.sin ((β - α) / 2) ^ 2 := by
    rw [show α - β = -(2 * ((β - α) / 2)) by ring, Real.cos_neg, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq ((β - α) / 2)]
  rw [hc] at h
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [h, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hr hr')]
  nlinarith [sq_nonneg (r - r')]

theorem inv_polar {r α : ℝ} (hr : 0 < r) : inv ((r : ℂ) * cis α) = ((1 / r : ℝ) : ℂ) * cis α := by
  rw [inv, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast; field_simp

/-- Step 1, for any convex polygon `C` around `0` containing the inverses of `Q`'s corners. -/
theorem step_one {b c : ℕ → ℂ} {M m : ℕ} (hb : ConvexAround b M) (hc : ConvexAround c m)
    (hW : ∀ k, IsCorner b M k → Contains c m (inv (b k))) :
    4 * sinSum b M ^ 2 ≤ perim b M * perim c m := by
  classical
  set Cs := (range M).filter (IsCorner b M) with hCs
  set n := nextCorner b M
  set r : ℕ → ℝ := fun k => ‖b k‖
  set g : ℕ → ℝ := fun k => gap b M k
  set sn : ℕ → ℝ := fun k => Real.sin (g k / 2)
  set ψ : ℕ → ℝ := fun k => ang b k + 2 * π
  set w : ℕ → ℂ := fun k => bd c (ψ k)
  have hpi := Real.pi_pos
  have hr : ∀ k, 0 < r k := fun k => norm_pos_iff.2 (hb.ne_zero k)
  have hψ : ∀ k, ang c 0 ≤ ψ k := fun k => by
    have h1 : ang c 0 ≤ π := by simp only [ang, range_zero, sum_empty, add_zero]; exact arg_le_pi _
    have h2 : -π < ang b 0 := by simp only [ang, range_zero, sum_empty, add_zero]; exact neg_pi_lt_arg _
    have h3 := hb.ang_strictMono.monotone (Nat.zero_le k)
    simp only [ψ]; linarith
  have hsn : ∀ k ∈ Cs, 0 ≤ sn k := fun k hk => by
    have := hb.gap_mem (mem_filter.1 hk).2
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by simp only [g] at *; linarith) (by simp only [g] at *; linarith)
  have hgap : ∀ k, g k = ang b (n k) - ang b k := fun k => hb.gap_eq k
  -- the side of `Q`
  have hA : ∀ k ∈ Cs, 2 * sn k * Real.sqrt (r k * r (n k)) ≤ ‖b (n k) - b k‖ := fun k hk => by
    have := chord_ge (r := r k) (r' := r (n k)) (α := ang b k) (β := ang b (n k)) (hr k).le (hr _).le
      (by rw [← hgap]; exact hsn k hk)
    rw [← hgap] at this
    rwa [← hb.polar_ang, ← hb.polar_ang] at this
  have hAsum : ∑ k ∈ Cs, ‖b (n k) - b k‖ ≤ perim b M := by
    calc ∑ k ∈ Cs, ‖b (n k) - b k‖ ≤ ∑ k ∈ Cs, (cum b (n k) - cum b k) := sum_le_sum fun k hk => by
          rw [← arcLen_eq_cum b (hb.nextCorner_spec k).1.le]
          exact norm_sub_le_arcLen b (hb.nextCorner_spec k).1.le
      _ = perim b M := hb.sum_corners_period (cum b) _ hb.cum_add_period
  -- the boundary of `C` on the corner rays
  have hw : ∀ k, IsCorner b M k → 1 / r k ≤ ‖w k‖ := fun k hk => by
    refine hc.le_norm_bd (hψ k) (by have := hr k; positivity) ?_
    have := hW k hk
    rwa [hb.polar_ang k, inv_polar (hr k), ← cis_add_two_pi] at this
  have hB : ∀ k ∈ Cs, 2 * sn k / Real.sqrt (r k * r (n k)) ≤ ‖w (n k) - w k‖ := fun k hk => by
    have hk' := (mem_filter.1 hk).2
    have hn' := (hb.nextCorner_spec k).2
    obtain ⟨-, -, hw1, e1⟩ := hc.bd_spec (hψ k)
    obtain ⟨-, -, hw2, e2⟩ := hc.bd_spec (hψ (n k))
    have hch := chord_ge (r := ‖w k‖) (r' := ‖w (n k)‖) (α := ψ k) (β := ψ (n k)) (norm_nonneg _)
      (norm_nonneg _) (by
        rw [show ψ (n k) - ψ k = g k by simp only [ψ, hgap]; ring]; exact hsn k hk)
    rw [← e1, ← e2, show ψ (n k) - ψ k = g k by simp only [ψ, hgap]; ring] at hch
    refine le_trans ?_ hch
    have h1 := hw k hk'
    have h2 := hw (n k) hn'
    have hrr : 0 < r k * r (n k) := mul_pos (hr k) (hr _)
    have hsq : 1 / Real.sqrt (r k * r (n k)) ≤ Real.sqrt (‖w k‖ * ‖w (n k)‖) := by
      rw [one_div, ← Real.sqrt_inv]
      refine Real.sqrt_le_sqrt ?_
      calc (r k * r (n k))⁻¹ = (1 / r k) * (1 / r (n k)) := by field_simp
        _ ≤ ‖w k‖ * ‖w (n k)‖ := mul_le_mul h1 h2 (by have := hr (n k); positivity) (norm_nonneg _)
    calc 2 * sn k / Real.sqrt (r k * r (n k)) = 2 * sn k * (1 / Real.sqrt (r k * r (n k))) := by ring
      _ ≤ 2 * sn k * Real.sqrt (‖w k‖ * ‖w (n k)‖) :=
          mul_le_mul_of_nonneg_left hsq (by have := hsn k hk; positivity)
  have hBsum : ∑ k ∈ Cs, ‖w (n k) - w k‖ ≤ perim c m := by
    calc ∑ k ∈ Cs, ‖w (n k) - w k‖ ≤ ∑ k ∈ Cs, (arc c (ψ (n k)) - arc c (ψ k)) := sum_le_sum fun k hk =>
          hc.norm_bd_sub_le (hψ k) (by
            simp only [ψ]; linarith [hb.ang_strictMono.monotone (hb.nextCorner_spec k).1.le])
      _ = perim c m := hb.sum_corners_period (fun j => arc c (ψ j)) _ fun j => by
          simp only [ψ]; rw [hb.ang_add_period, show ang b j + 2 * π + 2 * π = (ang b j + 2 * π) + 2 * π by ring,
            hc.arc_add_period (hψ j)]
  -- Cauchy–Schwarz
  set A : ℕ → ℝ := fun k => sn k * Real.sqrt (r k * r (n k))
  set B : ℕ → ℝ := fun k => sn k / Real.sqrt (r k * r (n k))
  have hAle : ∑ k ∈ Cs, A k ≤ perim b M / 2 := by
    simp only [A]
    have e : ∑ k ∈ Cs, 2 * sn k * Real.sqrt (r k * r (n k)) = 2 * ∑ k ∈ Cs, sn k * Real.sqrt (r k * r (n k)) := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    linarith [sum_le_sum hA, e]
  have hBle : ∑ k ∈ Cs, B k ≤ perim c m / 2 := by
    have e : ∑ k ∈ Cs, 2 * sn k / Real.sqrt (r k * r (n k)) = 2 * ∑ k ∈ Cs, sn k / Real.sqrt (r k * r (n k)) := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    simp only [B]
    linarith [sum_le_sum hB, e]
  have hCS := sum_mul_sq_le_sq_mul_sq Cs (fun k => Real.sqrt (A k)) (fun k => Real.sqrt (B k))
  have hAB : ∀ k ∈ Cs, Real.sqrt (A k) * Real.sqrt (B k) = sn k := fun k hk => by
    have hrr : 0 < Real.sqrt (r k * r (n k)) := Real.sqrt_pos.2 (mul_pos (hr k) (hr _))
    rw [← Real.sqrt_mul (by have := hsn k hk; positivity)]
    simp only [A, B]
    rw [show sn k * Real.sqrt (r k * r (n k)) * (sn k / Real.sqrt (r k * r (n k))) = sn k ^ 2 by
      field_simp]
    exact Real.sqrt_sq (hsn k hk)
  rw [sum_congr rfl hAB] at hCS
  have hA0 : ∀ k ∈ Cs, 0 ≤ A k := fun k hk => mul_nonneg (hsn k hk) (Real.sqrt_nonneg _)
  have hB0 : ∀ k ∈ Cs, 0 ≤ B k := fun k hk => div_nonneg (hsn k hk) (Real.sqrt_nonneg _)
  rw [sum_congr rfl fun k hk => Real.sq_sqrt (hA0 k hk), sum_congr rfl fun k hk => Real.sq_sqrt (hB0 k hk)] at hCS
  have hS : sinSum b M = ∑ k ∈ Cs, sn k := by simp only [sinSum, Cs, sn, g]
  rw [hS]
  have hsA := sum_nonneg hA0
  have hsB := sum_nonneg hB0
  have := mul_le_mul hAle hBle hsB (by linarith)
  nlinarith
/-! ## Plane lemmas for Steps 2–5 -/

theorem arg_polar {ρ θ : ℝ} (hρ : 0 < ρ) (h1 : -π < θ) (h2 : θ ≤ π) : arg ((ρ : ℂ) * cis θ) = θ := by
  rw [arg_real_mul _ hρ, cis_eq_exp, Complex.exp_mul_I]
  exact arg_cos_add_sin_mul_I ⟨h1, h2⟩

/-- A point of a chord between points at angles `α < β < α + π`: nonzero, at a lifted angle in `[α, β]`. -/
theorem chord_angle {r r' α β μ : ℝ} (hr : 0 < r) (hr' : 0 < r') (h0 : 0 < β - α) (h1 : β - α < π)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {P P' x : ℂ} (hP : P = (r : ℂ) * cis α) (hP' : P' = (r' : ℂ) * cis β)
    (hx : x = P + (μ : ℂ) * (P' - P)) :
    0 < ‖x‖ ∧ 0 ≤ arg (x / P) ∧ arg (x / P) ≤ β - α ∧ x = (‖x‖ : ℂ) * cis (α + arg (x / P)) := by
  have hPne : P ≠ 0 := by
    rw [hP]; intro h; have := congrArg norm h
    rw [norm_mul, norm_cis, Complex.norm_real, Real.norm_of_nonneg hr.le] at this; simp at this; linarith
  set v := P' / P with hvdef
  have hv : v = (((r' / r : ℝ)) : ℂ) * cis (β - α) := by
    rw [hvdef, hP, hP', show β = α + (β - α) by ring, cis_add, show α + (β - α) - α = β - α by ring]
    have : cis α ≠ 0 := fun h => by have := norm_cis α; rw [h, norm_zero] at this; norm_num at this
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    push_cast; field_simp
  have hvim : 0 < v.im := by
    rw [hv]; simp only [cis, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (div_pos hr' hr) (Real.sin_pos_of_pos_of_lt_pi h0 h1)
  have hargv : arg v = β - α := by rw [hv]; exact arg_polar (div_pos hr' hr) (by linarith) h1.le
  set q := x / P with hqdef
  have hq : q = 1 + (μ : ℂ) * (v - 1) := by rw [hqdef, hx, hvdef]; field_simp
  have hqim : q.im = μ * v.im := by rw [hq]; simp
  have hq0 : 0 ≤ arg q := arg_nonneg_iff.2 (by rw [hqim]; exact mul_nonneg hμ0 hvim.le)
  have hqne : q ≠ 0 := by
    intro h
    rcases eq_or_lt_of_le hμ0 with e | e
    · rw [hq, ← e] at h; simp at h
    · have := hqim; rw [h, Complex.zero_im] at this; nlinarith [mul_pos e hvim]
  have hqv : arg q ≤ β - α := by
    rw [← hargv]
    rcases eq_or_lt_of_le hμ0 with e | e
    · rw [hq, ← e]; simp only [Complex.ofReal_zero, zero_mul, add_zero, arg_one]; exact arg_nonneg_iff.2 hvim.le
    · have hqim' : 0 < q.im := by rw [hqim]; exact mul_pos e hvim
      have := arg_div_eq_sub hqim' hvim
      have hnn : 0 ≤ arg (v / q) := by
        refine arg_nonneg_iff.2 ?_
        rw [Complex.div_im]
        have hn := Complex.normSq_pos.2 hqne
        have : v.im * q.re / Complex.normSq q - v.re * q.im / Complex.normSq q =
            (1 - μ) * v.im / Complex.normSq q := by
          rw [← sub_div, hq]; congr 1; simp; ring
        rw [this]; exact div_nonneg (mul_nonneg (by linarith) hvim.le) hn.le
      linarith
  have hxq : x = P * q := by rw [hqdef]; field_simp
  have hnx : ‖x‖ = r * ‖q‖ := by rw [hxq, norm_mul, hP, norm_mul, norm_cis, Complex.norm_real,
    Real.norm_of_nonneg hr.le, mul_one]
  refine ⟨by rw [hnx]; exact mul_pos hr (norm_pos_iff.2 hqne), hq0, hqv, ?_⟩
  rw [hnx, cis_add]
  conv_lhs => rw [hxq, hP, polar q]
  push_cast; ring

/-- A point of the closed left of a line on the ray of a point `x` of the line, with `0` strictly left, is no
farther out than `x`. -/
theorem ray_le_of_line {a a' x : ℂ} {ψ t : ℝ} (h0 : 0 < orient a a' 0) (hx : orient a a' x = 0)
    (hxp : x = (‖x‖ : ℂ) * cis ψ) (hxn : 0 < ‖x‖) (hy : 0 ≤ orient a a' ((t : ℂ) * cis ψ)) : t ≤ ‖x‖ := by
  set ρ := ‖x‖
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hxn.ne'
  have e : (t : ℂ) * cis ψ = 0 + ((t / ρ : ℝ) : ℂ) * (x - 0) := by rw [hxp]; push_cast; field_simp; ring
  rw [e, orient_affine, hx, mul_zero, add_zero] at hy
  have : t / ρ ≤ 1 := by nlinarith
  rwa [div_le_one hxn] at this

/-- The foot of the perpendicular from `0` to the line through `u`, `w`, when the angle at `0` is obtuse: inside
the segment, with the right angles and the supporting half-plane. -/
theorem foot {u w : ℂ} (hc : 0 < cross u w) (hd : dot u w < 0) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ ∃ f : ℂ, f = u + (μ : ℂ) * (w - u) ∧ 0 < ‖f‖ ∧
      dot u f = ‖f‖ ^ 2 ∧ dot f w = ‖f‖ ^ 2 ∧ cross u w = ‖f‖ * ‖w - u‖ ∧
      ‖u‖ ^ 2 = ‖f‖ ^ 2 + (μ * ‖w - u‖) ^ 2 ∧ ‖w‖ ^ 2 = ‖f‖ ^ 2 + ((1 - μ) * ‖w - u‖) ^ 2 ∧
      dot u w = ‖f‖ ^ 2 - (μ * ‖w - u‖) * ((1 - μ) * ‖w - u‖) ∧
      ∀ z, 0 ≤ cross (w - u) (z - u) → ‖z‖ ^ 2 ≤ ‖z - f‖ ^ 2 + ‖f‖ ^ 2 := by
  set e := w - u with he
  set L := e.re ^ 2 + e.im ^ 2 with hL
  have hL' : ‖e‖ ^ 2 = L := sq_norm_eq e
  have hcue : cross u e = cross u w := by rw [he, cross_sub_self]
  have hLpos : 0 < L := by
    rcases lt_or_eq_of_le (show 0 ≤ L by positivity) with h | h
    · exact h
    · exfalso
      have h1 : e.re = 0 := by nlinarith
      have h2 : e.im = 0 := by nlinarith
      have : cross u e = 0 := by simp only [cross, h1, h2]; ring
      linarith
  set μ := -dot u e / L with hμ
  have hdue : dot u e = dot u w - ‖u‖ ^ 2 := by
    rw [he, sq_norm_eq]; simp only [dot, Complex.sub_re, Complex.sub_im]; ring
  have hdwe : dot w e = ‖w‖ ^ 2 - dot u w := by
    rw [he, sq_norm_eq]; simp only [dot, Complex.sub_re, Complex.sub_im]; ring
  have hdwe' : dot w e = dot u e + L := by
    rw [hL, he]; simp only [dot, Complex.sub_re, Complex.sub_im]; ring
  have hμ0 : 0 < μ := by rw [hμ]; apply div_pos _ hLpos; nlinarith [sq_nonneg ‖u‖]
  have hμ1 : μ < 1 := by
    rw [hμ, div_lt_one hLpos]; nlinarith [sq_nonneg ‖w‖]
  refine ⟨μ, hμ0, hμ1, u + (μ : ℂ) * e, rfl, ?_⟩
  set f := u + (μ : ℂ) * e with hf
  have fre : f.re = u.re + μ * e.re := by simp [hf]
  have fim : f.im = u.im + μ * e.im := by simp [hf]
  have hfe : dot f e = 0 := by
    simp only [dot, fre, fim]; rw [hμ]; field_simp; simp only [dot, hL]; ring
  have hcfe : cross f e = cross u w := by
    rw [← hcue]; simp only [cross, fre, fim]; ring
  have hlag := lagrange f e
  rw [hfe, hcfe, hL'] at hlag
  have hcross : cross u w = ‖f‖ * ‖e‖ := by
    have h1 : 0 ≤ ‖f‖ * ‖e‖ := by positivity
    have h2 : (cross u w) ^ 2 = (‖f‖ * ‖e‖) ^ 2 := by rw [mul_pow, hL']; linarith
    nlinarith [sq_nonneg (cross u w - ‖f‖ * ‖e‖), sq_nonneg (cross u w + ‖f‖ * ‖e‖)]
  have hfpos : 0 < ‖f‖ := by
    rcases lt_or_eq_of_le (norm_nonneg f) with h | h
    · exact h
    · rw [← h, zero_mul] at hcross; linarith
  have hnf : ‖f‖ ^ 2 = f.re ^ 2 + f.im ^ 2 := sq_norm_eq f
  have hne : ‖e‖ ^ 2 = L := hL'
  have hfe' : f.re * e.re + f.im * e.im = 0 := hfe
  refine ⟨hfpos, ?_, ?_, hcross, ?_, ?_, ?_, ?_⟩
  · rw [hnf]; simp only [dot]
    have hu1 : u.re = f.re - μ * e.re := by linarith
    have hu2 : u.im = f.im - μ * e.im := by linarith
    rw [hu1, hu2]; linear_combination (-μ) * hfe'
  · rw [hnf]; simp only [dot]
    have hw1 : w.re = f.re + (1 - μ) * e.re := by rw [fre, he]; simp; ring
    have hw2 : w.im = f.im + (1 - μ) * e.im := by rw [fim, he]; simp; ring
    rw [hw1, hw2]; linear_combination (1 - μ) * hfe'
  · rw [mul_pow, hne, sq_norm_eq u, hnf]
    have hu1 : u.re = f.re - μ * e.re := by linarith
    have hu2 : u.im = f.im - μ * e.im := by linarith
    rw [hu1, hu2, hL]; linear_combination (-2 * μ) * hfe'
  · rw [mul_pow, hne, sq_norm_eq w, hnf]
    have hw1 : w.re = f.re + (1 - μ) * e.re := by rw [fre, he]; simp; ring
    have hw2 : w.im = f.im + (1 - μ) * e.im := by rw [fim, he]; simp; ring
    rw [hw1, hw2, hL]; linear_combination (2 * (1 - μ)) * hfe'
  · have : (μ * ‖e‖) * ((1 - μ) * ‖e‖) = μ * (1 - μ) * ‖e‖ ^ 2 := by ring
    rw [this, hne, hnf]; simp only [dot]
    have hu1 : u.re = f.re - μ * e.re := by linarith
    have hu2 : u.im = f.im - μ * e.im := by linarith
    have hw1 : w.re = f.re + (1 - μ) * e.re := by rw [fre, he]; simp; ring
    have hw2 : w.im = f.im + (1 - μ) * e.im := by rw [fim, he]; simp; ring
    rw [hu1, hu2, hw1, hw2, hL]; linear_combination (1 - 2 * μ) * hfe'
  · intro z hz
    have hcez : cross e (z - f) = cross e (z - u) := by
      simp only [cross, Complex.sub_re, Complex.sub_im, fre, fim]; ring
    have hid : L * dot f (z - f) = cross e f * cross e (z - f) := by
      rw [hL]; simp only [dot, cross, Complex.sub_re, Complex.sub_im]
      linear_combination (z.re - f.re) * e.re * hfe' + (z.im - f.im) * e.im * hfe'
    have hcef : cross e f = -cross u w := by rw [← hcfe]; simp only [cross]; ring
    have hneg : dot f (z - f) ≤ 0 := by
      have : L * dot f (z - f) ≤ 0 := by
        rw [hid, hcef, hcez, neg_mul, neg_nonpos]; exact mul_nonneg hc.le hz
      by_contra hc'; push Not at hc'; have := mul_pos hLpos hc'; linarith
    rw [sq_norm_eq z, sq_norm_eq (z - f), hnf]
    simp only [dot, Complex.sub_re, Complex.sub_im] at hneg ⊢
    have key : (z.re ^ 2 + z.im ^ 2) - ((z.re - f.re) ^ 2 + (z.im - f.im) ^ 2 + (f.re ^ 2 + f.im ^ 2)) =
        2 * (f.re * (z.re - f.re) + f.im * (z.im - f.im)) := by ring
    linarith

theorem dot_polar (r s α β : ℝ) : dot ((r : ℂ) * cis α) ((s : ℂ) * cis β) = r * s * Real.cos (β - α) := by
  simp only [dot, cis, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Real.cos_sub]
  ring

theorem norm_chord_sq (P P' : ℂ) (t : ℝ) :
    ‖P + (t : ℂ) * (P' - P)‖ ^ 2 = (1 - t) * ‖P‖ ^ 2 + t * ‖P'‖ ^ 2 - t * (1 - t) * ‖P' - P‖ ^ 2 := by
  rw [sq_norm_eq, sq_norm_eq P, sq_norm_eq P', sq_norm_eq (P' - P)]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- The point of a chord at a given angle between its ends. -/
theorem chord_at {r r' α β ψ : ℝ} (hr : 0 < r) (hr' : 0 < r') (hαβ : α < β) (hΔ : β - α < π) (h1 : α ≤ ψ)
    (h2 : ψ ≤ β) : ∃ t ρ : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 < ρ ∧
      (r : ℂ) * cis α + (t : ℂ) * ((r' : ℂ) * cis β - (r : ℂ) * cis α) = (ρ : ℂ) * cis ψ := by
  have hpi := Real.pi_pos
  have sx : 0 ≤ Real.sin (ψ - α) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have sy : 0 ≤ Real.sin (β - ψ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have sΔ : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hΔ
  have hDpos : 0 < r * Real.sin (ψ - α) + r' * Real.sin (β - ψ) := by
    rcases eq_or_lt_of_le h1 with e | e
    · rw [← e]; simp only [sub_self, Real.sin_zero, mul_zero, zero_add]; positivity
    · have : 0 < Real.sin (ψ - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      nlinarith [mul_nonneg hr'.le sy]
  refine ⟨r * Real.sin (ψ - α) / (r * Real.sin (ψ - α) + r' * Real.sin (β - ψ)),
    r * r' * Real.sin (β - α) / (r * Real.sin (ψ - α) + r' * Real.sin (β - ψ)),
    div_nonneg (by positivity) hDpos.le, (div_le_one hDpos).2 (by nlinarith [mul_nonneg hr'.le sy]),
    div_pos (by positivity) hDpos, ?_⟩
  have hD := hDpos.ne'
  apply Complex.ext <;>
  · simp only [cis, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    simp only [Real.sin_sub]
    ring

theorem step_four_final {h S t P : ℝ} (ht : t ^ 2 = 3) (ht0 : 0 < t) (hh : 0 < h) (hS0 : 0 < S) (hS6 : S ≤ 6)
    (hP : 4 * P ≤ S ^ 2) (h4 : 11 * h * S < 4 * t * (P - h ^ 2)) : h ^ 2 < 3 / 4 := by
  by_contra hcon
  push Not at hcon
  have hht : t ≤ 2 * h := by
    by_contra hc'; push Not at hc'
    have := pow_lt_pow_left₀ hc' (by positivity) two_ne_zero
    nlinarith
  have hSle : S ≤ 4 * t * h := by nlinarith [mul_le_mul_of_nonneg_left hht ht0.le]
  have k1 : 4 * t * (P - h ^ 2) ≤ t * S ^ 2 - 4 * t * h ^ 2 := by
    have := mul_le_mul_of_nonneg_left hP ht0.le; linarith
  have k2 : 0 ≤ (4 * t * h - S) * (t * S + h) := mul_nonneg (by linarith) (by positivity)
  have k3 : t * S ^ 2 - 11 * h * S - 4 * t * h ^ 2 = -((4 * t * h - S) * (t * S + h)) := by
    linear_combination (4 * h * S) * ht
  linarith

/-- Step 4's inequality in real form: a side at distance `h` with feet `a`, `c` on either side of the foot,
subtending more than `γ`, with `U + W + l ≤ 6`, has `h < √3/2`. -/
theorem step_four_real {h a c U W t : ℝ} (ht : t ^ 2 = 3) (ht0 : 0 < t) (hh : 0 < h) (ha : 0 < a) (hc : 0 < c)
    (hU0 : 0 ≤ U) (hW0 : 0 ≤ W) (hU : U ^ 2 = h ^ 2 + a ^ 2) (hW : W ^ 2 = h ^ 2 + c ^ 2)
    (hang : 11 * (U * W + (h ^ 2 - a * c)) < 4 * t * (h * (a + c))) (hlen : U + W + (a + c) ≤ 6) :
    h ^ 2 < 3 / 4 := by
  have E1 : (U + a) * (U - a) = h ^ 2 := by linear_combination hU
  have E2 : (W + c) * (W - c) = h ^ 2 := by linear_combination hW
  have I1 : 2 * (U + a) * (W + c) * (U * W + (h ^ 2 - a * c)) = h ^ 2 * ((U + a) + (W + c)) ^ 2 := by
    linear_combination (W + c) ^ 2 * E1 + (U + a) ^ 2 * E2
  have I2 : 2 * (U + a) * (W + c) * (a + c) = ((U + a) + (W + c)) * ((U + a) * (W + c) - h ^ 2) := by
    linear_combination (-(W + c)) * E1 + (-(U + a)) * E2
  have hp : 0 < U + a := by linarith
  have hq : 0 < W + c := by linarith
  have hpq : 0 < 2 * (U + a) * (W + c) := by positivity
  set S := (U + a) + (W + c) with hS
  have hS0 : 0 < S := by linarith
  have h3 : (h * S) * (11 * h * S) < (h * S) * (4 * t * ((U + a) * (W + c) - h ^ 2)) := by
    have := mul_lt_mul_of_pos_left hang hpq
    have e1 : 2 * (U + a) * (W + c) * (11 * (U * W + (h ^ 2 - a * c))) = (h * S) * (11 * h * S) := by
      rw [← mul_assoc, mul_comm _ (11 : ℝ), mul_assoc, I1]; ring
    have e2 : 2 * (U + a) * (W + c) * (4 * t * (h * (a + c))) = (h * S) * (4 * t * ((U + a) * (W + c) - h ^ 2)) := by
      have : 2 * (U + a) * (W + c) * (4 * t * (h * (a + c))) = 4 * t * h * (2 * (U + a) * (W + c) * (a + c)) := by ring
      rw [this, I2]; ring
    rwa [e1, e2] at this
  have h4 := lt_of_mul_lt_mul_left h3 (by positivity)
  have hpq4 : 4 * ((U + a) * (W + c)) ≤ S ^ 2 := by rw [hS]; nlinarith [sq_nonneg ((U + a) - (W + c))]
  exact step_four_final ht ht0 hh hS0 (by rw [hS]; linarith) hpq4 h4

/-- Step 5's inequality in real form: two feet at radii `< √3/2`, unit-or-more marks at the ends, and a chain of
length at most `2` through them make the angle between the feet have cosine `> 1/3`. -/
theorem step_five_real {hA hB dA dB e C t : ℝ} (ht : t ^ 2 = 3) (ht0 : 0 < t) (hA0 : 0 < hA) (hB0 : 0 < hB)
    (hA1 : hA ^ 2 < 3 / 4) (hB1 : hB ^ 2 < 3 / 4) (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) (he : 0 ≤ e)
    (hdA2 : 1 - hA ^ 2 ≤ dA ^ 2) (hdB2 : 1 - hB ^ 2 ≤ dB ^ 2) (he2 : e ^ 2 = hA ^ 2 + hB ^ 2 - 2 * hA * hB * C)
    (hsum : dA + e + dB ≤ 2) : 1 / 3 < C := by
  have hAt : 2 * hA < t := by nlinarith
  have hBt : 2 * hB < t := by nlinarith
  have kA : t - hA < t * dA := by
    by_contra hcon; push Not at hcon
    have : (t * dA) ^ 2 ≤ (t - hA) ^ 2 := pow_le_pow_left₀ (by positivity) hcon 2
    nlinarith
  have kB : t - hB < t * dB := by
    by_contra hcon; push Not at hcon
    have : (t * dB) ^ 2 ≤ (t - hB) ^ 2 := pow_le_pow_left₀ (by positivity) hcon 2
    nlinarith
  have ke : t * e < hA + hB := by nlinarith
  have ke2 : (t * e) ^ 2 < (hA + hB) ^ 2 := pow_lt_pow_left₀ ke (by positivity) two_ne_zero
  have : 3 * e ^ 2 < (hA + hB) ^ 2 := by nlinarith
  have hAB : 0 < hA * hB := mul_pos hA0 hB0
  nlinarith [sq_nonneg (hA - hB)]

/-! ## Steps 2, 4, 5 on a polygon with marks -/

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M)
include hb

theorem contains_vertex (j : ℕ) : Contains b M (b j) := fun i => hb.convex i j

theorem contains_chord (j j' : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Contains b M (b j + (t : ℂ) * (b j' - b j)) := by
  intro i
  rw [orient_affine]
  have := hb.convex i j
  have := hb.convex i j'
  nlinarith

theorem ang_mono {k k' : ℕ} (h : k ≤ k') : ang b k ≤ ang b k' := hb.ang_strictMono.monotone h

theorem ang_zero_le (k : ℕ) : ang b 0 ≤ ang b k := hb.ang_mono (Nat.zero_le k)

theorem cum_mark {idx : ℕ → ℕ} (hm : Marks b M idx) (j : ℕ) : cum b (idx (j + 1)) = cum b (idx j) + 1 := by
  have := hm.unit j
  rw [arcLen_eq_cum b (hm.mono (Nat.lt_succ_self j)).le] at this
  linarith

/-- `perim b M = 6`, from the marks and the period. -/
theorem perim_eq {idx : ℕ → ℕ} (hm : Marks b M idx) : perim b M = 6 := by
  have h6 : cum b (idx 6) = cum b (idx 0) + 6 := by
    have e1 := hb.cum_mark hm 0
    have e2 := hb.cum_mark hm 1
    have e3 := hb.cum_mark hm 2
    have e4 := hb.cum_mark hm 3
    have e5 := hb.cum_mark hm 4
    have e6 := hb.cum_mark hm 5
    simp only [zero_add, Nat.reduceAdd] at e1 e2 e3 e4 e5 e6
    linarith
  have hp := hm.periodic 0
  rw [zero_add] at hp
  rw [hp, hb.cum_add_period] at h6
  linarith

/-- Step 2 on one unit arc between far marks: the boundary stays at radius `≥ √3/2`. -/
theorem unit_arc {idx : ℕ → ℕ} (hm : Marks b M idx) {j : ℕ} (hj : j % 6 ≠ 0) (hj' : (j + 1) % 6 ≠ 0) {ψ : ℝ}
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
    have := hb.half_turn (hb.ang_zero_le (idx j)) (show ang b (idx j) + π ≤ ang b (idx (j + 1)) by linarith)
    rw [hb.bd_ang, hb.bd_ang, hb.arc_ang, hb.arc_ang] at this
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

/-- Step 2: the far arc, from mark `1` to mark `5`, stays at radius `≥ √3/2`. -/
theorem far_arc {idx : ℕ → ℕ} (hm : Marks b M idx) {ψ : ℝ} (h1 : ang b (idx 1) ≤ ψ)
    (h5 : ψ ≤ ang b (idx 5)) : 3 / 4 ≤ ‖bd b ψ‖ ^ 2 := by
  rcases le_total ψ (ang b (idx 2)) with a | a
  · exact hb.unit_arc hm (j := 1) (by decide) (by decide) h1 a
  rcases le_total ψ (ang b (idx 3)) with c | c
  · exact hb.unit_arc hm (j := 2) (by decide) (by decide) a c
  rcases le_total ψ (ang b (idx 4)) with d | d
  · exact hb.unit_arc hm (j := 3) (by decide) (by decide) c d
  · exact hb.unit_arc hm (j := 4) (by decide) (by decide) d h5

/-- Step 4 for the side from vertex `k` to vertex `n` subtending more than `γ`: the foot of the perpendicular from
`0` is the boundary point at an angle within `π/2` of both ends, at radius `< √3/2`, and every point of the polygon
satisfies the right-angle inequality at it. -/
theorem long_side_aux (hP : perim b M = 6) {γ : ℝ} (hγ0 : 0 < γ) (hsin : Real.sin (γ / 2) = 11 / 13)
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
  -- the rest of the boundary sweeps more than `π`: `|u| + |w| + l ≤ 6`
  have hlen : ‖b k‖ + ‖b n‖ + ‖b n - b k‖ ≤ 6 := by
    have h := hb.half_turn (hb.ang_zero_le n)
      (show ang b n + π ≤ ang b (k + M) by rw [hb.ang_add_period]; linarith)
    rw [hb.bd_ang, hb.bd_ang, hb.arc_ang, hb.arc_ang, hb.cum_add_period, hb.periodic, hP] at h
    rw [arcLen_eq_cum b hkn.le] at hsl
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

theorem long_side (hP : perim b M = 6) {γ : ℝ} (hγ0 : 0 < γ) (hsin : Real.sin (γ / 2) = 11 / 13)
    (hcos : Real.cos (γ / 2) = 4 * Real.sqrt 3 / 13) {k : ℕ} (hk : IsCorner b M k) (hg : γ < gap b M k) :
    ∃ ψ, ang b k ≤ ψ ∧ ψ ≤ ang b (nextCorner b M k) ∧ ψ - ang b k < π / 2 ∧
      ang b (nextCorner b M k) - ψ < π / 2 ∧ 0 < ‖bd b ψ‖ ∧ ‖bd b ψ‖ ^ 2 < 3 / 4 ∧
      ∀ z, Contains b M z → ‖z‖ ^ 2 ≤ ‖z - bd b ψ‖ ^ 2 + ‖bd b ψ‖ ^ 2 := by
  obtain ⟨hkn, -⟩ := hb.nextCorner_spec k
  obtain ⟨-, hgπ⟩ := hb.gap_mem hk
  rw [hb.gap_eq] at hgπ hg
  obtain ⟨s, hs0, -, hsd, -⟩ := hb.side_pos hkn.le le_rfl
  exact hb.long_side_aux hP hγ0 hsin hcos hkn hgπ hg (hb.side_arcLen k) (hb.side_on_line hkn.le le_rfl)
    (hb.side_cross_pos k) hs0 hsd

theorem bd_add_nat {ψ : ℝ} (hψ : ang b 0 ≤ ψ) (n : ℕ) : bd b (ψ + n * (2 * π)) = bd b ψ := by
  have hpi := Real.pi_pos
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : ang b 0 ≤ ψ + n * (2 * π) := by
      have : (0 : ℝ) ≤ n * (2 * π) := by positivity
      linarith
    rw [show ψ + ((n + 1 : ℕ) : ℝ) * (2 * π) = (ψ + n * (2 * π)) + 2 * π by push_cast; ring,
      hb.bd_add_period h0, ih]

/-- A boundary point at radius `< √3/2` is, up to whole turns, at an angle strictly between marks `5` and `7`. -/
theorem reduce {idx : ℕ → ℕ} (hm : Marks b M idx) {ψ : ℝ} (hψ : ang b 0 ≤ ψ) (hs : ‖bd b ψ‖ ^ 2 < 3 / 4) :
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
  have := hb.far_arc hm hlo h
  rw [hbd] at this
  linarith

/-- Step 5 for two feet in order on the free arc. -/
theorem feet_core {idx : ℕ → ℕ} (hm : Marks b M idx) {x y : ℝ} (hx5 : ang b (idx 5) < x) (hxy : x ≤ y)
    (hy7 : y < ang b (idx 7)) (hxn : 0 < ‖bd b x‖) (hxs : ‖bd b x‖ ^ 2 < 3 / 4)
    (hxsupp : ∀ z, Contains b M z → ‖z‖ ^ 2 ≤ ‖z - bd b x‖ ^ 2 + ‖bd b x‖ ^ 2) (hyn : 0 < ‖bd b y‖)
    (hys : ‖bd b y‖ ^ 2 < 3 / 4) (hysupp : ∀ z, Contains b M z → ‖z‖ ^ 2 ≤ ‖z - bd b y‖ ^ 2 + ‖bd b y‖ ^ 2) :
    1 / 3 < Real.cos (y - x) := by
  have h50 := hb.ang_zero_le (idx 5)
  have hx0 : ang b 0 ≤ x := by linarith
  have hy0 : ang b 0 ≤ y := by linarith
  have d1 := hb.norm_bd_sub_le h50 hx5.le
  have d2 := hb.norm_bd_sub_le hx0 hxy
  have d3 := hb.norm_bd_sub_le hy0 hy7.le
  rw [hb.bd_ang, hb.arc_ang] at d1 d3
  have e5 := hb.cum_mark hm 5
  have e6 := hb.cum_mark hm 6
  simp only [Nat.reduceAdd] at e5 e6
  have hP5 := hm.far 5 (by decide)
  have hP7 := hm.far 7 (by decide)
  have s1 := hxsupp _ (hb.contains_vertex (idx 5))
  rw [norm_sub_rev] at s1
  have s2 := hysupp _ (hb.contains_vertex (idx 7))
  obtain ⟨-, -, -, hxe⟩ := hb.bd_spec hx0
  obtain ⟨-, -, -, hye⟩ := hb.bd_spec hy0
  have he2 : ‖bd b y - bd b x‖ ^ 2 = ‖bd b x‖ ^ 2 + ‖bd b y‖ ^ 2 - 2 * ‖bd b x‖ * ‖bd b y‖ * Real.cos (y - x) := by
    conv_lhs => rw [hye, hxe]
    rw [norm_sub_polar_sq, show Real.cos (x - y) = Real.cos (y - x) by rw [← Real.cos_neg, neg_sub]]
    ring
  have ht3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hP5' : 1 ≤ ‖b (idx 5)‖ ^ 2 := by nlinarith
  have hP7' : 1 ≤ ‖b (idx 7)‖ ^ 2 := by nlinarith
  exact step_five_real (dA := ‖bd b x - b (idx 5)‖) (dB := ‖b (idx 7) - bd b y‖) ht3 (by positivity) hxn hyn
    hxs hys (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by linarith) (by linarith) he2 (by linarith)

/-- Step 5: two feet at radius `< √3/2` are less than `arccos (1/3)` apart, in cosine form. -/
theorem feet_close {idx : ℕ → ℕ} (hm : Marks b M idx) {ψA ψB : ℝ} (hA0 : ang b 0 ≤ ψA) (hAn : 0 < ‖bd b ψA‖)
    (hAs : ‖bd b ψA‖ ^ 2 < 3 / 4)
    (hAsupp : ∀ z, Contains b M z → ‖z‖ ^ 2 ≤ ‖z - bd b ψA‖ ^ 2 + ‖bd b ψA‖ ^ 2) (hB0 : ang b 0 ≤ ψB)
    (hBn : 0 < ‖bd b ψB‖) (hBs : ‖bd b ψB‖ ^ 2 < 3 / 4)
    (hBsupp : ∀ z, Contains b M z → ‖z‖ ^ 2 ≤ ‖z - bd b ψB‖ ^ 2 + ‖bd b ψB‖ ^ 2) :
    1 / 3 < Real.cos (ψB - ψA) := by
  obtain ⟨x, zx, hx5, hx7, hxe, hbx⟩ := hb.reduce hm hA0 hAs
  obtain ⟨y, zy, hy5, hy7, hye, hby⟩ := hb.reduce hm hB0 hBs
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
theorem long_pair {idx : ℕ → ℕ} (hm : Marks b M idx) {γ : ℝ} (hγ0 : 0 < γ) (hsin : Real.sin (γ / 2) = 11 / 13)
    (hcos : Real.cos (γ / 2) = 4 * Real.sqrt 3 / 13) {i j : ℕ} (hi : IsCorner b M i) (hj : IsCorner b M j)
    (hij : i < j) (hjM : j < M) (hgi : γ < gap b M i) (hgj : γ < gap b M j) :
    π - Real.arccos (1 / 3) < 2 * π - gap b M i - gap b M j := by
  have hP := hb.perim_eq hm
  obtain ⟨ψA, a1, a2, a3, a4, hAn, hAs, hAsupp⟩ := hb.long_side hP hγ0 hsin hcos hi hgi
  obtain ⟨ψB, b1, b2, b3, b4, hBn, hBs, hBsupp⟩ := hb.long_side hP hγ0 hsin hcos hj hgj
  have hni : nextCorner b M i ≤ j := by
    rw [hb.nextCorner_eq]; exact hb.firstCorner_le (by omega) hj
  have hnj : nextCorner b M j ≤ i + M := by
    rw [hb.nextCorner_eq]; exact hb.firstCorner_le (by omega) ((hb.isCorner_add_period i).2 hi)
  have m1 := hb.ang_mono hni
  have m2 := hb.ang_mono hnj
  rw [hb.ang_add_period] at m2
  have hc := hb.feet_close hm (le_trans (hb.ang_zero_le i) a1) hAn hAs hAsupp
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

end ConvexAround

/-- `γ = g*`: `sin (γ/2) = 11/13`, `cos (γ/2) = 4√3/13`. -/
theorem gstar_facts : 0 < 2 * Real.arcsin (11 / 13) ∧ 2 * Real.arcsin (11 / 13) < π ∧
    Real.sin (2 * Real.arcsin (11 / 13) / 2) = 11 / 13 ∧
    Real.cos (2 * Real.arcsin (11 / 13) / 2) = 4 * Real.sqrt 3 / 13 := by
  have h2 : 2 * Real.arcsin (11 / 13) / 2 = Real.arcsin (11 / 13) := by ring
  refine ⟨by have := Real.arcsin_pos.2 (show (0 : ℝ) < 11 / 13 by norm_num); linarith,
    by have := Real.arcsin_lt_pi_div_two.2 (show (11 / 13 : ℝ) < 1 by norm_num); linarith,
    by rw [h2, Real.sin_arcsin (by norm_num) (by norm_num)], ?_⟩
  have h48 : (4 * Real.sqrt 3 / 13) ^ 2 = 48 / 169 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [h2, Real.cos_arcsin, show (1 : ℝ) - (11 / 13) ^ 2 = (4 * Real.sqrt 3 / 13) ^ 2 by rw [h48]; norm_num]
  exact Real.sqrt_sq (by positivity)

open Classical in
/-- **Lemma M** (`0` strictly inside `Q`): with `K = (624 + 192√3)/1521`, every convex polygon around `0`
containing the inverses of `Q`'s corners has perimeter at least `6K`. -/
theorem lemma_M {b c : ℕ → ℂ} {M m : ℕ} {idx : ℕ → ℕ} (hb : ConvexAround b M) (hm : Marks b M idx)
    (hc : ConvexAround c m) (hW : ∀ k, IsCorner b M k → Contains c m (inv (b k))) :
    6 * ((624 + 192 * Real.sqrt 3) / 1521) ≤ perim c m := by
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
    · exact hb.long_pair hm hγ0 hsin hcos hi'.2 hj'.2 h (mem_range.1 hj'.1) hgi hgj
    · have := hb.long_pair hm hγ0 hsin hcos hj'.2 hi'.2 h (mem_range.1 hi'.1) hgj hgi
      linarith
  have hS := sum_sin_half_lower_bound _ (gap b M) _ hγ0 hγπ hsin hcos hg hsum hlong
  have h1 := step_one hb hc hW
  rw [hP] at h1
  have hSS : sinSum b M = ∑ k ∈ (range M).filter (IsCorner b M), Real.sin (gap b M k / 2) := rfl
  rw [hSS] at h1
  have ht3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hL : 0 ≤ (24 + 4 * Real.sqrt 3) / 13 := by positivity
  have hS2 := pow_le_pow_left₀ hL hS 2
  have hLL : ((24 + 4 * Real.sqrt 3) / 13) ^ 2 = (624 + 192 * Real.sqrt 3) / 169 := by
    linear_combination (16 / 169) * ht3
  linarith

end

end IdealPrime
