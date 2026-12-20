import FixedSep.Sweep
import FixedSep.Kite
import FixedSep.ConeLab

/-!
# The discs at the vertices of a net, from the separation (B2's assembly)

From `FlatConeSeparated s` alone, the disc hypotheses that C4c part 2a, C4c part 3c and C4d take: at
every cone point, `hcone` and `hemb` of `cone_disc_of_disc` (B2 parts 2 and 3, through the kite
lemma); at every vertex of degree 6, `hcone` and `hemb` of the lattice-chart disc (B2 parts 1 and 3,
through the sweep), and the `hcone` of C4c part 2b's band chart; and the hub of (U4), a vertex of
degree 6 within flat distance `s/4` of a cone point and at flat distance at least `s/8` from every
cone point, so that a uniformizer with its pole there has the pole outside every cone disc (`hR`).
-/

set_option autoImplicit false

namespace FixedSep.NetDiscs

open FixedSep Net Complex Seam LatChart LatDev ConeChart
open scoped Real ENNReal

variable {N : Net}

/-! ## The cone points -/

/-- **`hcone` about every cone point at `M ≤ s`** (the math desk's probe of 10-29): a vertex other
than a cone point `o` within flat distance `M` of `o` is not a cone point. -/
theorem hconeM_of_flatSep (hP : N.IsPrimeSixNet) {s M : ℝ} (hsep : N.FlatConeSeparated s)
    (hMs : M ≤ s) :
    ∀ o : Fin N.V, N.deg o ≠ 6 → ∀ v : Fin N.V, v ≠ o →
      edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal M → N.deg v = 6 := by
  intro o ho v hvo hlt
  by_contra hv
  have h1 : ENNReal.ofReal s ≤ N.flatEDist (N.vtx o) (N.vtx v) := hsep o v (Ne.symm hvo) ho hv
  have h2 : edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) = N.flatEDist (N.vtx o) (N.vtx v) := rfl
  rw [h2] at hlt
  exact lt_irrefl _ (lt_of_lt_of_le hlt ((ENNReal.ofReal_le_ofReal hMs).trans h1))

/-- **`hret` about every cone point** (the math desk's probe of 10-29): the kite lemma, a cone point
having degree at most 5. -/
theorem hretM_of_hconeM (hP : N.IsPrimeSixNet) {M : ℝ}
    (hconeM : ∀ o : Fin N.V, N.deg o ≠ 6 → ∀ v : Fin N.V, v ≠ o →
      edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal M → N.deg v = 6) :
    ∀ o : Fin N.V, N.deg o ≠ 6 → ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M →
      devQuad N o k a b ≠ o := by
  intro o ho
  have hle : N.deg o ≤ 6 := (deg_le_maxDeg o).trans hP.2.2.2
  exact Kite.hret_of_hcone (isTriSurface_of_isPrimeSixNet hP) (by omega) (hconeM o ho)

/-- **The cone disc at a cone point** (B2 parts 2 and 3): `hcone` and `hemb` of `cone_disc_of_disc`
at every `R ≥ 0` with `2(2R/√3 + 2) ≤ s`. -/
theorem cone_hyps_of_flatSep (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s)
    {o : Fin N.V} (ho : N.deg o ≠ 6) {R : ℝ} (hR0 : 0 ≤ R) (hRs : 2 * (2 * R / √3 + 2) ≤ s) :
    (∀ v : Fin N.V, v ≠ o → edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6) ∧
      Set.InjOn (coneChart N hP.1 o) (Metric.ball 0 (R ^ N.coneExp o)) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have h6 : N.deg o ≤ 6 := (deg_le_maxDeg o).trans hP.2.2.2
  have hS := hconeM_of_flatSep hP hsep le_rfl
  have h3 : (0 : ℝ) < √3 := by positivity
  have h32 : √3 < 2 := DiscBound.sqrt_three_lt_two
  have hRR : R ≤ 2 * R / √3 := by
    rw [le_div_iff₀ h3]
    nlinarith [mul_nonneg hR0 (sub_nonneg.2 h32.le)]
  exact ⟨hconeM_of_flatSep hP hsep (by linarith) o ho,
    ConeLab.injOn_coneChart_of_label h h6 (hS o ho) (hretM_of_hconeM hP hS o ho) hR0 hRs⟩

/-! ## The vertices of degree 6 -/

/-- **`hshort` from the separation** (the math desk's probe of 10-29): at a vertex of degree 6 with
`hcone` at `3r + 5`, no closing vector shorter than `2r + 2`, for `1 ≤ r` and `2r + 2 ≤ s`. -/
theorem hshort_of_flatSep (hP : N.IsPrimeSixNet) {x₀ : Fin N.V} {k₀ : ℕ} (h6 : N.deg x₀ = 6)
    {s r : ℝ} (hsep : N.FlatConeSeparated s) (hr1 : 1 ≤ r) (hrs : 2 * r + 2 ≤ s)
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) <
      ENNReal.ofReal (3 * r + 5) → N.deg v = 6) :
    ∀ t : ℤ × ℤ, t ≠ 0 → ‖latZ t‖ < 2 * r + 2 →
      ¬(devLabel N x₀ k₀ t = x₀ ∧ devLabel N x₀ k₀ (t + ustep 0) = N.lv x₀ k₀) :=
  Sweep.no_short_closing hP h6 hcone (hconeM_of_flatSep hP hsep le_rfl)
    (hretM_of_hconeM hP (hconeM_of_flatSep hP hsep le_rfl)) hr1 le_rfl hrs

/-- **The lattice chart of a cone-free disc embeds** (B2 parts 1 and 3): about a vertex `x₀` of
degree 6 with `hcone` at `R`, the chart is injective on the disc of radius `r`, for `1 ≤ r`,
`3r + 5 ≤ R` and `2r + 2 ≤ s`, in every frame. -/
theorem injOn_latChart_of_flatSep (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s)
    {x₀ : Fin N.V} (h6 : N.deg x₀ = 6) {R r : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6) (hr1 : 1 ≤ r) (hr : 3 * r + 5 ≤ R) (hrs : 2 * r + 2 ≤ s) (k₀ : ℕ) :
    Set.InjOn (latChart hP.1 (devLabel N x₀ k₀)) (Metric.ball 0 r) :=
  Deck.injOn_latChart_of_noClose (isTriSurface_of_isPrimeSixNet hP) h6 hcone hr
    (hshort_of_flatSep hP h6 hsep hr1 hrs fun v hv =>
      hcone v (hv.trans_le (ENNReal.ofReal_le_ofReal hr)))

/-- **`hcone` from the distance to the cone points**: about a vertex `x₀` at flat distance at least
`d` from every cone point, every vertex within flat distance `R ≤ d` has degree 6. This is the
`hcone` of `latChart_band` (C4c part 2b, the band of a long cylinder) and of `disc_latChart_of_disc`
(part 2a) at any `R ≤ d`. -/
theorem hcone_of_le_dist (hP : N.IsPrimeSixNet) {x₀ : Fin N.V} {d R : ℝ}
    (hd : ∀ c : Fin N.V, N.deg c ≠ 6 →
      ENNReal.ofReal d ≤ edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 c)) (hRd : R ≤ d) :
    ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal R → N.deg v = 6 := by
  intro v hv
  by_contra hne
  exact (hd v hne).not_gt (hv.trans_le (ENNReal.ofReal_le_ofReal hRd))

/-- **The bulk disc** (B2 at the vertices of degree 6): a vertex `x₀` at flat distance at least `d`
from every cone point, and `0 < ρ ≤ min ((d − 8 − √3)/3) (s/2 − 2 − √3/3)`. Then `x₀` has degree 6,
and at `R = ρ + 1 + √3/3` it has `hcone` and, in every frame, `hemb`: the disc hypotheses of
`disc_latChart_of_disc`, `abs_chordQ_latChart_le`, `abs_surfQ_le` and `abs_qOut_sub_le` at chart
radius `ρ`. -/
theorem bulk_hyps_of_flatSep (hP : N.IsPrimeSixNet) {s : ℝ} (hsep : N.FlatConeSeparated s)
    {x₀ : Fin N.V} {d : ℝ}
    (hd : ∀ c : Fin N.V, N.deg c ≠ 6 →
      ENNReal.ofReal d ≤ edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 c))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ min ((d - 8 - √3) / 3) (s / 2 - 2 - √3 / 3)) :
    N.deg x₀ = 6 ∧
      (∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) <
        ENNReal.ofReal (ρ + 1 + √3 / 3) → N.deg v = 6) ∧
      ∀ k₀ : ℕ, Set.InjOn (latChart hP.1 (devLabel N x₀ k₀)) (Metric.ball 0 (ρ + 1 + √3 / 3)) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hρ1 := hρ.trans (min_le_left _ _)
  have hρ2 := hρ.trans (min_le_right _ _)
  have hd0 : 0 < d := by linarith
  have hconed := hcone_of_le_dist hP hd le_rfl
  have h6 : N.deg x₀ = 6 := hconed x₀ (by rw [edist_self]; exact ENNReal.ofReal_pos.2 hd0)
  refine ⟨h6, fun v hv => hconed v (hv.trans_le (ENNReal.ofReal_le_ofReal (by linarith))),
    fun k₀ => ?_⟩
  exact injOn_latChart_of_flatSep hP hsep h6 hconed (by linarith) (by linarith) (by linarith) k₀

/-! ## The hub (U4) -/

/-- Along a walk from a vertex where `g < a` to one where `a ≤ g`, if `g` grows by at most `1` along
each edge, some vertex has `a ≤ g < a + 1`. -/
theorem exists_mem_Ico_of_walk {V : Type*} {G : SimpleGraph V} {g : V → ℝ≥0∞} {a : ℝ≥0∞}
    (hg : ∀ x y, G.Adj x y → g y ≤ g x + 1) {u v : V} (p : G.Walk u v) (hu : g u < a)
    (hv : a ≤ g v) : ∃ w, a ≤ g w ∧ g w < a + 1 := by
  induction p with
  | nil => exact absurd (hu.trans_le hv) (lt_irrefl _)
  | @cons x y z hxy q ih =>
    by_cases hy : a ≤ g y
    · exact ⟨y, hy, (hg _ _ hxy).trans_lt (ENNReal.add_lt_add_right ENNReal.one_ne_top hu)⟩
    · exact ih (not_le.1 hy) hv

/-- Adjacent vertices are at flat distance at most `1`. -/
theorem edist_vtxPt_le_one (hP : N.IsPrimeSixNet) {x y : Fin N.V} (hxy : N.graph.Adj x y) :
    edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 y) ≤ 1 := by
  have e := flatEDist_vtx_le_dist hxy.reachable
  rw [SimpleGraph.dist_eq_one_iff_adj.2 hxy, Nat.cast_one] at e
  exact e

/-- A prime 6-net has a cone point other than any given vertex: `∑ (6 − deg) = 12`. -/
theorem exists_cone_vertex_ne (hP : N.IsPrimeSixNet) (o : Fin N.V) :
    ∃ o' : Fin N.V, o' ≠ o ∧ N.deg o' ≠ 6 := by
  have hE : N.eulerB = true := by
    have h := hP.2.1
    simp only [Net.SphereLike, Net.sphereLikeB, Bool.and_eq_true] at h
    exact h.2
  by_contra hno
  push Not at hno
  have hs := sum_six_sub_deg hP.1 hE
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o),
    Finset.sum_eq_zero fun v hv => by rw [hno v (Finset.ne_of_mem_erase hv)]; simp] at hs
  have : (0 : ℤ) ≤ N.deg o := Nat.cast_nonneg _
  omega

/-- **The hub (U4)**: for `s ≥ 16`, a vertex `h₀` within flat distance `s/4` of a cone point `o₁`
and at flat distance at least `s/8` from every cone point; it has degree 6. Walking along the net
from `o₁` to another cone point, at least `s` away, the first vertex at flat distance at least
`3s/16` from `o₁` is within `3s/16 + 1` of it. -/
theorem exists_hub (hP : N.IsPrimeSixNet) {s : ℝ} (hs : 16 ≤ s) (hsep : N.FlatConeSeparated s) :
    ∃ o₁ h₀ : Fin N.V, N.deg o₁ ≠ 6 ∧ N.deg h₀ = 6 ∧
      edist (N.vtxPt hP.1 o₁) (N.vtxPt hP.1 h₀) ≤ ENNReal.ofReal (s / 4) ∧
      ∀ c : Fin N.V, N.deg c ≠ 6 →
        ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀) := by
  obtain ⟨o₁, ho₁⟩ := DiscBound.exists_cone_vertex hP
  obtain ⟨o₂, ho₂1, ho₂⟩ := exists_cone_vertex_ne hP o₁
  have hC : N.connectedB = true := by
    have h := hP.2.1
    simp only [Net.SphereLike, Net.sphereLikeB, Bool.and_eq_true] at h
    exact h.1.1
  obtain ⟨p⟩ := reachable_of_connectedB hC o₁ o₂
  let g : Fin N.V → ℝ≥0∞ := fun v => edist (N.vtxPt hP.1 o₁) (N.vtxPt hP.1 v)
  have hg : ∀ x y, N.graph.Adj x y → g y ≤ g x + 1 := fun x y hxy =>
    (edist_triangle (N.vtxPt hP.1 o₁) (N.vtxPt hP.1 x) (N.vtxPt hP.1 y)).trans
      (add_le_add le_rfl (edist_vtxPt_le_one hP hxy))
  have hu : g o₁ < ENNReal.ofReal (3 * s / 16) := by
    simp only [g, edist_self]
    exact ENNReal.ofReal_pos.2 (by linarith)
  have hv : ENNReal.ofReal (3 * s / 16) ≤ g o₂ :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans (hsep o₁ o₂ (Ne.symm ho₂1) ho₁ ho₂)
  obtain ⟨h₀, hlo, hhi⟩ := exists_mem_Ico_of_walk hg p hu hv
  have e1 : ENNReal.ofReal (3 * s / 16) + 1 = ENNReal.ofReal (3 * s / 16 + 1) := by
    rw [ENNReal.ofReal_add (by linarith) zero_le_one, ENNReal.ofReal_one]
  rw [e1] at hhi
  have hfar : ∀ c : Fin N.V, N.deg c ≠ 6 →
      ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀) := by
    intro c hc
    by_cases hco : c = o₁
    · subst hco
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hlo
    · by_contra hlt
      push Not at hlt
      rw [edist_comm] at hlt
      have t1 : ENNReal.ofReal s ≤ g c := hsep o₁ c (Ne.symm hco) ho₁ hc
      have t2 : g c ≤ g h₀ + edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 c) := edist_triangle _ _ _
      have t3 : ENNReal.ofReal s ≤ ENNReal.ofReal (3 * s / 16 + 1) + ENNReal.ofReal (s / 8) :=
        t1.trans (t2.trans (add_le_add hhi.le hlt.le))
      rw [← ENNReal.ofReal_add (by linarith) (by linarith),
        ENNReal.ofReal_le_ofReal_iff (by linarith)] at t3
      linarith
  refine ⟨o₁, h₀, ho₁, ?_, hhi.le.trans (ENNReal.ofReal_le_ofReal (by linarith)), hfar⟩
  by_contra h6
  have h0 := hfar h₀ h6
  rw [edist_self, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h0
  linarith

/-! ## B2's discs -/

/-- **B2's discs at the proof's radii** (`s ≥ 328050`, `K = s/50`), about a hub `h₀`: a vertex at
flat distance at least `s/8` from every cone point (`exists_hub`). It has degree 6, `hcone` and,
in every frame, `hemb` at `2K` (`hub_bounds_of_disc`, `hub_latChart_of_disc`); and every cone
point `o` has `hcone`, `hemb` and `hR` at `R = 2K − 162 + 1 + √3/3` (`cone_disc_of_disc` at
`ρ = 2K − 162`, `mobius_matching`'s radius): the pole `h₀` lies at flat distance at least `R`
from `o`. -/
theorem net_discs (hP : N.IsPrimeSixNet) {s : ℝ} (hs : 328050 ≤ s) (hsep : N.FlatConeSeparated s)
    {h₀ : Fin N.V}
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 →
      ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀)) :
    N.deg h₀ = 6 ∧
      (∀ v : Fin N.V, edist (N.vtxPt hP.1 h₀) (N.vtxPt hP.1 v) <
        ENNReal.ofReal (2 * (s / 50)) → N.deg v = 6) ∧
      (∀ k₀ : ℕ, Set.InjOn (latChart hP.1 (devLabel N h₀ k₀)) (Metric.ball 0 (2 * (s / 50)))) ∧
      ∀ o : Fin N.V, N.deg o ≠ 6 →
        (∀ v : Fin N.V, v ≠ o → edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) <
          ENNReal.ofReal (2 * (s / 50) - 162 + 1 + √3 / 3) → N.deg v = 6) ∧
        Set.InjOn (coneChart N hP.1 o)
          (Metric.ball 0 ((2 * (s / 50) - 162 + 1 + √3 / 3) ^ N.coneExp o)) ∧
        ENNReal.ofReal (2 * (s / 50) - 162 + 1 + √3 / 3) ≤
          edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 h₀) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h31 : (1 : ℝ) ≤ √3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have h32 : √3 < 2 := DiscBound.sqrt_three_lt_two
  obtain ⟨h6, hconeh, hembh⟩ := bulk_hyps_of_flatSep hP hsep (x₀ := h₀) (d := s / 8)
    (fun c hc => by rw [edist_comm]; exact hfar c hc) (ρ := 2 * (s / 50) - 1 - √3 / 3)
    (by linarith) (le_min (by linarith) (by linarith))
  have e : 2 * (s / 50) - 1 - √3 / 3 + 1 + √3 / 3 = 2 * (s / 50) := by ring
  rw [e] at hconeh hembh
  refine ⟨h6, hconeh, hembh, fun o ho => ?_⟩
  have hR0 : 0 ≤ 2 * (s / 50) - 162 + 1 + √3 / 3 := by linarith
  have hdiv : 2 * (2 * (s / 50) - 162 + 1 + √3 / 3) / √3 ≤ 2 * (2 * (s / 50) - 162 + 1 + √3 / 3) :=
    div_le_self (by linarith) h31
  obtain ⟨hc, he⟩ := cone_hyps_of_flatSep hP hsep ho hR0 (by linarith)
  exact ⟨hc, he, (ENNReal.ofReal_le_ofReal (by linarith)).trans (hfar o ho)⟩

end FixedSep.NetDiscs
