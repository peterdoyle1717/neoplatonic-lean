import FixedSep.Cocycle
import FixedSep.Harmonic

/-!
# The harmonic conjugate (blueprint node C0.5)

G1 spec `notes/g1-specs/2026-10-18-fixedsep-conjugate.md` (APPROVE WITH FIXES; the fixes in its §7). A function
harmonic off the vertex `v`, with singular part `Re (μ/ζ)` in the chart at `v` (the conclusion of C0.4's
`exists_dipole`), is the real part of a function holomorphic off `v` in every chart, with singular part `μ/ζ`.

* The lens: the half-lens `halfLens`, the points of the closed upper half-plane within `√3/2` of `0` and of `1`, lies
  in the standard face (`halfLens_subset_stdTri`); the overlap of the charts at the two ends of an edge is the
  half-lens developed into each of the two faces at the edge (`inter_source_eq`), and any two vertex charts overlap
  in a preconnected set (`isPreconnected_inter_source`). A vertex lies in no other vertex chart
  (`vtxPt_not_mem_source`).
* The gluing: two chart functions holomorphic off `v`, with equal real parts on an overlap, differ there by an
  imaginary constant (`exists_const_of_re_eq`); these constants sum to `0` around each face, so by `exists_potential`
  imaginary constants correct the chart functions to agree on every overlap (`exists_glue_consts`), and the corrected
  functions are one function `Z` (`exists_glued`; `Z x` is read in the chart that `nearVtx` picks, and every other
  chart containing `x` gives the same value).
* `exists_conjugate`: local conjugates in all the vertex charts, from Mathlib's
  `HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq` on the chart discs (C0.2's `harmonicAtPt_iff` makes `U` harmonic
  there), `μ/ζ + H` in the chart at `v` with `H` analytic, glued.
-/

section Lens

/-! ## C0.5b: two neighbouring vertex charts meet in a preconnected lens; the centre of a face lies in the charts at its three corners -/

set_option autoImplicit false

open scoped ENNReal Real

namespace FixedSep

open Net

variable {N : Net}

/-! ## The half-lens -/

/-- The half-lens: the points of the closed upper half-plane within `√3/2` of `0` and of `1`. -/
def halfLens : Set ℂ := {z | 0 ≤ z.im} ∩ Metric.ball 0 (√3 / 2) ∩ Metric.ball 1 (√3 / 2)

theorem convex_halfLens : Convex ℝ halfLens :=
  ((convex_halfSpace_im_ge 0).inter (convex_ball _ _)).inter (convex_ball _ _)

theorem norm_lt_iff_sq {z : ℂ} {r : ℝ} (hr : 0 < r) : ‖z‖ < r ↔ z.re ^ 2 + z.im ^ 2 < r ^ 2 := by
  rw [← sq_lt_sq₀ (norm_nonneg z) hr.le, Complex.sq_norm, Complex.normSq_apply]
  ring_nf

theorem sq_sqrt3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- A point within `√3/2` of `1` lies on the side `im ≤ √3 re` of the line through `0` and
`e^{iπ/3}` (whose distance from `1` is `√3/2`). -/
theorem le_of_sq_lt {x y : ℝ} (h : (x - 1) ^ 2 + y ^ 2 < 3 / 4) : y ≤ √3 * x := by
  by_contra hc
  push Not at hc
  have hs := sq_sqrt3
  have hs0 : 0 < √3 := by positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (√3 * (1 - x) + y) / 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((1 - x) - √3 * y) / 2 := ⟨_, rfl⟩
  have key : (x - 1) ^ 2 + y ^ 2 = A ^ 2 + B ^ 2 := by
    rw [hA, hB]
    linear_combination (-((1 - x) ^ 2 + y ^ 2) / 4) * hs
  have hA' : √3 / 2 < A := by rw [hA]; linarith
  nlinarith [sq_nonneg B, sq_nonneg (A - √3 / 2), mul_pos hs0 (sub_pos.2 hA')]

theorem halfLens_subset_stdTri : halfLens ⊆ stdTri := by
  rintro z ⟨⟨him, h0⟩, h1⟩
  have hr : (0 : ℝ) < √3 / 2 := by positivity
  have hr2 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, sq_sqrt3]; norm_num
  rw [mem_ball_zero_iff, norm_lt_iff_sq hr, hr2] at h0
  rw [mem_ball_iff_norm, norm_lt_iff_sq hr, hr2, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero] at h1
  refine mem_stdTri_iff.2 ⟨him, le_of_sq_lt h1, le_of_sq_lt (x := 1 - z.re) ?_⟩
  nlinarith

theorem half_mem_halfLens : (1 / 2 : ℂ) ∈ halfLens := by
  have hr : (0 : ℝ) < √3 / 2 := by positivity
  have hr2 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, sq_sqrt3]; norm_num
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show (0 : ℝ) ≤ (1 / 2 : ℂ).im
    norm_num
  · rw [mem_ball_zero_iff, norm_lt_iff_sq hr, hr2]
    norm_num
  · rw [mem_ball_iff_norm, norm_lt_iff_sq hr, hr2]
    norm_num

/-! ## Developed faces -/

/-- The vertex triple `f` spans a face of the surface (in any order). -/
def IsFaceTri (N : Net) (f : Fin N.V × Fin N.V × Fin N.V) : Prop :=
  ∃ g ∈ N.faces, N.faceSet f = N.faceSet g

theorem faceMap_mem_surface {f : Fin N.V × Fin N.V × Fin N.V} (hf : IsFaceTri N f) {z : ℂ}
    (hz : z ∈ stdTri) : N.faceMap f z ∈ N.surface := by
  obtain ⟨g, hg, he⟩ := hf
  exact Set.mem_iUnion₂.2 ⟨g, hg, he ▸ faceMap_mem_faceSet f hz⟩

/-- The face map of a face triple, from the standard triangle into `FlatPt`. -/
noncomputable def devMap {f : Fin N.V × Fin N.V × Fin N.V} (hf : IsFaceTri N f) (z : stdTri) :
    N.FlatPt :=
  ⟨N.faceMap f z, faceMap_mem_surface hf z.2⟩

theorem edist_devMap {f : Fin N.V × Fin N.V × Fin N.V} (hf : IsFaceTri N f) (z w : stdTri) :
    edist (devMap hf z) (devMap hf w) = edist (N.faceMap f z) (N.faceMap f w) := by
  have hc : N.CoFacial (N.faceMap f z) (N.faceMap f w) := by
    obtain ⟨g, hg, he⟩ := hf
    exact ⟨g, hg, he ▸ faceMap_mem_faceSet f z.2, he ▸ faceMap_mem_faceSet f w.2⟩
  rw [FlatPt.edist_def]
  exact flatEDist_eq_edist hc

theorem continuous_devMap {f : Fin N.V × Fin N.V × Fin N.V} (hf : IsFaceTri N f) :
    Continuous (devMap hf) :=
  continuous_of_edist_le ((continuous_faceMap f).comp continuous_subtype_val)
    fun z w => (edist_devMap hf z w).le

theorem zero_mem_stdTri : (0 : ℂ) ∈ stdTri := subset_convexHull ℝ _ (by simp)
theorem one_mem_stdTri : (1 : ℂ) ∈ stdTri := subset_convexHull ℝ _ (by simp)
theorem apex_mem_stdTri : (⟨1 / 2, √3 / 2⟩ : ℂ) ∈ stdTri := subset_convexHull ℝ _ (by simp)

section Corners

variable (hN : N.ClosedOriented) {f : Fin N.V × Fin N.V × Fin N.V} (hf : IsFaceTri N f)
  (h₁ : f.1 ≠ f.2.1) (h₂ : f.2.1 ≠ f.2.2) (h₃ : f.2.2 ≠ f.1)
include h₁ h₂ h₃

theorem edist_vtxPt_devMap_fst (z : stdTri) :
    edist (N.vtxPt hN f.1) (devMap hf z) = ENNReal.ofReal ‖(z : ℂ)‖ := by
  have e : N.vtxPt hN f.1 = devMap hf ⟨0, zero_mem_stdTri⟩ := FlatPt.ext (faceMap_zero f).symm
  rw [e, edist_devMap, (faceMap_isometry h₁ h₂ h₃).edist_eq, edist_dist, dist_zero_left]

theorem edist_vtxPt_devMap_snd (z : stdTri) :
    edist (N.vtxPt hN f.2.1) (devMap hf z) = ENNReal.ofReal ‖(z : ℂ) - 1‖ := by
  have e : N.vtxPt hN f.2.1 = devMap hf ⟨1, one_mem_stdTri⟩ := FlatPt.ext (faceMap_one f).symm
  rw [e, edist_devMap, (faceMap_isometry h₁ h₂ h₃).edist_eq, edist_dist, dist_comm,
    dist_eq_norm]

theorem edist_vtxPt_devMap_thd (z : stdTri) :
    edist (N.vtxPt hN f.2.2) (devMap hf z) = ENNReal.ofReal ‖(z : ℂ) - ⟨1 / 2, √3 / 2⟩‖ := by
  have e : N.vtxPt hN f.2.2 = devMap hf ⟨_, apex_mem_stdTri⟩ := FlatPt.ext (faceMap_apex f).symm
  rw [e, edist_devMap, (faceMap_isometry h₁ h₂ h₃).edist_eq, edist_dist, dist_comm,
    dist_eq_norm]

end Corners

theorem ofReal_lt_iff {a : ℝ} : ENNReal.ofReal a < ENNReal.ofReal (√3 / 2) ↔ a < √3 / 2 :=
  ENNReal.ofReal_lt_ofReal_iff (by positivity)

/-! ## The overlap of two neighbouring charts -/

theorem faceSet_swap (a b c : Fin N.V) : N.faceSet (a, b, c) = N.faceSet (a, c, b) := by
  have hv : verts (N := N) (a, b, c) = verts (a, c, b) := by
    ext j
    simp only [verts, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [faceSet_eq, faceSet_eq, hv]

theorem isFaceTri_starFace (h : N.IsTriSurface) (w : Fin N.V) (k : ℕ) :
    IsFaceTri N (N.starFace w k) :=
  verts_starFace h.1 (h.2.1 w) k

/-- The face `(w, w_{m+1}, w_m)`: the face `w w_m w_{m+1}` read with `w_{m+1}` second. -/
theorem isFaceTri_swap (h : N.IsTriSurface) (w : Fin N.V) (m : ℕ) :
    IsFaceTri N (w, N.lv w (m + 1), N.lv w m) := by
  obtain ⟨g, hg, he⟩ := verts_starFace h.1 (h.2.1 w) m
  exact ⟨g, hg, (faceSet_swap _ _ _).trans he⟩

/-- **The overlap of the charts at `w` and at its link vertex `w_{m+1}`**: the half-lens
developed into each of the two faces at the edge. -/
theorem inter_source_eq (h : N.IsTriSurface) {w : Fin N.V} {m : ℕ} (hm : m < N.deg w) :
    (N.vertexChart h w).source ∩ (N.vertexChart h (N.lv w (m + 1))).source =
      devMap (isFaceTri_starFace h w (m + 1)) '' (Subtype.val ⁻¹' halfLens) ∪
        devMap (isFaceTri_swap h w m) '' (Subtype.val ⁻¹' halfLens) := by
  have hN := h.1
  have hL := h.2.1 w
  obtain ⟨a1, a2, a3⟩ := lv_ne hN hL (m + 1)
  obtain ⟨b1, b2, b3⟩ := lv_ne hN hL m
  -- `f₁ = (w, w_{m+1}, w_{m+2})`, `f₂ = (w, w_{m+1}, w_m)`
  have c1 : w ≠ N.lv w (m + 1) := a1
  have c2 : N.lv w (m + 1) ≠ N.lv w m := b2.symm
  have c3 : N.lv w m ≠ w := b1.symm
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hx'⟩
    rcases mem_rhombus h hm rfl hx hx' with h0 | h0
    · right
      have h0' : x.pt ∈ N.faceSet (w, N.lv w (m + 1), N.lv w m) := by
        rw [faceSet_swap]; exact h0
      rw [← faceMap_image_stdTri] at h0'
      obtain ⟨z, hz, hzx⟩ := h0'
      have hxz : devMap (isFaceTri_swap h w m) ⟨z, hz⟩ = x := FlatPt.ext hzx
      refine ⟨⟨z, hz⟩, ?_, hxz⟩
      rw [← hxz, mem_vertexChart_source] at hx hx'
      have e1 := edist_vtxPt_devMap_fst hN (isFaceTri_swap h w m) c1 c2 c3 ⟨z, hz⟩
      have e2 := edist_vtxPt_devMap_snd hN (isFaceTri_swap h w m) c1 c2 c3 ⟨z, hz⟩
      exact ⟨⟨(mem_stdTri_iff.1 hz).1, mem_ball_zero_iff.2 (ofReal_lt_iff.1 (e1 ▸ hx))⟩,
        mem_ball_iff_norm.2 (ofReal_lt_iff.1 (e2 ▸ hx'))⟩
    · left
      rw [← faceMap_image_stdTri] at h0
      obtain ⟨z, hz, hzx⟩ := h0
      have hxz : devMap (isFaceTri_starFace h w (m + 1)) ⟨z, hz⟩ = x := FlatPt.ext hzx
      refine ⟨⟨z, hz⟩, ?_, hxz⟩
      rw [← hxz, mem_vertexChart_source] at hx hx'
      have e1 := edist_vtxPt_devMap_fst hN (isFaceTri_starFace h w (m + 1)) a1 a2 a3 ⟨z, hz⟩
      have e2 := edist_vtxPt_devMap_snd hN (isFaceTri_starFace h w (m + 1)) a1 a2 a3 ⟨z, hz⟩
      exact ⟨⟨(mem_stdTri_iff.1 hz).1, mem_ball_zero_iff.2 (ofReal_lt_iff.1 (e1 ▸ hx))⟩,
        mem_ball_iff_norm.2 (ofReal_lt_iff.1 (e2 ▸ hx'))⟩
  · rintro x (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · have e1 := edist_vtxPt_devMap_fst hN (isFaceTri_starFace h w (m + 1)) a1 a2 a3 z
      have e2 := edist_vtxPt_devMap_snd hN (isFaceTri_starFace h w (m + 1)) a1 a2 a3 z
      refine ⟨mem_vertexChart_source.2 ?_, mem_vertexChart_source.2 ?_⟩
      · exact e1.trans_lt (ofReal_lt_iff.2 (mem_ball_zero_iff.1 hz.1.2))
      · exact e2.trans_lt (ofReal_lt_iff.2 (mem_ball_iff_norm.1 hz.2))
    · have e1 := edist_vtxPt_devMap_fst hN (isFaceTri_swap h w m) c1 c2 c3 z
      have e2 := edist_vtxPt_devMap_snd hN (isFaceTri_swap h w m) c1 c2 c3 z
      refine ⟨mem_vertexChart_source.2 ?_, mem_vertexChart_source.2 ?_⟩
      · rw [e1]; exact ofReal_lt_iff.2 (mem_ball_zero_iff.1 hz.1.2)
      · rw [e2]; exact ofReal_lt_iff.2 (mem_ball_iff_norm.1 hz.2)

theorem isPreconnected_preimage_halfLens :
    IsPreconnected (Subtype.val ⁻¹' halfLens : Set stdTri) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    Set.inter_eq_right.2 halfLens_subset_stdTri]
  exact convex_halfLens.isPreconnected

/-- **Two vertex charts overlap in a preconnected set.** -/
theorem isPreconnected_inter_source (h : N.IsTriSurface) {w w' : Fin N.V} (hne : w ≠ w') :
    IsPreconnected ((N.vertexChart h w).source ∩ (N.vertexChart h w').source) := by
  rcases Set.eq_empty_or_nonempty ((N.vertexChart h w).source ∩ (N.vertexChart h w').source)
    with he | ⟨x, hx, hx'⟩
  · rw [he]; exact isPreconnected_empty
  obtain ⟨m, hm, hmw, -⟩ := adj_of_mem_source h hne hx hx'
  subst hmw
  rw [inter_source_eq h hm]
  have hhalf : (1 / 2 : ℂ) ∈ stdTri := halfLens_subset_stdTri half_mem_halfLens
  have him : (1 / 2 : ℂ).im = 0 := by norm_num
  have heq : devMap (isFaceTri_swap h w m) ⟨1 / 2, hhalf⟩ =
      devMap (isFaceTri_starFace h w (m + 1)) ⟨1 / 2, hhalf⟩ := by
    apply FlatPt.ext
    simp only [devMap, Net.faceMap, Net.starFace, him, mul_zero, zero_div, zero_smul, add_zero,
      sub_zero]
  exact IsPreconnected.union _ ⟨⟨1 / 2, hhalf⟩, half_mem_halfLens, rfl⟩
    ⟨⟨1 / 2, hhalf⟩, half_mem_halfLens, heq⟩
    (isPreconnected_preimage_halfLens.image _ (continuous_devMap _).continuousOn)
    (isPreconnected_preimage_halfLens.image _ (continuous_devMap _).continuousOn)

/-! ## Face centres and the vertex -/

theorem centre_mem_stdTri : (⟨1 / 2, √3 / 6⟩ : ℂ) ∈ stdTri := by
  have h3 : 0 < √3 := by positivity
  refine mem_stdTri_iff.2 ⟨by positivity, ?_, ?_⟩ <;> simp only <;> linarith

/-- **The centre of a face lies in the charts at its three corners** (`1/√3 < √3/2`). -/
theorem centre_mem_source (h : N.IsTriSurface) {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : f ∈ N.faces) :
    devMap (f := f) ⟨f, hf, rfl⟩ ⟨_, centre_mem_stdTri⟩ ∈ (N.vertexChart h f.1).source ∧
      devMap (f := f) ⟨f, hf, rfl⟩ ⟨_, centre_mem_stdTri⟩ ∈ (N.vertexChart h f.2.1).source ∧
      devMap (f := f) ⟨f, hf, rfl⟩ ⟨_, centre_mem_stdTri⟩ ∈ (N.vertexChart h f.2.2).source := by
  obtain ⟨h₁, h₂, h₃⟩ := (closedOriented_parts h.1).2.2 f hf
  have hr : (0 : ℝ) < √3 / 2 := by positivity
  have hr2 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, sq_sqrt3]; norm_num
  have hs := sq_sqrt3
  refine ⟨?_, ?_, ?_⟩ <;> rw [mem_vertexChart_source]
  · rw [edist_vtxPt_devMap_fst h.1 _ h₁ h₂ h₃, ofReal_lt_iff, norm_lt_iff_sq hr, hr2]
    simp only
    nlinarith
  · rw [edist_vtxPt_devMap_snd h.1 _ h₁ h₂ h₃, ofReal_lt_iff, norm_lt_iff_sq hr, hr2]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith
  · rw [edist_vtxPt_devMap_thd h.1 _ h₁ h₂ h₃, ofReal_lt_iff, norm_lt_iff_sq hr, hr2]
    simp only [Complex.sub_re, Complex.sub_im]
    nlinarith

/-- A vertex lies in no other vertex chart. -/
theorem vtxPt_not_mem_source (h : N.IsTriSurface) {u v : Fin N.V} (huv : u ≠ v) :
    N.vtxPt h.1 v ∉ (N.vertexChart h u).source := by
  rw [mem_vertexChart_source, not_lt]
  refine le_trans ?_ (one_le_flatEDist_vtx huv)
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : √3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end FixedSep

end Lens

section Gluing

/-! ## C0.5c: chart functions with equal real parts on the overlaps glue, after adding imaginary constants, to one function -/

set_option autoImplicit false

open scoped ENNReal Real
open Complex

namespace FixedSep

open Net

variable {N : Net}

/-- The vertex `v` lies in no overlap of two different charts. -/
theorem vtxPt_not_mem_inter (h : N.IsTriSurface) {v w w' : Fin N.V} (hne : w ≠ w') :
    N.vtxPt h.1 v ∉ (N.vertexChart h w).source ∩ (N.vertexChart h w').source := by
  rintro ⟨hw, hw'⟩
  rcases eq_or_ne w v with rfl | hwv
  · exact vtxPt_not_mem_source h hne.symm hw'
  · exact vtxPt_not_mem_source h hwv hw

section Glue

variable (h : N.IsTriSurface) {v : Fin N.V} {Φ : Fin N.V → ℂ → ℂ}
  (hΦ : ∀ w, ∀ x ∈ (N.vertexChart h w).source, x ≠ N.vtxPt h.1 v →
    AnalyticAt ℂ (Φ w) (N.vertexChart h w x))
  (hre : ∀ w w', ∀ x ∈ (N.vertexChart h w).source ∩ (N.vertexChart h w').source,
    x ≠ N.vtxPt h.1 v → (Φ w (N.vertexChart h w x)).re = (Φ w' (N.vertexChart h w' x)).re)
include hΦ hre

/-- **Overlap constants.** Two chart functions, holomorphic off the vertex `v` and with equal real
parts on the overlap, differ there by an imaginary constant. -/
theorem exists_const_of_re_eq (w w' : Fin N.V) :
    ∃ C : ℝ, ∀ x ∈ (N.vertexChart h w).source ∩ (N.vertexChart h w').source,
      Φ w (N.vertexChart h w x) - Φ w' (N.vertexChart h w' x) = C * I := by
  rcases eq_or_ne w w' with rfl | hne
  · exact ⟨0, fun x _ => by simp⟩
  set e := N.vertexChart h w with he
  set e' := N.vertexChart h w' with he'
  set O := e.source ∩ e'.source with hO
  rcases Set.eq_empty_or_nonempty O with hE | hne'
  · refine ⟨0, fun x hx => ?_⟩
    rw [hE] at hx
    simp at hx
  have hp : ∀ x ∈ O, x ≠ N.vtxPt h.1 v := fun x hx hx' =>
    vtxPt_not_mem_inter h hne (hx' ▸ hx)
  set g : ℂ → ℂ := fun ζ => Φ w ζ - Φ w' (e' (e.symm ζ)) with hg
  have hOopen : IsOpen O := e.open_source.inter e'.open_source
  have himg_open : IsOpen (e '' O) :=
    e.isOpen_image_of_subset_source hOopen Set.inter_subset_left
  have himg_conn : IsConnected (e '' O) :=
    ⟨hne'.image _, (isPreconnected_inter_source h hne).image _
      (e.continuousOn.mono Set.inter_subset_left)⟩
  have hgx : ∀ x ∈ O, g (e x) = Φ w (e x) - Φ w' (e' x) := by
    intro x hx
    simp only [hg, e.left_inv hx.1]
  have han : AnalyticOnNhd ℂ g (e '' O) := by
    rintro _ ⟨x, hx, rfl⟩
    have hT : AnalyticAt ℂ (fun ζ => e' (e.symm ζ)) (e x) := by
      have hd := transition_differentiableOn h w w'
      have hsrc : e x ∈ (e.symm.trans e').source := by
        rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
        exact ⟨e.map_source hx.1, by rw [Set.mem_preimage, e.left_inv hx.1]; exact hx.2⟩
      exact (hd.analyticOnNhd (OpenPartialHomeomorph.open_source _)) _ hsrc
    have h2 : AnalyticAt ℂ (Φ w') ((fun ζ => e' (e.symm ζ)) (e x)) := by
      simp only [e.left_inv hx.1]
      exact hΦ w' x hx.2 (hp x hx)
    exact (hΦ w x hx.1 (hp x hx)).sub
      (AnalyticAt.comp (g := Φ w') (f := fun ζ => e' (e.symm ζ)) h2 hT)
  have hre0 : ∀ ζ ∈ e '' O, (g ζ).re = 0 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hgx x hx, Complex.sub_re, hre w w' x hx (hp x hx), sub_self]
  obtain ⟨C, hC⟩ := han.eq_re_add_const_mul_I_of_re_eq_const hre0 himg_open himg_conn
  refine ⟨C, fun x hx => ?_⟩
  rw [← hgx x hx, hC _ (Set.mem_image_of_mem _ hx)]
  simp

omit hΦ hre in
theorem im_sub_eq {A B : ℂ} {c : ℝ} (e : A - B = c * I) : A.im - B.im = c := by
  have := congrArg Complex.im e
  simpa using this

/-- **Gluing.** Corrected by imaginary constants, the chart functions agree on all overlaps. -/
theorem exists_glue_consts (hC : N.connectedB = true) (hE : N.eulerB = true) :
    ∃ a : Fin N.V → ℝ, ∀ w w', ∀ x ∈ (N.vertexChart h w).source ∩ (N.vertexChart h w').source,
      Φ w (N.vertexChart h w x) + a w * I = Φ w' (N.vertexChart h w' x) + a w' * I := by
  have hN := h.1
  choose c hc using exists_const_of_re_eq h hΦ hre
  have hcyc : ∀ f ∈ N.faces, c f.1 f.2.1 + c f.2.1 f.2.2 + c f.2.2 f.1 = 0 := by
    intro f hf
    obtain ⟨hq1, hq2, hq3⟩ := centre_mem_source h hf
    have e1 := im_sub_eq (hc f.1 f.2.1 _ ⟨hq1, hq2⟩)
    have e2 := im_sub_eq (hc f.2.1 f.2.2 _ ⟨hq2, hq3⟩)
    have e3 := im_sub_eq (hc f.2.2 f.1 _ ⟨hq3, hq1⟩)
    linarith
  have hanti : ∀ x y, (x, y) ∈ N.dedges → c y x = -c x y := by
    intro x y hxy
    simp only [Net.dedges, List.mem_flatMap] at hxy
    obtain ⟨f, hf, hd⟩ := hxy
    obtain ⟨hq1, hq2, hq3⟩ := centre_mem_source h hf
    have hq : ∃ q, q ∈ (N.vertexChart h x).source ∧ q ∈ (N.vertexChart h y).source := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, hq1, hq2⟩
      · exact ⟨_, hq2, hq3⟩
      · exact ⟨_, hq3, hq1⟩
    obtain ⟨q, hqx, hqy⟩ := hq
    have e1 := im_sub_eq (hc x y q ⟨hqx, hqy⟩)
    have e2 := im_sub_eq (hc y x q ⟨hqy, hqx⟩)
    linarith
  obtain ⟨a, ha⟩ := exists_potential hN hC h.2.1 hE c hanti hcyc
  refine ⟨a, fun w w' x hx => ?_⟩
  rcases eq_or_ne w w' with rfl | hne
  · rfl
  obtain ⟨m, hm, hmw, -⟩ := adj_of_mem_source h hne hx.1 hx.2
  obtain ⟨f, hf, hd, -⟩ := exists_face_lv hN (h.2.1 w) (m + 1)
  have hdd : (w, w') ∈ N.dedges := hmw ▸ mem_dedges_of_mem hf hd
  have e := hc w w' x hx
  rw [ha w w' hdd] at e
  push_cast at e
  linear_combination e

/-- **The glued function**: on each chart it is the chart function plus an imaginary constant. -/
theorem exists_glued (hC : N.connectedB = true) (hE : N.eulerB = true) :
    ∃ (Z : N.FlatPt → ℂ) (a : Fin N.V → ℝ), ∀ w, ∀ x ∈ (N.vertexChart h w).source,
      Z x = Φ w (N.vertexChart h w x) + a w * I := by
  obtain ⟨a, ha⟩ := exists_glue_consts h hΦ hre hC hE
  exact ⟨fun x => Φ (N.nearVtx h x) (N.vertexChart h (N.nearVtx h x) x) + a (N.nearVtx h x) * I,
    a, fun w x hx => (ha w (N.nearVtx h x) x ⟨hx, (exists_near_vtx h x).choose_spec⟩).symm⟩

end Glue

end FixedSep

end Gluing

section Conjugate

/-! ## C0.5: the harmonic conjugate on the flat sphere punctured at a vertex -/

set_option autoImplicit false

open Complex Metric Set Filter Topology InnerProductSpace
open scoped Real

namespace FixedSep

open Net

variable {N : Net} [hF : Fact N.IsTriSurface]

/-- A function harmonic off `v` is harmonic in the chart at `w ≠ v`, on its whole disc. -/
theorem harmonicOnNhd_chart {U : N.FlatPt → ℝ} {v w : Fin N.V} (hwv : w ≠ v)
    (hU : ∀ x, x ≠ N.vtxPt hF.out.1 v → HarmonicAtPt U x) :
    HarmonicOnNhd (U ∘ (N.vertexChart hF.out w).symm) (ball 0 ((√3 / 2) ^ N.coneExp w)) := by
  intro ζ hζ
  set e := N.vertexChart hF.out w
  have hζ' : ζ ∈ e.target := hζ
  have hx : e.symm ζ ∈ e.source := e.map_target hζ'
  have hne : e.symm ζ ≠ N.vtxPt hF.out.1 v := fun h' =>
    vtxPt_not_mem_source hF.out hwv (h' ▸ hx)
  have := (harmonicAtPt_iff hx).1 (hU _ hne)
  rwa [e.right_inv hζ'] at this

/-- At `v`, the function minus its singular part `Re (μ/ζ)` is harmonic on the whole disc. -/
theorem harmonicOnNhd_chart_vtx {U : N.FlatPt → ℝ} {v : Fin N.V} {μ : ℂ}
    (hU : ∀ x, x ≠ N.vtxPt hF.out.1 v → HarmonicAtPt U x)
    (hsing : HarmonicAt (fun ζ => U ((N.vertexChart hF.out v).symm ζ) - (μ * ζ⁻¹).re) 0) :
    HarmonicOnNhd (fun ζ => U ((N.vertexChart hF.out v).symm ζ) - (μ * ζ⁻¹).re)
      (ball 0 ((√3 / 2) ^ N.coneExp v)) := by
  intro ζ hζ
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · exact hsing
  set e := N.vertexChart hF.out v
  have hζ' : ζ ∈ e.target := hζ
  have hx : e.symm ζ ∈ e.source := e.map_target hζ'
  have hne : e.symm ζ ≠ N.vtxPt hF.out.1 v := by
    intro h'
    have h0 := (vertexChart_eq_zero_iff hF.out hx).2 h'
    rw [e.right_inv hζ'] at h0
    exact hζ0 h0
  have h1 := (harmonicAtPt_iff hx).1 (hU _ hne)
  rw [e.right_inv hζ'] at h1
  have h2 : HarmonicAt (fun ζ => (μ * ζ⁻¹).re) ζ :=
    (analyticAt_const.fun_mul (analyticAt_inv hζ0)).harmonicAt_re
  exact h1.sub h2

/-- **C0.5: the harmonic conjugate.** A function harmonic off the vertex `v`, with singular part
`Re (μ/ζ)` at `v`, is the real part of a function holomorphic off `v` (in every chart), with
singular part `μ/ζ` at `v`. -/
theorem exists_conjugate (hC : N.connectedB = true) (hE : N.eulerB = true) {v : Fin N.V}
    {U : N.FlatPt → ℝ} {μ : ℂ} (hU : ∀ x, x ≠ N.vtxPt hF.out.1 v → HarmonicAtPt U x)
    (hsing : HarmonicAt (fun ζ => U ((N.vertexChart hF.out v).symm ζ) - (μ * ζ⁻¹).re) 0) :
    ∃ Z : N.FlatPt → ℂ, (∀ x, x ≠ N.vtxPt hF.out.1 v → (Z x).re = U x) ∧
      (∀ w, ∀ x ∈ (N.vertexChart hF.out w).source, x ≠ N.vtxPt hF.out.1 v →
        AnalyticAt ℂ (Z ∘ (N.vertexChart hF.out w).symm) (N.vertexChart hF.out w x)) ∧
      AnalyticAt ℂ (fun ζ => Z ((N.vertexChart hF.out v).symm ζ) - μ * ζ⁻¹) 0 := by
  have h := hF.out
  have hFw : ∀ w, w ≠ v → ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 ((√3 / 2) ^ N.coneExp w)) ∧
      EqOn (fun ζ => (F ζ).re) (U ∘ (N.vertexChart h w).symm)
        (ball 0 ((√3 / 2) ^ N.coneExp w)) :=
    fun w hwv => (harmonicOnNhd_chart hwv hU).exists_analyticOnNhd_ball_re_eq
  choose! F hFan hFre using hFw
  obtain ⟨H, hHan, hHre⟩ := (harmonicOnNhd_chart_vtx hU hsing).exists_analyticOnNhd_ball_re_eq
  let Φ : Fin N.V → ℂ → ℂ := fun w => if w = v then fun ζ => μ * ζ⁻¹ + H ζ else F w
  have hΦv : Φ v = fun ζ => μ * ζ⁻¹ + H ζ := if_pos rfl
  have hΦw : ∀ w, w ≠ v → Φ w = F w := fun w hwv => if_neg hwv
  have hmem : ∀ w, ∀ x ∈ (N.vertexChart h w).source,
      N.vertexChart h w x ∈ ball (0 : ℂ) ((√3 / 2) ^ N.coneExp w) :=
    fun w x hx => (N.vertexChart h w).map_source hx
  have hΦan : ∀ w, ∀ x ∈ (N.vertexChart h w).source, x ≠ N.vtxPt h.1 v →
      AnalyticAt ℂ (Φ w) (N.vertexChart h w x) := by
    intro w x hx hxp
    rcases eq_or_ne w v with hwv | hwv
    · rw [hwv] at hx ⊢
      rw [hΦv]
      have h0 : N.vertexChart h v x ≠ 0 := fun h0 => hxp ((vertexChart_eq_zero_iff h hx).1 h0)
      exact (analyticAt_const.fun_mul (analyticAt_inv h0)).fun_add (hHan _ (hmem v x hx))
    · rw [hΦw w hwv]
      exact hFan w hwv _ (hmem w x hx)
  have hΦre : ∀ w, ∀ x ∈ (N.vertexChart h w).source, x ≠ N.vtxPt h.1 v →
      (Φ w (N.vertexChart h w x)).re = U x := by
    intro w x hx hxp
    rcases eq_or_ne w v with hwv | hwv
    · rw [hwv] at hx ⊢
      rw [hΦv]
      have h1 := hHre (hmem v x hx)
      simp only [(N.vertexChart h v).left_inv hx] at h1
      show (μ * (N.vertexChart h v x)⁻¹ + H (N.vertexChart h v x)).re = U x
      rw [Complex.add_re, h1]
      ring
    · rw [hΦw w hwv]
      have h1 := hFre w hwv (hmem w x hx)
      simpa [(N.vertexChart h w).left_inv hx] using h1
  obtain ⟨Z, a, hZ⟩ := exists_glued h hΦan
    (fun w w' x hx hxp => (hΦre w x hx.1 hxp).trans (hΦre w' x hx.2 hxp).symm) hC hE
  refine ⟨Z, fun x hxp => ?_, fun w x hx hxp => ?_, ?_⟩
  · have hx := (exists_near_vtx h x).choose_spec
    rw [hZ _ x hx, Complex.add_re, hΦre _ x hx hxp]
    simp
  · set e := N.vertexChart h w
    have hev : (fun ζ => Φ w ζ + a w * I) =ᶠ[𝓝 (e x)] Z ∘ e.symm := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with ζ hζ
      rw [Function.comp_apply, hZ w _ (e.map_target hζ), e.right_inv hζ]
    exact ((hΦan w x hx hxp).fun_add analyticAt_const).congr hev
  · set e := N.vertexChart h v
    have h0 : (0 : ℂ) ∈ e.target := by
      rw [vertexChart_target]
      exact mem_ball_self (by positivity)
    have hev : (fun ζ => H ζ + a v * I) =ᶠ[𝓝 0] fun ζ => Z (e.symm ζ) - μ * ζ⁻¹ := by
      filter_upwards [e.open_target.mem_nhds h0] with ζ hζ
      rw [hZ v _ (e.map_target hζ), e.right_inv hζ, hΦv]
      ring
    exact ((hHan 0 h0).fun_add analyticAt_const).congr hev

end FixedSep

end Conjugate
