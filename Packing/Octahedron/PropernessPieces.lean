import Packing.Octahedron.ChartLocalHomeo
import Packing.Octahedron.CompletionAlgebra
import Mathlib

/-!
# Properness pieces (typed parts of the paper's step E)

Three pieces of Section 6-7 of the preformal proof whose content lives on the typed structures:
the face-sum identity of the closed oriented face list `octFaces` (the combinatorial core of the
rank-three exclusion: the signed face areas of a closed oriented triangulation sum to zero); the
path-connected local completion graph over a ball, with a convergent zero sequence eventually
joined to its limit inside any ambient set that eventually contains the local graph (the last
paragraph of Section 7; the algebraic Schur zero locus is one instance, the physical locus of the
paper would be another once its persistence is proved); and the root bound for
the completion quartic with its uniform version over a compact parameter set (Section 6.4's use of
Cauchy's bound).  The sequential-closure and uniform-separation arguments, the rank bounds and the
time-sheet propagation are outside.
-/

namespace Packing.Octahedron

open Topology Filter Set

noncomputable section

/-! ## Properness pieces: the face-sum identity and the local graph is path connected -/

section faceSum

/-- The closed oriented face list: for an antisymmetric edge weight `φ` (the integral of a
primitive `1`-form `λ` of the area form along the oriented edge, so that each face sum is the
signed face area by Stokes), the face sums cancel. -/
theorem octFaces_sum_eq_zero (φ : Fin 6 → Fin 6 → ℝ) (hanti : ∀ a b, φ b a = -φ a b) :
    (octFaces.map fun f => φ f.1 f.2.1 + φ f.2.1 f.2.2 + φ f.2.2 f.1).sum = 0 := by
  simp only [octFaces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  linarith [hanti 0 1, hanti 0 2, hanti 0 3, hanti 0 4, hanti 0 5, hanti 1 2, hanti 1 3, hanti 1 4,
    hanti 1 5, hanti 2 3, hanti 2 4, hanti 2 5, hanti 3 4, hanti 3 5, hanti 4 5]

/-- Not every face sum can be positive (the rank-three exclusion's combinatorial core). -/
theorem octFaces_not_all_pos (φ : Fin 6 → Fin 6 → ℝ) (hanti : ∀ a b, φ b a = -φ a b) :
    ¬ ∀ f ∈ octFaces, 0 < φ f.1 f.2.1 + φ f.2.1 f.2.2 + φ f.2.2 f.1 := by
  intro h
  have hsum := octFaces_sum_eq_zero φ hanti
  have hpos : 0 < (octFaces.map fun f => φ f.1 f.2.1 + φ f.2.1 f.2.2 + φ f.2.2 f.1).sum := by
    simp only [octFaces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h ⊢
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
    linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2]
  linarith

/-- Not every face sum can be negative. -/
theorem octFaces_not_all_neg (φ : Fin 6 → Fin 6 → ℝ) (hanti : ∀ a b, φ b a = -φ a b) :
    ¬ ∀ f ∈ octFaces, φ f.1 f.2.1 + φ f.2.1 f.2.2 + φ f.2.2 f.1 < 0 := by
  intro h
  apply octFaces_not_all_pos (fun a b => -φ a b) (fun a b => by show -φ b a = -(-φ a b); rw [hanti a b])
  intro f hf
  have := h f hf
  linarith

end faceSum

section localGraph

variable {e : BlockSplit}

/-- Over a ball inside any neighborhood `U` of `x` (and inside the chart neighborhood, the
eventual-zero neighborhood and the preimage of `W`), the local completion graph is path connected
and lies in the zero locus. -/
theorem exists_ball_graph (x : OctVertex → ℝ) (A : OppositeParams)
    (hP : (blockP e x A).det ≠ 0) (hM : (galeM e x A).det ≠ 0) (h0 : schurVec e x A = 0)
    {U : Set (OctVertex → ℝ)} (hU : U ∈ 𝓝 x) :
    ∃ r > 0, Metric.ball x r ⊆ U ∧ ∃ W, IsOpen W ∧ A ∈ W ∧
      (∀ x' ∈ Metric.ball x r, completionMap e x A hP hM x' ∈ W) ∧
      (∀ x' ∈ Metric.ball x r, ∀ A' ∈ W,
        (schurVec e x' A' = 0 ↔ A' = completionMap e x A hP hM x')) ∧
      IsPathConnected ((fun x' => ((x', completionMap e x A hP hM x') : JointParams)) '' Metric.ball x r) ∧
      (fun x' => ((x', completionMap e x A hP hM x') : JointParams)) '' Metric.ball x r ⊆ schurZeroLocus e := by
  obtain ⟨V, hVopen, hxV, W, hWopen, hAW, hcont, hgraph⟩ := chart_data x A hP hM h0
  have hev := schurVec_completionMap e x A hP hM h0
  have hWpre : completionMap e x A hP hM ⁻¹' W ∈ 𝓝 x := by
    apply (hcont x hxV).preimage_mem_nhds
    rw [completionMap_base e x A hP hM h0]; exact hWopen.mem_nhds hAW
  obtain ⟨V', hV'sub, hV'open, hxV'⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hVopen.mem_nhds hxV) hev) hU) hWpre)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV'open x hxV'
  refine ⟨r, hr, fun x' hx' => (hV'sub (hball hx')).1.2, W, hWopen, hAW,
    fun x' hx' => (hV'sub (hball hx')).2,
    fun x' hx' A' hA' => hgraph x' (hV'sub (hball hx')).1.1.1 A' hA', ?_, ?_⟩
  · have hconv : IsPathConnected (Metric.ball x r) :=
      (convex_ball x r).isPathConnected ⟨x, Metric.mem_ball_self hr⟩
    refine hconv.image' ?_
    exact continuousOn_id.prodMk fun x' hx' =>
      (hcont x' (hV'sub (hball hx')).1.1.1).continuousWithinAt
  · rintro p ⟨x', hx', rfl⟩
    show schurVecJ e (x', completionMap e x A hP hM x') = 0
    exact (hV'sub (hball hx')).1.1.2.1

/-- Over a ball inside the chart neighborhood, the local completion graph is path connected. -/
theorem exists_ball_graph_isPathConnected (x : OctVertex → ℝ) (A : OppositeParams)
    (hP : (blockP e x A).det ≠ 0) (hM : (galeM e x A).det ≠ 0) (h0 : schurVec e x A = 0) :
    ∃ r > 0, ∃ W, IsOpen W ∧ A ∈ W ∧
      (∀ x' ∈ Metric.ball x r, ∀ A' ∈ W,
        (schurVec e x' A' = 0 ↔ A' = completionMap e x A hP hM x')) ∧
      IsPathConnected ((fun x' => ((x', completionMap e x A hP hM x') : JointParams)) '' Metric.ball x r) ∧
      (fun x' => ((x', completionMap e x A hP hM x') : JointParams)) '' Metric.ball x r ⊆ schurZeroLocus e := by
  obtain ⟨r, hr, -, W, hWopen, hAW, -, hgraph, hpath, hsub⟩ :=
    exists_ball_graph x A hP hM h0 (U := Set.univ) Filter.univ_mem
  exact ⟨r, hr, W, hWopen, hAW, hgraph, hpath, hsub⟩

/-- Ambient form: if the local graph eventually lies in a set `Ω` of joint parameters, the points
of a zero sequence converging to a regular zero are eventually joined to the limit inside `Ω`. -/
theorem eventually_joinedIn_of_tendsto (x : OctVertex → ℝ) (A : OppositeParams)
    (hP : (blockP e x A).det ≠ 0) (hM : (galeM e x A).det ≠ 0) (h0 : schurVec e x A = 0)
    {Ω : Set JointParams}
    (hΩ : ∀ᶠ x' in 𝓝 x, ((x', completionMap e x A hP hM x') : JointParams) ∈ Ω)
    (xs : ℕ → OctVertex → ℝ) (As : ℕ → OppositeParams)
    (hz : ∀ n, schurVec e (xs n) (As n) = 0)
    (hlim : Tendsto (fun n => ((xs n, As n) : JointParams)) atTop (𝓝 (x, A))) :
    ∀ᶠ n in atTop, JoinedIn Ω ((xs n, As n) : JointParams) (x, A) := by
  obtain ⟨r, hr, hballU, W, hWopen, hAW, -, hgraph, hpath, -⟩ :=
    exists_ball_graph x A hP hM h0 (U := {x' | ((x', completionMap e x A hP hM x') : JointParams) ∈ Ω}) hΩ
  have hx : Tendsto xs atTop (𝓝 x) := (continuous_fst.tendsto _).comp hlim
  have hA : Tendsto As atTop (𝓝 A) := (continuous_snd.tendsto _).comp hlim
  have hxb : ∀ᶠ n in atTop, xs n ∈ Metric.ball x r := hx (Metric.ball_mem_nhds x hr)
  have hAW' : ∀ᶠ n in atTop, As n ∈ W := hA (hWopen.mem_nhds hAW)
  have himg : (fun x' => ((x', completionMap e x A hP hM x') : JointParams)) '' Metric.ball x r ⊆ Ω := by
    rintro p ⟨x', hx', rfl⟩; exact hballU hx'
  filter_upwards [hxb, hAW'] with n hn hAn
  have hAn' : As n = completionMap e x A hP hM (xs n) := (hgraph (xs n) hn (As n) hAn).mp (hz n)
  have h1 : ((xs n, As n) : JointParams) ∈
      (fun x' => ((x', completionMap e x A hP hM x') : JointParams)) '' Metric.ball x r :=
    ⟨xs n, hn, by rw [hAn']⟩
  have h2 : ((x, A) : JointParams) ∈
      (fun x' => ((x', completionMap e x A hP hM x') : JointParams)) '' Metric.ball x r :=
    ⟨x, Metric.mem_ball_self hr, by show (x, completionMap e x A hP hM x) = (x, A); rw [completionMap_base e x A hP hM h0]⟩
  exact (hpath.joinedIn _ h1 _ h2).mono himg

/-- The Schur-locus instance: the points of a zero sequence converging to a regular zero are
eventually joined to the limit inside the algebraic zero locus (the physical locus is a separate,
smaller ambient set; see the ambient form). -/
theorem eventually_joinedIn_schurZeroLocus_of_tendsto (x : OctVertex → ℝ) (A : OppositeParams)
    (hP : (blockP e x A).det ≠ 0) (hM : (galeM e x A).det ≠ 0) (h0 : schurVec e x A = 0)
    (xs : ℕ → OctVertex → ℝ) (As : ℕ → OppositeParams)
    (hz : ∀ n, schurVec e (xs n) (As n) = 0)
    (hlim : Tendsto (fun n => ((xs n, As n) : JointParams)) atTop (𝓝 (x, A))) :
    ∀ᶠ n in atTop, JoinedIn (schurZeroLocus e) ((xs n, As n) : JointParams) (x, A) := by
  refine eventually_joinedIn_of_tendsto x A hP hM h0 ?_ xs As hz hlim
  filter_upwards [schurVec_completionMap e x A hP hM h0] with x' hx'
  exact hx'.1

end localGraph

/-! ## Root bound for the completion quartic (Section 6.4's use of Cauchy's bound) -/

/-- Elementary Cauchy bound for a real quartic with leading coefficient `128`. -/
theorem quartic_root_bound (c3 c2 c1 c0 w : ℝ)
    (h : 128 * w ^ 4 + c3 * w ^ 3 + c2 * w ^ 2 + c1 * w + c0 = 0) :
    |w| ≤ max 1 ((|c3| + |c2| + |c1| + |c0|) / 128) := by
  by_cases hw : |w| ≤ 1
  · exact hw.trans (le_max_left _ _)
  · have hw' : 1 < |w| := not_le.mp hw
    have h1 : 128 * |w| ^ 4 = |c3 * w ^ 3 + c2 * w ^ 2 + c1 * w + c0| := by
      have : 128 * w ^ 4 = -(c3 * w ^ 3 + c2 * w ^ 2 + c1 * w + c0) := by linarith
      rw [show 128 * |w| ^ 4 = |128 * w ^ 4| by
        rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 128)], this, abs_neg]
    have hw3 : |w| ^ 2 ≤ |w| ^ 3 := pow_le_pow_right₀ hw'.le (by norm_num)
    have hw1 : |w| ≤ |w| ^ 3 := by
      calc |w| = |w| ^ 1 := (pow_one _).symm
        _ ≤ |w| ^ 3 := pow_le_pow_right₀ hw'.le (by norm_num)
    have hw03 : 1 ≤ |w| ^ 3 := one_le_pow₀ hw'.le
    have h2 : |c3 * w ^ 3 + c2 * w ^ 2 + c1 * w + c0| ≤ (|c3| + |c2| + |c1| + |c0|) * |w| ^ 3 := by
      calc |c3 * w ^ 3 + c2 * w ^ 2 + c1 * w + c0|
          ≤ |c3 * w ^ 3| + |c2 * w ^ 2| + |c1 * w| + |c0| := by
            refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
            refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
            exact abs_add_le _ _
        _ = |c3| * |w| ^ 3 + |c2| * |w| ^ 2 + |c1| * |w| + |c0| * 1 := by
            simp [abs_mul, abs_pow]
        _ ≤ |c3| * |w| ^ 3 + |c2| * |w| ^ 3 + |c1| * |w| ^ 3 + |c0| * |w| ^ 3 := by
            gcongr
        _ = (|c3| + |c2| + |c1| + |c0|) * |w| ^ 3 := by ring
    have hpos : 0 < |w| ^ 3 := by positivity
    have h3 : 128 * |w| * |w| ^ 3 ≤ (|c3| + |c2| + |c1| + |c0|) * |w| ^ 3 := by
      have : 128 * |w| * |w| ^ 3 = 128 * |w| ^ 4 := by ring
      rw [this, h1]; exact h2
    have h4 : 128 * |w| ≤ |c3| + |c2| + |c1| + |c0| := le_of_mul_le_mul_right h3 hpos
    calc |w| ≤ (|c3| + |c2| + |c1| + |c0|) / 128 := by linarith
      _ ≤ max 1 ((|c3| + |c2| + |c1| + |c0|) / 128) := le_max_right _ _

/-- The root bound as a function of the chart parameters `(s, d)`. -/
noncomputable def quarticRootBound (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  max 1 ((|quarticCoeff3 (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2)| +
    |quarticCoeff2 (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2)| +
    |quarticCoeff1 (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2)| +
    |quarticCoeff0 (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2)|) / 128)

theorem continuous_quarticRootBound : Continuous quarticRootBound := by
  unfold quarticRootBound quarticCoeff3 quarticCoeff2 quarticCoeff1 quarticCoeff0
  fun_prop

/-- Every real root of the completion quartic at parameters `p` is bounded by `quarticRootBound p`. -/
theorem quartic_root_le_bound (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (w : ℝ)
    (hw : quartic (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2) w = 0) :
    |w| ≤ quarticRootBound p := by
  rw [quartic_expand] at hw
  exact quartic_root_bound _ _ _ _ w hw

/-- Uniform root bound over a compact set of chart parameters (Section 6.4). -/
theorem quartic_root_bound_uniform {K : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ))} (hK : IsCompact K) :
    ∃ R, ∀ p ∈ K, ∀ w, quartic (p.1 0) (p.1 1) (p.1 2) (p.2 0) (p.2 1) (p.2 2) w = 0 → |w| ≤ R := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_quarticRootBound.continuousOn
  refine ⟨R, fun p hp w hw => (quartic_root_le_bound p w hw).trans ?_⟩
  have := hR p hp
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

end

end Packing.Octahedron
