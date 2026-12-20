import Packing.Octahedron.CompletionGraph
import Mathlib

/-!
# The projection of the regular Schur zero locus is a local homeomorphism (lemma G1, chart form)

On the zero locus `Z e = {p : JointParams | schurVecJ e p = 0}`, at a regular point (`det P ≠ 0`,
`det galeM ≠ 0`), C8's local completion map turns the projection `p ↦ p.1` (to the `x`-variables)
into an open partial homeomorphism: its inverse is `x' ↦ (x', completionMap x')`.  Hence the
projection is a local homeomorphism on the regular locus (`isLocalHomeomorphOn_proj`), an
`e`-specific chart theorem for the fixed block split.  This is the algebraic chart statement behind
the paper's lemma G1 (the radius projection is a local homeomorphism); the transport to radii, the
identification of the physical locus with a locally open restriction, membership of the local graph
in the path component, and the transfer of the paper's hypotheses to `RegularZero` are outside.
Lemma G4 (edge-length derivatives determine the radius derivatives) is the finite statement
`eq_zero_of_edge_sums_zero`.
-/

namespace Packing.Octahedron

open Topology Filter

noncomputable section

section chart

variable (e : BlockSplit)

/-- The zero locus of the Schur map in the joint variables. -/
def schurZeroLocus : Set JointParams := {p | schurVecJ e p = 0}

/-- The regular points of the zero locus. -/
def RegularZero (p : JointParams) : Prop :=
  schurVecJ e p = 0 ∧ (blockP e p.1 p.2).det ≠ 0 ∧ (galeM e p.1 p.2).det ≠ 0

variable {e}

/-- The completion map is continuous on a neighborhood of `x` (the inverse of Mathlib's open
partial homeomorphism is continuous on its open target). -/
theorem eventually_continuousAt_completionMap (x : OctVertex → ℝ) (A : OppositeParams)
    (hP : (blockP e x A).det ≠ 0) (hM : (galeM e x A).det ≠ 0) (h0 : schurVec e x A = 0) :
    ∀ᶠ x' in 𝓝 x, ContinuousAt (completionMap e x A hP hM) x' := by
  set φ := schurIFT e x A hP hM with hφ
  have hpt : φ.prodFun φ.pt = ((0 : Fin 3 → ℝ), x) := by
    rw [ImplicitFunctionData.prodFun_apply, schurIFT_leftFun_pt e x A hP hM h0]
    rfl
  have hT : φ.toOpenPartialHomeomorph.target ∈ 𝓝 ((0 : Fin 3 → ℝ), x) := by
    rw [← hpt]
    exact φ.toOpenPartialHomeomorph.open_target.mem_nhds φ.map_pt_mem_toOpenPartialHomeomorph_target
  have hinc : Continuous fun x' : OctVertex → ℝ => (((0 : Fin 3 → ℝ), x') : (Fin 3 → ℝ) × (OctVertex → ℝ)) :=
    continuous_const.prodMk continuous_id
  have hev : ∀ᶠ x' in 𝓝 x, (((0 : Fin 3 → ℝ), x') : (Fin 3 → ℝ) × (OctVertex → ℝ)) ∈
      φ.toOpenPartialHomeomorph.target := (hinc.tendsto x).eventually hT
  filter_upwards [hev] with x' hx'
  have hsymm : ContinuousAt φ.toOpenPartialHomeomorph.symm ((0 : Fin 3 → ℝ), x') :=
    φ.toOpenPartialHomeomorph.continuousAt_symm hx'
  have hcomp : ContinuousAt (fun y : OctVertex → ℝ => φ.toOpenPartialHomeomorph.symm ((0 : Fin 3 → ℝ), y)) x' :=
    hsymm.comp (hinc.continuousAt)
  exact hcomp.snd

/-- The chart data at a regular point: a rectangle `U ×ˢ W` on which the zero locus is the graph,
inside a neighborhood `V` of `x` on which the completion map is continuous and solves the equation. -/
theorem chart_data (x : OctVertex → ℝ) (A : OppositeParams) (hP : (blockP e x A).det ≠ 0)
    (hM : (galeM e x A).det ≠ 0) (h0 : schurVec e x A = 0) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ W, IsOpen W ∧ A ∈ W ∧
      (∀ x' ∈ V, ContinuousAt (completionMap e x A hP hM) x') ∧
      (∀ x' ∈ V, ∀ A' ∈ W, (schurVec e x' A' = 0 ↔ A' = completionMap e x A hP hM x')) := by
  obtain ⟨U, hU, W, hW, hgraph⟩ := completionGraph_rect e x A hP hM h0
  have hc := eventually_continuousAt_completionMap x A hP hM h0
  obtain ⟨V₀, hV₀U, hV₀open, hxV₀⟩ := mem_nhds_iff.mp (Filter.inter_mem hU hc)
  obtain ⟨W₀, hW₀W, hW₀open, hAW₀⟩ := mem_nhds_iff.mp hW
  refine ⟨V₀, hV₀open, hxV₀, W₀, hW₀open, hAW₀, fun x' hx' => (hV₀U hx').2, ?_⟩
  intro x' hx' A' hA'
  exact hgraph x' (hV₀U hx').1 A' (hW₀W hA')

/-- The open partial homeomorphism from the zero locus (as a subtype) to the `x`-variables at a
regular point. -/
theorem exists_openPartialHomeomorph (x : OctVertex → ℝ) (A : OppositeParams)
    (hP : (blockP e x A).det ≠ 0) (hM : (galeM e x A).det ≠ 0) (h0 : schurVec e x A = 0) :
    ∃ ψ : OpenPartialHomeomorph (schurZeroLocus e) (OctVertex → ℝ),
      (⟨(x, A), h0⟩ : schurZeroLocus e) ∈ ψ.source ∧
        (fun p : schurZeroLocus e => p.1.1) = ψ := by
  classical
  obtain ⟨V, hVopen, hxV, W, hWopen, hAW, hcont, hgraph⟩ := chart_data x A hP hM h0
  set a := completionMap e x A hP hM with ha
  -- the inverse lands in the locus on the target
  have hmem : ∀ x' ∈ V, a x' ∈ W → ((x', a x') : JointParams) ∈ schurZeroLocus e := by
    intro x' hx' haW
    show schurVecJ e (x', a x') = 0
    exact (hgraph x' hx' (a x') haW).mpr rfl
  let z₀ : schurZeroLocus e := ⟨(x, A), h0⟩
  let inv : (OctVertex → ℝ) → schurZeroLocus e := fun x' =>
    if h : x' ∈ V ∧ a x' ∈ W then ⟨(x', a x'), hmem x' h.1 h.2⟩ else z₀
  have hcontV : ContinuousOn a V := fun x' hx' => (hcont x' hx').continuousWithinAt
  let T : Set (OctVertex → ℝ) := V ∩ a ⁻¹' W
  have hTopen : IsOpen T := hcontV.isOpen_inter_preimage hVopen hWopen
  let S : Set (schurZeroLocus e) := {p | p.1.1 ∈ V ∧ p.1.2 ∈ W}
  have hSopen : IsOpen S := by
    have : S = (fun p : schurZeroLocus e => p.1) ⁻¹' (V ×ˢ W) := by
      ext p; simp [S, Set.mem_prod]
    rw [this]
    exact (hVopen.prod hWopen).preimage continuous_subtype_val
  refine ⟨{ toFun := fun p => p.1.1
            invFun := inv
            source := S
            target := T
            map_source' := ?_
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            open_source := hSopen
            open_target := hTopen
            continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
            continuousOn_invFun := ?_ }, ?_, rfl⟩
  · -- map_source
    rintro ⟨⟨x', A'⟩, hz⟩ ⟨hx', hA'⟩
    have hAa : A' = a x' := (hgraph x' hx' A' hA').mp hz
    refine ⟨hx', ?_⟩
    show a x' ∈ W
    rw [← hAa]; exact hA'
  · -- map_target
    rintro x' ⟨hx', haW⟩
    show (if h : x' ∈ V ∧ a x' ∈ W then (⟨(x', a x'), hmem x' h.1 h.2⟩ : schurZeroLocus e) else z₀) ∈ S
    rw [dif_pos ⟨hx', haW⟩]
    exact ⟨hx', haW⟩
  · -- left_inv
    rintro ⟨⟨x', A'⟩, hz⟩ ⟨hx', hA'⟩
    have hAa : A' = a x' := (hgraph x' hx' A' hA').mp hz
    have hcond : x' ∈ V ∧ a x' ∈ W := ⟨hx', by rw [← hAa]; exact hA'⟩
    show inv x' = ⟨(x', A'), hz⟩
    simp only [inv, dif_pos hcond]
    apply Subtype.ext
    simp [hAa]
  · -- right_inv
    rintro x' ⟨hx', haW⟩
    show ((if h : x' ∈ V ∧ a x' ∈ W then (⟨(x', a x'), hmem x' h.1 h.2⟩ : schurZeroLocus e) else z₀) : schurZeroLocus e).1.1 = x'
    rw [dif_pos ⟨hx', haW⟩]
  · -- continuousOn_invFun
    have hg : ContinuousOn (fun x' => ((x', a x') : JointParams)) T :=
      continuousOn_id.prodMk (hcontV.mono Set.inter_subset_left)
    have heq : Set.EqOn (Subtype.val ∘ inv) (fun x' => ((x', a x') : JointParams)) T := by
      intro y hy
      show ((if h : y ∈ V ∧ a y ∈ W then (⟨(y, a y), hmem y h.1 h.2⟩ : schurZeroLocus e) else z₀) : schurZeroLocus e).1 = (y, a y)
      rw [dif_pos ⟨hy.1, hy.2⟩]
    exact IsInducing.subtypeVal.continuousOn_iff.mpr (hg.congr heq)
  · exact ⟨hxV, hAW⟩

/-- Lemma G1 (chart form): the projection of the zero locus to the `x`-variables is a local
homeomorphism on the regular points. -/
theorem isLocalHomeomorphOn_proj :
    IsLocalHomeomorphOn (fun p : schurZeroLocus e => p.1.1) {p | RegularZero e p.1} := by
  rintro ⟨⟨x, A⟩, hz⟩ ⟨_, hP, hM⟩
  obtain ⟨ψ, hmem, hψ⟩ := exists_openPartialHomeomorph x A hP hM hz
  exact ⟨ψ, hmem, hψ⟩

end chart

/-! ## Lemma G4 -/

theorem octLink_succ_adjacent' (v : OctVertex) (j : Fin 4) :
    OctVertex.Adjacent (octLink v j) (octLink v (j + 1)) := by
  unfold OctVertex.Adjacent; revert v j; decide

/-- Lemma G4: if `ṙ_u + ṙ_v = 0` on every edge then `ṙ = 0`. -/
theorem eq_zero_of_edge_sums_zero (d : OctVertex → ℝ)
    (h : ∀ u v, OctVertex.Adjacent u v → d u + d v = 0) (v : OctVertex) : d v = 0 := by
  have h1 := h v (octLink v 0) (octLink_adjacent v 0)
  have h2 := h v (octLink v 1) (octLink_adjacent v 1)
  have h3 := h (octLink v 0) (octLink v 1) (octLink_succ_adjacent' v 0)
  linarith

end

end Packing.Octahedron
