import IdealPrime.Informal.Background
import IdealPrime.Informal.ArmSixty
import IdealPrime.Support
import IdealPrime.CuspAny

/-!
# §2. Rivin's polyhedron and what must be shown

Rivin's theorem is the hypothesis `RivinExistence` (`IdealPrime/Rivin.lean`): its witness has
`PolyhedronFaces ∨ DoubledPolygonFaces`. The chart at a vertex (`Q_x`, its perimeter `d`, the marks, the real feet) is
`cusp_any_data_H` (CuspAny.lean), which also carries the arm bound (3.1). So this module imports §3's
`lemma_3_1`, the hinge comparison that the chart's construction takes as input, and states (2.2) and §3's chart
displays (3.1), (3.2) and Key idea 3 after it.
-/

namespace IdealPrime.Informal

open FixedSep FixedSep.Nondeg FixedSep.Tests

variable {N : Net} {R : RivinWitness N}

/-- **§2, P is not doubled.** The text's argument: exchanging the two sheets of a doubled polygon would be an
orientation-reversing isometry of `S_N` fixing each cusp. It preserves canonical horocycles, hence `λ`, hence the net
edges (`λ = 1`). The graph is simple, so it fixes each edge and then each face vertex by vertex. But no
orientation-reversing isometry of an ideal triangle fixes its three vertices. The sheet exchange is not data of
`RivinWitness`, so the proof is the library's walk (`doubled_false`, Doubled.lean): in the plane of the polygon the
arm and interior walks run, every net edge has `L = 1`, and the link of a vertex develops to points `Y₀ + s_k X` with
unit steps and no two-step return, impossible at degree `≥ 3`. -/
theorem not_doubled (hPr : N.IsPrimeSixNet) (hD : DoubledPolygonFaces R.T R.vec) : False :=
  doubled_false (R := R) hPr hD

/-- **(2.1)** on net edges: `L ≤ λ = 1`, from the arm bound (the path over the surface is a path in space). -/
theorem eq_2_1 (hP : PolyhedronFaces R.T R.vec) (hN : N.ClosedOriented) {x w : Fin N.V}
    (hL : N.linkCycleB x = true) (hxw : (x, w) ∈ N.dedges) (hx : N.deg x ≠ 0) :
    -mink (R.vec x) (R.vec w) ≤ 1 :=
  edge_upper (lemma_3_1 hP) hN hL hxw hx

/-- The realization read off the net under packing (`q ≥ 1`): the vertices of `P`, and the net's faces. -/
noncomputable def packed (hP : PolyhedronFaces R.T R.vec) (hN : N.ClosedOriented) (hL : ∀ v, N.linkCycleB v = true)
    (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) : IdealRealization N :=
  realizationOfPack_H hP (lemma_3_1 hP) hN hL hpack

/-- **Key idea 2** (the goal as a packing statement). If `q ≥ 1`, every net edge is straight and the net refines the
faces of `P`: the net's faces support `P`, so the realization by `P`'s vertices is convex (`convex_of_pack_H`). §8
then makes it strict. -/
theorem key_idea_2 (hP : PolyhedronFaces R.T R.vec) (hN : N.ClosedOriented) (hC : N.connectedB = true)
    (hL : ∀ v, N.linkCycleB v = true) (hpack : ∀ u v, u ≠ v → 1 ≤ -mink (R.vec u) (R.vec v)) :
    ConvexRealization (packed hP hN hL hpack) :=
  convex_of_pack_H hP (lemma_3_1 hP) hN hC hL hpack

/-- **(2.2)** In the chart at `x` (`cusp_any_data_H`, its corners `cpt F₀ e₁ e₂ j` in fan order), side `j` of `∂Q_x`
has the corner length `c/(ab)` of the `j`-th triangle of `T` at `x`: `cornerAt` is `cornerLen X Y Z =
det2 Y Z / (det2 X Y · det2 Z X)`, the opposite `λ` over the two at `x`, by (1.2). -/
theorem eq_2_2 (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) {x w₀ : Fin N.V} {m e₁ e₂ : Fin 4 → ℝ}
    (hxw : (x, w₀) ∈ N.dedges) (hL : N.linkCycleB x = true) (hF : CuspFrame (R.vec x) m e₁ e₂) :
    ∃ F₀ : TFace R, F₀.labs.1 = x ∧
      ∀ j, ‖cpt F₀ e₁ e₂ (j + 1) - cpt F₀ e₁ e₂ j‖ = (cornerAt R.lift x (fseq F₀ j).t : ℝ) := by
  obtain ⟨F₀, -, -, hx, -, -, -, -, -, hc, -⟩ := cusp_any_data_H hN hP (lemma_3_1 hP) hxw hL hF
  exact ⟨F₀, hx, hc⟩

/-- **(3.1)**, Lemma 3.1 in the chart at `x`: "`|m − z_p|² L(x,p)² ≥ L(W,p)²`". The chart at `x` (§2: the polygon
`∂Q_x` with `deg x` unit marks, the first at the neighbour `w₀`) is `cusp_any_data_H` with the hinge comparison
`lemma_3_1`. Mark `j` is the mark of `W = linkIter x w₀ j`, `z_p` is `p`'s chart point (translated by `g`), and
`ht x p = L(x,p)²`. -/
theorem eq_3_1 (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) {x w₀ : Fin N.V} {m e₁ e₂ : Fin 4 → ℝ}
    (hxw : (x, w₀) ∈ N.dedges) (hL : N.linkCycleB x = true) (hF : CuspFrame (R.vec x) m e₁ e₂) :
    ∃ (F₀ : TFace R) (Y₀ : Z2) (g : ℂ), F₀.labs.1 = x ∧
      MarksD (sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀)) (N.deg x * rhoF F₀) (fun j => rhoF F₀ * j)
        (N.deg x) ∧
      ∀ j v, v ≠ x → -mink (R.vec (N.linkIter x w₀ j)) (R.vec v) ≤
        ht (R.vec x) (R.vec v) * ‖sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) (rhoF F₀ * j) -
          (chart (R.vec x) e₁ e₂ (R.vec v) - g)‖ ^ 2 := by
  obtain ⟨F₀, Y₀, g, hx, -, -, -, -, -, -, hm, -, harm⟩ := cusp_any_data_H hN hP (lemma_3_1 hP) hxw hL hF
  exact ⟨F₀, Y₀, g, hx, hm, harm⟩

/-- **(3.2)** in squared form, with `q ≤ L` for all pairs, `w = 1/L(x,·)` and `μ = √q`. "`|z_i − z_j| ≥ μ w_i w_j`"
is `q ≤ L(x,u)² L(x,v)² |z_u − z_v|²` ((1.1) and the definition of `q`); "`|m_j − z_i| ≥ μ w_i`" is
`q ≤ L(x,v)² |m_j − z_v|²` for `v ≠ W_j` ((3.1) with `W = W_j`, `p = v`). -/
theorem eq_3_2 (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) {x w₀ : Fin N.V} {m e₁ e₂ : Fin 4 → ℝ}
    (hxw : (x, w₀) ∈ N.dedges) (hL : N.linkCycleB x = true) (hF : CuspFrame (R.vec x) m e₁ e₂) {q : ℝ}
    (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) :
    (∀ u v, u ≠ x → v ≠ x → u ≠ v → q ≤ ht (R.vec x) (R.vec u) * ht (R.vec x) (R.vec v) *
      ‖chart (R.vec x) e₁ e₂ (R.vec u) - chart (R.vec x) e₁ e₂ (R.vec v)‖ ^ 2) ∧
    ∃ (F₀ : TFace R) (Y₀ : Z2) (g : ℂ), F₀.labs.1 = x ∧
      MarksD (sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀)) (N.deg x * rhoF F₀) (fun j => rhoF F₀ * j)
        (N.deg x) ∧
      ∀ j v, v ≠ x → v ≠ N.linkIter x w₀ j → q ≤
        ht (R.vec x) (R.vec v) * ‖sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) (rhoF F₀ * j) -
          (chart (R.vec x) e₁ e₂ (R.vec v) - g)‖ ^ 2 := by
  refine ⟨fun u v hu hv huv => ?_, ?_⟩
  · rw [← eq_1_1 hF (R.null u) (R.null v) (ht_pos R hu).ne' (ht_pos R hv).ne']
    exact hmin u v huv
  · obtain ⟨F₀, Y₀, g, hx, hm, harm⟩ := eq_3_1 hN hP hxw hL hF
    exact ⟨F₀, Y₀, g, hx, hm, fun j v hv hvW => (hmin _ _ (Ne.symm hvW)).trans (harm j v hv)⟩

/-- **Key idea 3.** At a closest pair (`L(x,y)² = q`, the least value), "`|m − z| ≥ 1` for every mark `m` on `∂Q_x`,
except the mark of `y` itself": (3.2) with `v = y`, since `L(x,y)² = q`. -/
theorem key_idea_3 (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) {x y w₀ : Fin N.V} {m e₁ e₂ : Fin 4 → ℝ}
    (hxw : (x, w₀) ∈ N.dedges) (hL : N.linkCycleB x = true) (hF : CuspFrame (R.vec x) m e₁ e₂) {q : ℝ}
    (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq0 : 0 < q) (hyx : y ≠ x)
    (hxy : -mink (R.vec y) (R.vec x) = q) :
    ∃ (F₀ : TFace R) (Y₀ : Z2) (g : ℂ), F₀.labs.1 = x ∧
      MarksD (sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀)) (N.deg x * rhoF F₀) (fun j => rhoF F₀ * j)
        (N.deg x) ∧
      ∀ j, y ≠ N.linkIter x w₀ j →
        1 ≤ ‖sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) (rhoF F₀ * j) - (chart (R.vec x) e₁ e₂ (R.vec y) - g)‖ := by
  obtain ⟨-, F₀, Y₀, g, hx, hm, harm⟩ := eq_3_2 hN hP hxw hL hF hmin
  refine ⟨F₀, Y₀, g, hx, hm, fun j hj => ?_⟩
  have h := harm j y hyx hj
  rw [show ht (R.vec x) (R.vec y) = q from hxy] at h
  have h1 : 1 ≤ ‖sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) (rhoF F₀ * j) -
      (chart (R.vec x) e₁ e₂ (R.vec y) - g)‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg (sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) (rhoF F₀ * j) -
      (chart (R.vec x) e₁ e₂ (R.vec y) - g))]

end IdealPrime.Informal
