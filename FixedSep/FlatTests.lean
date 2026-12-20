import FixedSep.Flat
import FixedSep.FlatPath
import FixedSep.Tests

/-!
# Validation tests for the flat metric (blueprint B1)

Controls of the G1 spec `notes/g1-specs/2026-10-17-fixedsep-flat.md` §§3, 6.9 and 7. Positive
controls: the octahedron's opposite vertices are `√3` apart in the flat metric, between the ambient
distance 1 and the graph distance 2, and the chain through the midpoint of an edge and its path
attain it; adjacent vertices are 1 apart; it is flat-separated by 1 and not by 2; its cone angles are `4π/3`;
two of its faces meet in an edge, a vertex or not at all, as their vertex sets say. The two
separations differ inside the class: the store's prime 6-net `CCCACCCACCACCACAACDEDEBE` (`net14`) is
separated by 2 in steps but not in the flat metric. Negative controls each satisfy every hypothesis
of the theorem they test but one, and fail its conclusion: two disjoint tetrahedra (reachability in
`flatEDist_vtx_le_dist`, connectivity in `coneSeparated_of_flat`, finiteness in
`exists_faceChain_eq`: their vertices are at distance `⊤`), a doubled triangle beside a tetrahedron
(degrees in `face_eq_of_verts_eq`: two face records, one face), a face with a repeated vertex
(distinct vertices in `faceMap_isometry`, `cellMap_isometry` and `area_cell`, whose cell is a
segment of area 0), and the origin, off the surface, at distance `⊤` from a vertex and 0 from
itself.
-/

set_option autoImplicit false

open scoped ENNReal Real unitInterval

namespace FixedSep.FlatTests

open FixedSep Net FixedSep.Tests MeasureTheory

theorem octa_dist_03 : octa.graph.dist 0 3 = 2 := by
  have hadj01 : octa.graph.Adj 0 1 := by decide
  have hadj13 : octa.graph.Adj 1 3 := by decide
  have hle : octa.graph.dist 0 3 ≤ 2 := SimpleGraph.dist_le (.cons hadj01 (.cons hadj13 .nil))
  have hne0 : octa.graph.dist 0 3 ≠ 0 := by
    rw [Ne, SimpleGraph.Reachable.dist_eq_zero_iff (octa_reach0 3)]; decide
  have hne1 : octa.graph.dist 0 3 ≠ 1 := by
    rw [Ne, SimpleGraph.dist_eq_one_iff_adj]; decide
  omega

/-- The two-step chain from `vtx a` to `vtx d` through the midpoint of edge `bc`, in the faces
`(a, b, c)` and `(b, d, c)`. -/
noncomputable def midChain {N : Net} {a b c d : Fin N.V} (h₁ : (a, b, c) ∈ N.faces)
    (h₂ : (b, d, c) ∈ N.faces) : N.FaceChain (N.vtx a) (N.vtx d) :=
  .step (y := midpoint ℝ (N.vtx b) (N.vtx c)) (a, b, c) h₁ (mem_faceSet_vtx (Or.inl rfl))
    (midpoint_mem_faceSet (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
    (.step (b, d, c) h₂ (midpoint_mem_faceSet (Or.inl rfl) (Or.inr (Or.inr rfl)))
      (mem_faceSet_vtx (Or.inr (Or.inl rfl))) (.refl _))

theorem midChain_length {N : Net} {a b c d : Fin N.V} (h₁ : (a, b, c) ∈ N.faces)
    (h₂ : (b, d, c) ∈ N.faces) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hdb : d ≠ b)
    (hcd : c ≠ d) : (midChain h₁ h₂).length = ENNReal.ofReal √3 := by
  rw [midChain, FaceChain.length_step, FaceChain.length_step, FaceChain.length_refl, add_zero,
    edist_dist, edist_dist, dist_vtx_midpoint hab hbc hca, dist_comm,
    dist_vtx_midpoint hdb hbc hcd, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- The octahedron's chain from `vtx 0` to `vtx 3` through the midpoint of edge 12, in the faces
(0,1,2) and (1,3,2). -/
noncomputable def octa_chain03 : octa.FaceChain (octa.vtx 0) (octa.vtx 3) :=
  midChain (b := 1) (c := 2) (by decide) (by decide)

theorem octa_flatEDist_03 : octa.flatEDist (octa.vtx 0) (octa.vtx 3) = ENNReal.ofReal √3 := by
  apply le_antisymm
  · exact (flatEDist_le_length octa_chain03).trans_eq
      (midChain_length _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
  · let g : octa.Amb → ℝ := fun x => √6 / 2 * (x 0 - x 3)
    have hfaces : ∀ f ∈ octa.faces, (f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) ∧
        ((((0 : Fin 6) = f.1 ∨ 0 = f.2.1 ∨ 0 = f.2.2) ∧ (3 : Fin 6) ≠ f.1 ∧ 3 ≠ f.2.1 ∧ 3 ≠ f.2.2) ∨
         (((3 : Fin 6) = f.1 ∨ 3 = f.2.1 ∨ 3 = f.2.2) ∧ (0 : Fin 6) ≠ f.1 ∧ 0 ≠ f.2.1 ∧
           0 ≠ f.2.2)) := by decide
    have h6 : √6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
    have hg : ∀ x y, octa.CoFacial x y → |g x - g y| ≤ dist x y := by
      rintro x y ⟨f, hf, hx, hy⟩
      obtain ⟨hd, hc | hc⟩ := hfaces f hf
      · have hx3 := (faceSet_coords hx).2.2 3 hc.2.1 hc.2.2.1 hc.2.2.2
        have hy3 := (faceSet_coords hy).2.2 3 hc.2.1 hc.2.2.1 hc.2.2.2
        have hq := sq_coord_sub_le hd hx hy hc.1
        rw [← Real.sqrt_sq dist_nonneg]
        apply Real.abs_le_sqrt
        simp only [g, hx3, hy3]
        nlinarith
      · have hx0 := (faceSet_coords hx).2.2 0 hc.2.1 hc.2.2.1 hc.2.2.2
        have hy0 := (faceSet_coords hy).2.2 0 hc.2.1 hc.2.2.1 hc.2.2.2
        have hq := sq_coord_sub_le hd hx hy hc.1
        rw [← Real.sqrt_sq dist_nonneg]
        apply Real.abs_le_sqrt
        simp only [g, hx0, hy0]
        nlinarith
    have hd := le_flatEDist (N := octa) (d := fun x y => ENNReal.ofReal |g x - g y|)
      (fun x => by simp)
      (fun x y z => by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _))
      (fun x y hxy => by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hg x y hxy))
      (octa.vtx 0) (octa.vtx 3)
    have hv : |g (octa.vtx 0) - g (octa.vtx 3)| = √3 := by
      have h30 : (3 : Fin 6) ≠ 0 := by decide
      have h2 : √2 ≠ 0 := by positivity
      have h63 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have e : g (octa.vtx 0) - g (octa.vtx 3) = √3 := by
        simp only [g, vtx, PiLp.single_apply, if_neg h30, if_neg h30.symm, if_true]
        rw [h63]; field_simp; ring
      rw [e, abs_of_pos (by positivity)]
    simpa [hv] using hd

/-- The chain attains the flat distance: a shortest chain. -/
theorem octa_chain03_length : octa_chain03.length = octa.flatEDist (octa.vtx 0) (octa.vtx 3) :=
  (midChain_length _ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    octa_flatEDist_03.symm

theorem octa_edist_03 : edist (octa.vtx 0) (octa.vtx 3) = 1 := edist_vtx (by decide)

theorem octa_flatEDist_01 : octa.flatEDist (octa.vtx 0) (octa.vtx 1) = 1 :=
  flatEDist_vtx_of_adj (by decide)

theorem octa_flatConeSeparated_one : octa.FlatConeSeparated 1 := flatConeSeparated_one octa

theorem octa_not_flatConeSeparated_two : ¬ octa.FlatConeSeparated 2 := by
  intro h
  have h01 := h 0 1 (by decide) (by decide) (by decide)
  rw [octa_flatEDist_01, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h01
  norm_num at h01

theorem octa_coneAngle (v : Fin 6) : octa.coneAngle v = 4 * (π / 3) := by
  rw [coneAngle_eq (by decide : octa.closedOrientedB = true) v]
  have h : octa.deg v = 4 := by revert v; decide
  rw [h]
  norm_num

theorem octa_faces_disjoint : Disjoint (octa.faceSet (0, 1, 2)) (octa.faceSet (4, 3, 5)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨j, hj⟩ := exists_coord_ne_zero hx
  obtain ⟨h1, h2⟩ := faceSet_inter_support hx hy hj
  rcases h1 with rfl | rfl | rfl <;> revert h2 <;> decide

theorem octa_inter_edge :
    octa.faceSet (0, 1, 2) ∩ octa.faceSet (1, 3, 2) = segment ℝ (octa.vtx 1) (octa.vtx 2) :=
  faceSet_inter_eq_segment (by decide)

theorem octa_inter_vertex : octa.faceSet (0, 1, 2) ∩ octa.faceSet (3, 4, 2) = {octa.vtx 2} :=
  faceSet_inter_eq_singleton (by decide)

theorem octa_inter_empty : octa.faceSet (0, 1, 2) ∩ octa.faceSet (4, 3, 5) = ∅ :=
  faceSet_inter_eq_empty (by decide)

/-- With a repeated vertex the face map is not an isometry: `0` and `1` both go to `vtx 0`. -/
theorem octa_faceMap_degenerate : ¬ Isometry (octa.faceMap (0, 0, 1)) := by
  intro h
  have h01 := h.dist_eq 0 1
  rw [faceMap_zero, faceMap_one] at h01
  simp at h01

/-- With a repeated vertex the face map collapses the triangle onto an edge. -/
theorem octa_faceMap_image_degenerate :
    octa.faceMap (0, 0, 1) '' stdTri = segment ℝ (octa.vtx 0) (octa.vtx 1) := by
  rw [faceMap_image_stdTri]
  simp [faceSet, convexHull_pair]

/-- At `T = ∅` both sides of `mem_convexHull_vtx_iff` are false. -/
theorem octa_hull_empty (x : octa.Amb) :
    x ∉ convexHull ℝ (octa.vtx '' ↑(∅ : Finset (Fin octa.V))) ∧
      ¬ ((∀ i, 0 ≤ x i) ∧ ∑ i, x i = (√2)⁻¹ ∧ ∀ j ∉ (∅ : Finset (Fin octa.V)), x j = 0) := by
  refine ⟨by simp, fun ⟨_, hs, hz⟩ => ?_⟩
  have h0 : ∑ i, x i = 0 := Finset.sum_eq_zero fun j _ => hz j (by simp)
  have : (0 : ℝ) < (√2)⁻¹ := by positivity
  linarith

theorem octa_origin_not_mem : (0 : octa.Amb) ∉ octa.surface := by
  intro h
  obtain ⟨f, -, hf⟩ := Set.mem_iUnion₂.1 h
  have hs := (mem_faceSet_iff.1 hf).2.1
  have h0 : ∑ i, (0 : octa.Amb) i = 0 := by simp
  have : (0 : ℝ) < (√2)⁻¹ := by positivity
  linarith

theorem octa_flatEDist_origin : octa.flatEDist 0 (octa.vtx 0) = ⊤ :=
  flatEDist_eq_top_of_not_mem octa_origin_not_mem fun h =>
    octa_origin_not_mem (h ▸ vtx_mem_surface (by decide : octa.closedOrientedB = true) 0)

theorem octa_flatEDist_origin_self : octa.flatEDist 0 0 = 0 := flatEDist_self 0

abbrev twoTetra : Net :=
  { V := 8, faces := [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2),
      (4, 5, 6), (4, 6, 7), (4, 7, 5), (5, 7, 6)] }

theorem twoTetra_closedOriented : twoTetra.ClosedOriented :=
  (by decide : twoTetra.closedOrientedB = true)

theorem twoTetra_not_connectedB : twoTetra.connectedB = false := by decide

theorem twoTetra_not_reachable : ¬ twoTetra.graph.Reachable 0 4 := by
  have hstep : ∀ a c : Fin 8, twoTetra.graph.Adj a c → a.val < 4 → c.val < 4 := by decide
  rintro ⟨p⟩
  have key : ∀ {a b : Fin 8} (q : twoTetra.graph.Walk a b), a.val < 4 → b.val < 4 := by
    intro a b q
    induction q with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (hstep _ _ h ha)
  exact absurd (key p (by decide)) (by decide)

theorem twoTetra_dist_04 : twoTetra.graph.dist 0 4 = 0 :=
  SimpleGraph.dist_eq_zero_of_not_reachable twoTetra_not_reachable

theorem twoTetra_dist_lt_flat :
    (twoTetra.graph.dist 0 4 : ℝ≥0∞) < twoTetra.flatEDist (twoTetra.vtx 0) (twoTetra.vtx 4) := by
  rw [twoTetra_dist_04, Nat.cast_zero]
  exact zero_lt_one.trans_le (one_le_flatEDist_vtx (by decide))

theorem twoTetra_flatConeSeparated_one : twoTetra.FlatConeSeparated 1 :=
  flatConeSeparated_one twoTetra

theorem twoTetra_not_coneSeparated_one : ¬ twoTetra.ConeSeparated 1 := by
  intro h
  have h04 := h 0 4 (by decide) (by decide) (by decide)
  rw [twoTetra_dist_04] at h04
  omega

theorem twoTetra_flatEDist_04 : twoTetra.flatEDist (twoTetra.vtx 0) (twoTetra.vtx 4) = ⊤ :=
  flatEDist_vtx_eq_top twoTetra_not_reachable

/-- The finiteness hypothesis of `exists_faceChain_eq` is needed: every chain has finite length. -/
theorem twoTetra_no_minimizer : ¬ ∃ c : twoTetra.FaceChain (twoTetra.vtx 0) (twoTetra.vtx 4),
    c.length = twoTetra.flatEDist (twoTetra.vtx 0) (twoTetra.vtx 4) := by
  rintro ⟨c, hc⟩
  rw [twoTetra_flatEDist_04] at hc
  exact c.length_ne_top hc

abbrev dtriTetra : Net :=
  { V := 7, faces := [(0, 1, 2), (0, 2, 1), (3, 4, 5), (3, 5, 6), (3, 6, 4), (4, 6, 5)] }

theorem dtriTetra_ctrl : dtriTetra.ClosedOriented ∧ (∀ w, dtriTetra.linkCycleB w = true) ∧
    dtriTetra.deg 0 = 2 ∧ ((0, 1, 2) : Fin 7 × Fin 7 × Fin 7) ∈ dtriTetra.faces ∧
    ((0, 2, 1) : Fin 7 × Fin 7 × Fin 7) ∈ dtriTetra.faces ∧
    ({0, 1, 2} : Finset (Fin 7)) = {0, 2, 1} ∧ ((0, 1, 2) : Fin 7 × Fin 7 × Fin 7) ≠ (0, 2, 1) :=
  ⟨(by decide : dtriTetra.closedOrientedB = true), by decide, by decide, by decide, by decide,
    by decide, by decide⟩

theorem dtriTetra_faceSet_eq : dtriTetra.faceSet (0, 1, 2) = dtriTetra.faceSet (0, 2, 1) := by
  have h : verts (N := dtriTetra) (0, 1, 2) = verts (0, 2, 1) := by decide
  rw [faceSet_eq, faceSet_eq, h]

/-- A net whose one face has a repeated vertex: face membership without `ClosedOriented`. -/
abbrev degNet : Net := { V := 2, faces := [(0, 0, 1)] }

theorem degNet_mem : ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2) ∈ degNet.faces := by decide

theorem degNet_cellMap_not_isometry : ¬ Isometry (degNet.cellMap degNet_mem) := by
  intro h
  have h0 : (0 : ℂ) ∈ stdTri := subset_convexHull ℝ _ (by simp)
  have h1 : (1 : ℂ) ∈ stdTri := subset_convexHull ℝ _ (by simp)
  have e : degNet.cellMap degNet_mem ⟨0, h0⟩ = degNet.cellMap degNet_mem ⟨1, h1⟩ := by
    ext1
    show degNet.faceMap (0, 0, 1) 0 = degNet.faceMap (0, 0, 1) 1
    rw [faceMap_zero, faceMap_one]
  exact zero_ne_one (congrArg Subtype.val (h.injective e))

abbrev net14 : Net :=
  { V := 14, faces := [(0,1,2), (0,2,3), (0,3,4), (0,4,1), (1,4,5), (1,5,6), (1,6,7), (1,7,2),
      (2,7,8), (2,8,9), (2,9,3), (3,9,10), (3,10,11), (3,11,4), (4,11,12), (4,12,5), (5,12,6),
      (6,12,13), (6,13,8), (8,13,10), (10,13,12), (10,12,11), (8,10,9), (6,8,7)] }

set_option maxRecDepth 10000 in
theorem net14_isPrimeSixNet : net14.IsPrimeSixNet :=
  ⟨(by decide : net14.closedOrientedB = true), (by decide : net14.sphereLikeB = true),
    (by decide : net14.isPrimeB = true), (by decide : net14.maxDeg ≤ 6)⟩

theorem net14_cone_nonadj : ∀ u v : Fin 14, net14.deg u ≠ 6 → net14.deg v ≠ 6 →
    ¬ net14.graph.Adj u v := by decide

theorem net14_coneSeparated_two : net14.ConeSeparated 2 := by
  intro u v huv hu hv
  have hr := reachable_of_connectedB (isPrimeSixNet_parts net14_isPrimeSixNet).2.1 u v
  have h0 : net14.graph.dist u v ≠ 0 := fun h => huv (hr.dist_eq_zero_iff.1 h)
  have h1 : net14.graph.dist u v ≠ 1 := fun h =>
    net14_cone_nonadj u v hu hv (SimpleGraph.dist_eq_one_iff_adj.1 h)
  omega

theorem net14_flatEDist_07_le :
    net14.flatEDist (net14.vtx 0) (net14.vtx 7) ≤ ENNReal.ofReal √3 :=
  (flatEDist_le_length (midChain (N := net14) (b := 1) (c := 2) (by decide) (by decide))).trans_eq
    (midChain_length _ _ (by decide) (by decide) (by decide) (by decide) (by decide))

theorem net14_not_flatConeSeparated_two : ¬ net14.FlatConeSeparated 2 := by
  intro h
  have h07 := (h 0 7 (by decide) (by decide) (by decide)).trans net14_flatEDist_07_le
  rw [ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg 3)] at h07
  have : √3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

/-! ## Part 2: path length and area -/

/-- An octahedron vertex as a point of the flat surface. -/
noncomputable def octaPt (v : Fin octa.V) : octa.FlatPt :=
  ⟨octa.vtx v, vtx_mem_surface (by decide : octa.closedOrientedB = true) v⟩

/-- The path of `octa_chain03`: straight to the midpoint of edge 12 in face (0,1,2), then straight to
`vtx 3` in face (1,3,2). -/
noncomputable def octa_path03 : Path (octaPt 0) (octaPt 3) :=
  (segPath (f := (0, 1, 2)) (by decide) (mem_faceSet_vtx (v := 0) (Or.inl rfl))
      (midpoint_mem_faceSet (b := 1) (c := 2) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))).trans
    (segPath (f := (1, 3, 2)) (by decide)
      (midpoint_mem_faceSet (b := 1) (c := 2) (Or.inl rfl) (Or.inr (Or.inr rfl)))
      (mem_faceSet_vtx (v := 3) (Or.inr (Or.inl rfl))))

/-- The path of the midpoint chain has length `√3`, the flat distance. -/
theorem octa_path03_pathLength : pathLength octa_path03 = ENNReal.ofReal √3 := by
  apply le_antisymm
  · refine (pathLength_trans_le _ _).trans ((add_le_add (pathLength_segPath_le _ _ _)
      (pathLength_segPath_le _ _ _)).trans (le_of_eq ?_))
    rw [← octa_flatEDist_03, ← octa_chain03_length]
    simp only [octa_chain03, midChain, FaceChain.length_step, FaceChain.length_refl, add_zero]
  · rw [← octa_flatEDist_03]
    exact edist_le_pathLength octa_path03

theorem octa_path03_pathLength_eq_edist : pathLength octa_path03 = edist (octaPt 0) (octaPt 3) :=
  octa_path03_pathLength.trans octa_flatEDist_03.symm

/-- A face with a repeated vertex is a segment, of area 0, not `√3/4`. -/
theorem degNet_area_cell : μHE[2] (degNet.cell (0, 0, 1)) ≠ ENNReal.ofReal (√3 / 4) := by
  let γ := segPath (N := degNet) degNet_mem (mem_faceSet_vtx (v := 0) (Or.inl rfl))
    (mem_faceSet_vtx (v := 1) (Or.inr (Or.inr rfl)))
  have hsub : degNet.cell (0, 0, 1) ⊆ Set.range γ := by
    intro p hp
    have hs : p.pt ∈ segment ℝ (degNet.vtx 0) (degNet.vtx 1) := by
      simpa [cell, faceSet, convexHull_pair] using hp
    rw [segment_eq_image_lineMap] at hs
    obtain ⟨t, ht, e⟩ := hs
    exact ⟨⟨t, ht⟩, FlatPt.ext e⟩
  have hdim : dimH (Set.range γ) < (2 : NNReal) := by
    calc dimH (Set.range γ) ≤ dimH (Set.univ : Set I) := (lipschitzWith_segPath _ _ _).dimH_range_le
      _ = dimH ((Subtype.val : I → ℝ) '' Set.univ) := (isometry_subtype_coe.dimH_image _).symm
      _ ≤ dimH (Set.univ : Set ℝ) := dimH_mono (Set.subset_univ _)
      _ = 1 := Real.dimH_univ
      _ < (2 : NNReal) := by norm_num
  have h0 : (μH[2] : Measure degNet.FlatPt) (degNet.cell (0, 0, 1)) = 0 :=
    measure_mono_null hsub (by simpa using hausdorffMeasure_of_dimH_lt hdim)
  have hE : μHE[2] (degNet.cell (0, 0, 1)) = 0 := by
    rw [Measure.euclideanHausdorffMeasure, Measure.smul_apply]
    simp [h0]
  rw [hE]
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne

end FixedSep.FlatTests
