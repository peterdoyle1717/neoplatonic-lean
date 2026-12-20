import FixedSep.Assembly
import FixedSep.Link

/-!
# The flat metric of a net

Blueprint node B1, part 1 (G1 spec `notes/g1-specs/2026-10-17-fixedsep-flat.md`, §§1 and 6.2–6.7,
audited in two rounds).

* The model: the realization of `N` in `ℝ^V`, vertex `v` at `e_v/√2`, each face the convex hull of
  its vertices (a unit equilateral triangle). A `FaceChain` is a face-labelled chain of points; the
  flat metric `flatEDist` is the infimum of chain lengths (`⊤` if there is no chain), the largest
  pseudometric bounded by the face metrics (`le_flatEDist`). The points of the surface form the
  extended metric space `FlatPt`.
* Cells: a face in barycentric coordinates (`mem_faceSet_iff`); two faces meet exactly in the hull
  of their common vertices (`faceSet_inter`). The face map takes the standard triangle `stdTri ⊂ ℂ`
  onto the face, isometrically when its three vertices are distinct (`faceMap_isometry`). `FlatPt` is
  the disjoint union of triangles glued by equal barycentric coordinates (`glueHomeo`), and the flat
  metric is the largest one making every cell map 1-Lipschitz (`le_edist_of_cells`).
* Distances are `⊤` off the surface and between components (`flatEDist_vtx_eq_top`) and finite on a
  connected net (`flatMetricSpace`). `FlatPt` is compact, and a finite distance is the length of a
  shortest chain, with distinct faces (`exists_faceChain_eq`).
* For a prime 6-net, faces have three distinct vertices and distinct vertex sets
  (`face_eq_of_verts_eq_of_prime`), and the cone angle at `v` is `deg v · π/3` (`coneAngle_eq`).
  Flat distance between vertices is at most the graph distance; distinct vertices are at least 1
  apart, adjacent ones exactly 1.
* Peter's statement with separation in the flat metric (`conjecture_fixedSeparationFlat`) follows from
  the step form and from its three parts; `s₀ = 1` is the statement for every prime 6-net. That the
  surface is a sphere is a target (`FlatSphereTarget`, node B1d).
-/

set_option autoImplicit false

open scoped ENNReal Real

namespace Net

/-- The ambient space `ℝ^V`. -/
abbrev Amb (N : Net) : Type := EuclideanSpace ℝ (Fin N.V)

/-- Vertex `v` at `(1/√2) e_v`. -/
noncomputable def vtx (N : Net) (v : Fin N.V) : N.Amb := EuclideanSpace.single v (√2)⁻¹

/-- The closed face `f`. -/
noncomputable def faceSet (N : Net) (f : Fin N.V × Fin N.V × Fin N.V) : Set N.Amb :=
  convexHull ℝ {N.vtx f.1, N.vtx f.2.1, N.vtx f.2.2}

/-- The surface. -/
def surface (N : Net) : Set N.Amb := ⋃ f ∈ N.faces, N.faceSet f

/-- `x` and `y` lie in a common face. -/
def CoFacial (N : Net) (x y : N.Amb) : Prop := ∃ f ∈ N.faces, x ∈ N.faceSet f ∧ y ∈ N.faceSet f

/-- A face-labelled chain from `x` to `z`: each step names a face of `N` containing both of its
endpoints. -/
inductive FaceChain (N : Net) : N.Amb → N.Amb → Type
  | refl (x : N.Amb) : FaceChain N x x
  | step {x y z : N.Amb} (f : Fin N.V × Fin N.V × Fin N.V) (hf : f ∈ N.faces)
      (hx : x ∈ N.faceSet f) (hy : y ∈ N.faceSet f) (c : FaceChain N y z) : FaceChain N x z

namespace FaceChain

variable {N : Net}

/-- The length of a chain: the sum of the Euclidean lengths of its steps. -/
noncomputable def length {x y : N.Amb} : N.FaceChain x y → ℝ≥0∞
  | refl _ => 0
  | @step _ x' y' _ _ _ _ _ c => edist x' y' + c.length

/-- The faces of a chain, in order (its itinerary). -/
def faces {x y : N.Amb} : N.FaceChain x y → List (Fin N.V × Fin N.V × Fin N.V)
  | refl _ => []
  | step f _ _ _ c => f :: c.faces

/-- Concatenation. -/
def trans {x y z : N.Amb} : N.FaceChain x y → N.FaceChain y z → N.FaceChain x z
  | refl _, d => d
  | step f hf hx hy c, d => step f hf hx hy (c.trans d)

/-- Reversal. -/
def symm {x y : N.Amb} : N.FaceChain x y → N.FaceChain y x
  | refl x => refl x
  | step f hf hx hy c => c.symm.trans (step f hf hy hx (refl _))

@[simp] theorem length_refl (x : N.Amb) : (refl x : N.FaceChain x x).length = 0 := rfl

@[simp] theorem length_step {x y z : N.Amb} (f : Fin N.V × Fin N.V × Fin N.V) (hf : f ∈ N.faces)
    (hx : x ∈ N.faceSet f) (hy : y ∈ N.faceSet f) (c : N.FaceChain y z) :
    (step f hf hx hy c).length = edist x y + c.length := rfl

@[simp] theorem faces_refl (x : N.Amb) : (refl x : N.FaceChain x x).faces = [] := rfl

@[simp] theorem faces_step {x y z : N.Amb} (f : Fin N.V × Fin N.V × Fin N.V) (hf : f ∈ N.faces)
    (hx : x ∈ N.faceSet f) (hy : y ∈ N.faceSet f) (c : N.FaceChain y z) :
    (step f hf hx hy c).faces = f :: c.faces := rfl

theorem length_trans {x y z : N.Amb} (c : N.FaceChain x y) (d : N.FaceChain y z) :
    (c.trans d).length = c.length + d.length := by
  induction c with
  | refl => simp [FaceChain.trans]
  | step f hf hx hy c ih => simp [FaceChain.trans, ih, add_assoc]

theorem faces_trans {x y z : N.Amb} (c : N.FaceChain x y) (d : N.FaceChain y z) :
    (c.trans d).faces = c.faces ++ d.faces := by
  induction c with
  | refl => simp [FaceChain.trans]
  | step f hf hx hy c ih => simp [FaceChain.trans, ih]

theorem length_symm {x y : N.Amb} (c : N.FaceChain x y) : c.symm.length = c.length := by
  induction c with
  | refl => rfl
  | step f hf hx hy c ih =>
    simp only [FaceChain.symm, length_trans, ih, length_step, length_refl, add_zero]
    rw [edist_comm, add_comm]

theorem mem_faces_of_mem {x y : N.Amb} (c : N.FaceChain x y) {f : Fin N.V × Fin N.V × Fin N.V}
    (h : f ∈ c.faces) : f ∈ N.faces := by
  induction c with
  | refl => simp at h
  | step g hg hx hy c ih =>
    simp only [faces_step, List.mem_cons] at h
    rcases h with rfl | h
    · exact hg
    · exact ih h

theorem edist_le_length {x y : N.Amb} (c : N.FaceChain x y) : edist x y ≤ c.length := by
  induction c with
  | refl => simp
  | step f hf hx hy c ih => exact (edist_triangle _ _ _).trans (by rw [length_step]; gcongr)

/-- One step. -/
noncomputable def ofCoFacial {x y : N.Amb} (h : N.CoFacial x y) : N.FaceChain x y :=
  step h.choose h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2 (refl y)

@[simp] theorem length_ofCoFacial {x y : N.Amb} (h : N.CoFacial x y) :
    (ofCoFacial h).length = edist x y := by
  simp [ofCoFacial]

end FaceChain

/-- **The flat metric**: the infimum of the lengths of face-labelled chains (`⊤` if there is
none). -/
noncomputable def flatEDist (N : Net) (x y : N.Amb) : ℝ≥0∞ := ⨅ c : N.FaceChain x y, c.length

variable {N : Net}

theorem CoFacial.symm {x y : N.Amb} (h : N.CoFacial x y) : N.CoFacial y x := by
  obtain ⟨f, hf, hx, hy⟩ := h
  exact ⟨f, hf, hy, hx⟩

theorem flatEDist_le_length {x y : N.Amb} (c : N.FaceChain x y) : N.flatEDist x y ≤ c.length :=
  iInf_le _ c

theorem flatEDist_self (x : N.Amb) : N.flatEDist x x = 0 :=
  le_antisymm ((flatEDist_le_length (.refl x)).trans_eq rfl) (zero_le _)

theorem flatEDist_comm (x y : N.Amb) : N.flatEDist x y = N.flatEDist y x :=
  le_antisymm (le_iInf fun c => (flatEDist_le_length c.symm).trans_eq c.length_symm)
    (le_iInf fun c => (flatEDist_le_length c.symm).trans_eq c.length_symm)

theorem flatEDist_triangle (x y z : N.Amb) :
    N.flatEDist x z ≤ N.flatEDist x y + N.flatEDist y z := by
  unfold flatEDist
  rw [ENNReal.iInf_add]; refine le_iInf fun c => ?_
  rw [ENNReal.add_iInf]; refine le_iInf fun d => ?_
  exact (iInf_le _ (c.trans d)).trans_eq (c.length_trans d)

theorem edist_le_flatEDist (x y : N.Amb) : edist x y ≤ N.flatEDist x y :=
  le_iInf fun c => c.edist_le_length

/-- Each face is isometrically embedded. -/
theorem flatEDist_eq_edist {x y : N.Amb} (h : N.CoFacial x y) : N.flatEDist x y = edist x y :=
  le_antisymm ((flatEDist_le_length (.ofCoFacial h)).trans_eq (FaceChain.length_ofCoFacial h))
    (edist_le_flatEDist x y)

/-- The universal property: `flatEDist` is the largest pseudometric bounded by the Euclidean
distance on co-facial pairs. -/
theorem le_flatEDist {d : N.Amb → N.Amb → ℝ≥0∞} (hself : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (hface : ∀ x y, N.CoFacial x y → d x y ≤ edist x y)
    (x y : N.Amb) : d x y ≤ N.flatEDist x y := by
  refine le_iInf fun c => ?_
  induction c with
  | refl x => simp [hself]
  | step f hf hx hy c ih =>
    rw [FaceChain.length_step]
    exact (htri _ _ _).trans (add_le_add (hface _ _ ⟨f, hf, hx, hy⟩) ih)

/-- A point of the surface; `edist` on `FlatPt` is the flat metric. A structure rather than a
subtype, so that it does not inherit the ambient distance. -/
@[ext] structure FlatPt (N : Net) where
  pt : N.Amb
  mem : pt ∈ N.surface

/-- The flat cone sphere as an extended metric space. -/
noncomputable instance (N : Net) : EMetricSpace N.FlatPt where
  edist p q := N.flatEDist p.pt q.pt
  edist_self p := flatEDist_self p.pt
  edist_comm p q := flatEDist_comm p.pt q.pt
  edist_triangle p q r := flatEDist_triangle p.pt q.pt r.pt
  eq_of_edist_eq_zero {p q} h := by
    have h1 : edist p.pt q.pt = 0 :=
      le_antisymm ((edist_le_flatEDist p.pt q.pt).trans_eq h) (zero_le _)
    exact FlatPt.ext (edist_eq_zero.1 h1)

theorem FlatPt.edist_def (p q : N.FlatPt) : edist p q = N.flatEDist p.pt q.pt := rfl

/-! ## Vertices -/

theorem inner_vtx (a b : Fin N.V) :
    inner ℝ (N.vtx a) (N.vtx b) = if a = b then 1 / 2 else 0 := by
  by_cases h : a = b
  · subst h; simp [vtx]
  · rw [if_neg h]
    simp only [vtx, PiLp.inner_apply, PiLp.single_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h1 h2 <;> simp_all

theorem norm_vtx (v : Fin N.V) : ‖N.vtx v‖ = (√2)⁻¹ := by
  simp [vtx]

theorem dist_vtx {a b : Fin N.V} (h : a ≠ b) : dist (N.vtx a) (N.vtx b) = 1 := by
  have h2 : ‖N.vtx a - N.vtx b‖ ^ 2 = 1 := by
    rw [norm_sub_sq_real, norm_vtx, norm_vtx, inner_vtx, if_neg h]
    have : (√2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [this]; norm_num
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), h2, Real.sqrt_one]

theorem edist_vtx {a b : Fin N.V} (h : a ≠ b) : edist (N.vtx a) (N.vtx b) = 1 := by
  rw [edist_dist, dist_vtx h, ENNReal.ofReal_one]

theorem inner_sub_vtx {a b c : Fin N.V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    inner ℝ (N.vtx b - N.vtx a) (N.vtx c - N.vtx a) = 1 / 2 := by
  simp only [inner_sub_left, inner_sub_right, inner_vtx, if_neg hbc, if_neg hab.symm,
    if_neg hca.symm]
  norm_num

/-- Every corner of every face is `π/3`. -/
theorem angle_vtx {a b c : Fin N.V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    InnerProductGeometry.angle (N.vtx b - N.vtx a) (N.vtx c - N.vtx a) = π / 3 := by
  unfold InnerProductGeometry.angle
  rw [inner_sub_vtx hab hbc hca, ← dist_eq_norm, ← dist_eq_norm, dist_vtx hab.symm, dist_vtx hca,
    show (1 : ℝ) / 2 / (1 * 1) = Real.cos (π / 3) by rw [Real.cos_pi_div_three]; norm_num]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

theorem mem_faceSet_vtx {f : Fin N.V × Fin N.V × Fin N.V} {v : Fin N.V}
    (hv : v = f.1 ∨ v = f.2.1 ∨ v = f.2.2) : N.vtx v ∈ N.faceSet f :=
  subset_convexHull ℝ _ (by rcases hv with rfl | rfl | rfl <;> simp)

/-- The cone angle at `v`: the sum of the corner angles of the faces at `v`. -/
noncomputable def coneAngle (N : Net) (v : Fin N.V) : ℝ :=
  ((N.linkArcs v).map fun e =>
    InnerProductGeometry.angle (N.vtx e.1 - N.vtx v) (N.vtx e.2 - N.vtx v)).sum

/-- The cone points are pairwise at least `s` apart in the flat metric. -/
def FlatConeSeparated (N : Net) (s : ℝ) : Prop :=
  ∀ u v : Fin N.V, u ≠ v → N.deg u ≠ 6 → N.deg v ≠ 6 →
    ENNReal.ofReal s ≤ N.flatEDist (N.vtx u) (N.vtx v)

/-! ## Exact cell structure -/

/-- The vertex set of a face. -/
def verts (f : Fin N.V × Fin N.V × Fin N.V) : Finset (Fin N.V) := {f.1, f.2.1, f.2.2}

/-- The hull of a set of vertices, in coordinates. -/
theorem mem_convexHull_vtx_iff (T : Finset (Fin N.V)) {x : N.Amb} :
    x ∈ convexHull ℝ (N.vtx '' ↑T) ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = (√2)⁻¹ ∧ ∀ j ∉ T, x j = 0 := by
  constructor
  · intro hx
    let S : Set N.Amb := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = (√2)⁻¹ ∧ ∀ j ∉ T, y j = 0}
    have hS : Convex ℝ S := by
      intro y hy z hz s t hs ht hst
      refine ⟨fun i => ?_, ?_, fun j hj => ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg hs (hy.1 i)) (mul_nonneg ht (hz.1 i))
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hy.2.1, hz.2.1]
        rw [← add_mul, hst, one_mul]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy.2.2 j hj, hz.2.2 j hj]
        ring
    have hsub : N.vtx '' ↑T ⊆ S := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨fun i => ?_, ?_, fun j hj => ?_⟩
      · simp only [vtx, PiLp.single_apply]; split_ifs <;> positivity
      · simp [vtx, PiLp.single_apply]
      · have : j ≠ v := fun h => hj (h ▸ hv)
        simp [vtx, this]
    exact convexHull_min hsub hS hx
  · rintro ⟨h0, hs, hT⟩
    have hsumT : ∑ j ∈ T, x j = (√2)⁻¹ := by
      rw [← hs]; exact Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => hT j hj)
    have hw1 : ∑ j ∈ T, √2 * x j = 1 := by
      rw [← Finset.mul_sum, hsumT, mul_inv_cancel₀ (by positivity)]
    have hx : T.centerMass (fun j => √2 * x j) N.vtx = x := by
      rw [Finset.centerMass, hw1, inv_one, one_smul]
      ext i
      simp only [vtx, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, PiLp.ofLp_single, Pi.single_apply]
      by_cases hi : i ∈ T
      · rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd hi h)]
        rw [if_pos rfl]
        field_simp
      · rw [hT i hi]
        exact Finset.sum_eq_zero fun j hj => by
          have : i ≠ j := fun h => hi (h ▸ hj)
          simp [this]
    rw [← hx]
    exact Finset.centerMass_mem_convexHull T
      (fun j _ => mul_nonneg (Real.sqrt_nonneg 2) (h0 j)) (by rw [hw1]; norm_num)
      (fun j hj => Set.mem_image_of_mem _ hj)

theorem faceSet_eq (f : Fin N.V × Fin N.V × Fin N.V) :
    N.faceSet f = convexHull ℝ (N.vtx '' ↑(verts f)) := by
  simp [faceSet, verts, Set.image_insert_eq, Set.image_singleton]

theorem mem_faceSet_iff {f : Fin N.V × Fin N.V × Fin N.V} {x : N.Amb} :
    x ∈ N.faceSet f ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = (√2)⁻¹ ∧ ∀ j ∉ verts f, x j = 0 := by
  rw [faceSet_eq, mem_convexHull_vtx_iff]

/-- Two faces meet exactly in the hull of their common vertices. -/
theorem faceSet_inter (f g : Fin N.V × Fin N.V × Fin N.V) :
    N.faceSet f ∩ N.faceSet g = convexHull ℝ (N.vtx '' ↑(verts f ∩ verts g)) := by
  ext x
  simp only [Set.mem_inter_iff, mem_faceSet_iff, mem_convexHull_vtx_iff, Finset.mem_inter,
    not_and_or]
  constructor
  · rintro ⟨⟨h0, hs, hf⟩, -, -, hg⟩
    exact ⟨h0, hs, fun j hj => hj.elim (hf j) (hg j)⟩
  · rintro ⟨h0, hs, h⟩
    exact ⟨⟨h0, hs, fun j hj => h j (Or.inl hj)⟩, h0, hs, fun j hj => h j (Or.inr hj)⟩

theorem faceSet_inter_eq_empty {f g : Fin N.V × Fin N.V × Fin N.V}
    (h : Disjoint (verts f) (verts g)) : N.faceSet f ∩ N.faceSet g = ∅ := by
  rw [faceSet_inter, Finset.disjoint_iff_inter_eq_empty.1 h]
  simp

theorem faceSet_inter_eq_singleton {f g : Fin N.V × Fin N.V × Fin N.V} {v : Fin N.V}
    (h : verts f ∩ verts g = {v}) : N.faceSet f ∩ N.faceSet g = {N.vtx v} := by
  rw [faceSet_inter, h]
  simp

theorem faceSet_inter_eq_segment {f g : Fin N.V × Fin N.V × Fin N.V} {u v : Fin N.V}
    (h : verts f ∩ verts g = {u, v}) :
    N.faceSet f ∩ N.faceSet g = segment ℝ (N.vtx u) (N.vtx v) := by
  rw [faceSet_inter, h]
  simp [Set.image_insert_eq, convexHull_pair]

/-! ## The standard triangle, face maps, gluing -/

theorem mem_convexHull_three {E : Type*} [AddCommGroup E] [Module ℝ E] {p q r : E} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    a • p + b • q + c • r ∈ convexHull ℝ ({p, q, r} : Set E) := by
  have h := (convex_convexHull ℝ ({p, q, r} : Set E)).sum_mem (t := Finset.univ)
    (w := ![a, b, c]) (z := ![p, q, r]) (by intro i _; fin_cases i <;> simp [ha, hb, hc])
    (by simp [Fin.sum_univ_three, habc])
    (by intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (by simp))
  simpa [Fin.sum_univ_three] using h

/-- The standard unit equilateral triangle, with corners `0`, `1` and `e^{iπ/3}`. -/
def stdTri : Set ℂ := convexHull ℝ {0, 1, ⟨1 / 2, √3 / 2⟩}

theorem mem_stdTri_iff {z : ℂ} :
    z ∈ stdTri ↔ 0 ≤ z.im ∧ z.im ≤ √3 * z.re ∧ z.im ≤ √3 * (1 - z.re) := by
  have h3 : 0 < √3 := by positivity
  constructor
  · intro hz
    let S : Set ℂ := {w | 0 ≤ w.im ∧ w.im ≤ √3 * w.re ∧ w.im ≤ √3 * (1 - w.re)}
    have hS : Convex ℝ S := by
      intro u hu w hw s t hs ht hst
      simp only [S, Set.mem_setOf_eq, Complex.add_re, Complex.add_im, Complex.smul_re,
        Complex.smul_im, smul_eq_mul] at hu hw ⊢
      have e : √3 * s + √3 * t = √3 := by rw [← mul_add, hst, mul_one]
      refine ⟨add_nonneg (mul_nonneg hs hu.1) (mul_nonneg ht hw.1), ?_, ?_⟩
      · nlinarith [mul_le_mul_of_nonneg_left hu.2.1 hs, mul_le_mul_of_nonneg_left hw.2.1 ht]
      · nlinarith [mul_le_mul_of_nonneg_left hu.2.2 hs, mul_le_mul_of_nonneg_left hw.2.2 ht]
    have hsub : ({0, 1, ⟨1 / 2, √3 / 2⟩} : Set ℂ) ⊆ S := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · simp only [S, Set.mem_setOf_eq, Complex.zero_im, Complex.zero_re]; refine ⟨le_rfl, ?_, ?_⟩ <;> nlinarith
      · simp only [S, Set.mem_setOf_eq, Complex.one_im, Complex.one_re]; refine ⟨le_rfl, ?_, ?_⟩ <;> nlinarith
      · simp only [S, Set.mem_setOf_eq]; refine ⟨by positivity, ?_, ?_⟩ <;> nlinarith
    exact convexHull_min hsub hS hz
  · rintro ⟨h1, h2, h4⟩
    have hb : z.im / √3 ≤ z.re := by rw [div_le_iff₀ h3]; linarith
    have ha : z.im / √3 ≤ 1 - z.re := by rw [div_le_iff₀ h3]; linarith
    have hz : z = (1 - z.re - z.im / √3) • (0 : ℂ) + (z.re - z.im / √3) • (1 : ℂ) +
        (2 * z.im / √3) • (⟨1 / 2, √3 / 2⟩ : ℂ) := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, Complex.zero_re, Complex.one_re, smul_eq_mul]
        field_simp
        ring
      · simp only [Complex.add_im, Complex.smul_im, Complex.zero_im, Complex.one_im, smul_eq_mul]
        field_simp
        ring
    rw [hz]
    exact mem_convexHull_three (by linarith) (by linarith) (div_nonneg (by linarith) h3.le)
      (by ring)

/-- The face map of `f`: the standard triangle onto the face, corners `0, 1, e^{iπ/3}` to the
vertices `f.1, f.2.1, f.2.2`, in barycentric coordinates. -/
noncomputable def faceMap (N : Net) (f : Fin N.V × Fin N.V × Fin N.V) (z : ℂ) : N.Amb :=
  (1 - z.re - z.im / √3) • N.vtx f.1 + (z.re - z.im / √3) • N.vtx f.2.1 +
    (2 * z.im / √3) • N.vtx f.2.2

theorem faceMap_zero (f : Fin N.V × Fin N.V × Fin N.V) : N.faceMap f 0 = N.vtx f.1 := by
  simp [faceMap]

theorem faceMap_one (f : Fin N.V × Fin N.V × Fin N.V) : N.faceMap f 1 = N.vtx f.2.1 := by
  simp [faceMap]

theorem faceMap_apex (f : Fin N.V × Fin N.V × Fin N.V) :
    N.faceMap f ⟨1 / 2, √3 / 2⟩ = N.vtx f.2.2 := by
  have h3 : √3 ≠ 0 := by positivity
  have e1 : (1 : ℝ) - 1 / 2 - √3 / 2 / √3 = 0 := by field_simp; ring
  have e2 : (1 : ℝ) / 2 - √3 / 2 / √3 = 0 := by field_simp; ring
  have e3 : 2 * (√3 / 2) / √3 = 1 := by field_simp
  simp only [faceMap, e1, e2, e3, zero_smul, one_smul, zero_add]

theorem faceMap_sub (f : Fin N.V × Fin N.V × Fin N.V) (z w : ℂ) :
    N.faceMap f z - N.faceMap f w =
      ((z.re - w.re) - (z.im - w.im) / √3) • (N.vtx f.2.1 - N.vtx f.1) +
        (2 * (z.im - w.im) / √3) • (N.vtx f.2.2 - N.vtx f.1) := by
  simp only [faceMap]
  module

theorem faceMap_combo (f : Fin N.V × Fin N.V × Fin N.V) (z w : ℂ) {s t : ℝ} (hst : s + t = 1) :
    N.faceMap f (s • z + t • w) = s • N.faceMap f z + t • N.faceMap f w := by
  obtain rfl : t = 1 - s := by linarith
  simp only [faceMap, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul]
  module

/-- For a face with three distinct vertices the face map is an isometry: the difference of two
images is `a • (v₁ − v₀) + b • (v₂ − v₀)` with `a = Δre − Δim/√3`, `b = 2Δim/√3`, and
`a² + ab + b² = Δre² + Δim²`. -/
theorem faceMap_isometry {f : Fin N.V × Fin N.V × Fin N.V} (h₁ : f.1 ≠ f.2.1)
    (h₂ : f.2.1 ≠ f.2.2) (h₃ : f.2.2 ≠ f.1) : Isometry (N.faceMap f) := by
  rw [isometry_iff_dist_eq]
  intro z w
  have ht : ((√3)⁻¹) ^ 2 = 1 / 3 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hu : ‖N.vtx f.2.1 - N.vtx f.1‖ = 1 := by rw [← dist_eq_norm, dist_vtx h₁.symm]
  have hv : ‖N.vtx f.2.2 - N.vtx f.1‖ = 1 := by rw [← dist_eq_norm, dist_vtx h₃]
  have huv := N.inner_sub_vtx h₁ h₂ h₃
  rw [dist_eq_norm, dist_eq_norm, faceMap_sub]
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, real_inner_smul_left, real_inner_smul_right,
    huv, Complex.sq_norm, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, mul_one, sq_abs, Complex.sub_re, Complex.sub_im]
  linear_combination (3 * (z.im - w.im) ^ 2) * ht

/-- The face map takes the standard triangle onto the face (every `f`; repeated vertices
collapse the image). -/
theorem faceMap_image_stdTri (f : Fin N.V × Fin N.V × Fin N.V) :
    N.faceMap f '' stdTri = N.faceSet f := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, h4⟩ := mem_stdTri_iff.1 hz
    have h3 : 0 < √3 := by positivity
    have hb : z.im / √3 ≤ z.re := by rw [div_le_iff₀ h3]; linarith
    have ha : z.im / √3 ≤ 1 - z.re := by rw [div_le_iff₀ h3]; linarith
    exact mem_convexHull_three (by linarith) (by linarith) (div_nonneg (by linarith) h3.le)
      (by ring)
  · refine convexHull_min ?_ ?_
    · have h0 : (0 : ℂ) ∈ stdTri := subset_convexHull ℝ _ (by simp)
      have h1 : (1 : ℂ) ∈ stdTri := subset_convexHull ℝ _ (by simp)
      have h2 : (⟨1 / 2, √3 / 2⟩ : ℂ) ∈ stdTri := subset_convexHull ℝ _ (by simp)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, h0, faceMap_zero f⟩
      · exact ⟨1, h1, faceMap_one f⟩
      · exact ⟨_, h2, faceMap_apex f⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ s t hs ht hst
      exact ⟨s • z + t • w, convex_convexHull ℝ _ hz hw hs ht hst, faceMap_combo f z w hst⟩

theorem faceMap_mem_faceSet (f : Fin N.V × Fin N.V × Fin N.V) {z : ℂ} (hz : z ∈ stdTri) :
    N.faceMap f z ∈ N.faceSet f :=
  faceMap_image_stdTri f ▸ Set.mem_image_of_mem _ hz

/-- The cell of `f`: the points of `FlatPt` in the face `f`. -/
def cell (N : Net) (f : Fin N.V × Fin N.V × Fin N.V) : Set N.FlatPt := {p | p.pt ∈ N.faceSet f}

/-- The face map of a face of `N`, from the standard triangle into `FlatPt`. -/
noncomputable def cellMap (N : Net) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (z : stdTri) : N.FlatPt :=
  ⟨N.faceMap f z, Set.mem_iUnion₂.2 ⟨f, hf, faceMap_mem_faceSet f z.2⟩⟩

theorem edist_cellMap {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (z w : stdTri) :
    edist (N.cellMap hf z) (N.cellMap hf w) = edist (N.faceMap f z) (N.faceMap f w) :=
  flatEDist_eq_edist ⟨f, hf, faceMap_mem_faceSet f z.2, faceMap_mem_faceSet f w.2⟩

theorem range_cellMap {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    Set.range (N.cellMap hf) = N.cell f := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact faceMap_mem_faceSet f z.2
  · intro hp
    have hp' : p.pt ∈ N.faceMap f '' stdTri := (faceMap_image_stdTri f).symm ▸ hp
    obtain ⟨z, hz, hzp⟩ := hp'
    exact ⟨⟨z, hz⟩, FlatPt.ext hzp⟩

theorem continuous_of_edist_le {α β γ : Type*} [TopologicalSpace α] [PseudoEMetricSpace β]
    [PseudoEMetricSpace γ] {F : α → β} {G : α → γ} (hG : Continuous G)
    (h : ∀ x y, edist (F x) (F y) ≤ edist (G x) (G y)) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, EMetric.tendsto_nhds]
  intro ε hε
  filter_upwards [EMetric.tendsto_nhds.1 hG.continuousAt ε hε] with y hy
  exact (h y x).trans_lt hy

theorem continuous_faceMap (f : Fin N.V × Fin N.V × Fin N.V) : Continuous (N.faceMap f) := by
  unfold faceMap
  fun_prop

theorem continuous_cellMap {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    Continuous (N.cellMap hf) :=
  continuous_of_edist_le ((continuous_faceMap f).comp continuous_subtype_val)
    fun z w => (edist_cellMap hf z w).le

theorem isCompact_stdTri : IsCompact stdTri := by
  unfold stdTri
  exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.toFinite _)

instance : CompactSpace stdTri := isCompact_iff_compactSpace.1 isCompact_stdTri

/-- The disjoint union of the standard triangles, one for each face. -/
abbrev FacePt (N : Net) : Type := Σ _f : {f // f ∈ N.faces}, stdTri

/-- The coefficient of vertex `v` in a point of the disjoint union, as a formal barycentric
combination of the vertices of `N`. -/
noncomputable def baryAt (N : Net) (p : N.FacePt) (v : Fin N.V) : ℝ :=
  (if v = p.1.1.1 then 1 - (p.2 : ℂ).re - (p.2 : ℂ).im / √3 else 0) +
  (if v = p.1.1.2.1 then (p.2 : ℂ).re - (p.2 : ℂ).im / √3 else 0) +
  (if v = p.1.1.2.2 then 2 * (p.2 : ℂ).im / √3 else 0)

/-- The gluing: two points are identified when they are the same combination of vertices. -/
def glueRel (N : Net) (p q : N.FacePt) : Prop := N.baryAt p = N.baryAt q

theorem faceMap_apply {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) {z : ℂ}
    (hz : z ∈ stdTri) (v : Fin N.V) :
    N.faceMap f z v = (√2)⁻¹ * N.baryAt ⟨⟨f, hf⟩, ⟨z, hz⟩⟩ v := by
  simp only [faceMap, baryAt, vtx, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul]
  split_ifs <;> ring

theorem glueRel_iff (p q : N.FacePt) :
    N.glueRel p q ↔ N.cellMap p.1.2 p.2 = N.cellMap q.1.2 q.2 := by
  obtain ⟨⟨f, hf⟩, ⟨z, hz⟩⟩ := p
  obtain ⟨⟨g, hg⟩, ⟨w, hw⟩⟩ := q
  have hc : ∀ {a b : N.FlatPt}, a = b ↔ a.pt = b.pt := fun {a b} =>
    ⟨fun h => h ▸ rfl, FlatPt.ext⟩
  rw [hc]
  change N.baryAt _ = N.baryAt _ ↔ N.faceMap f z = N.faceMap g w
  constructor
  · intro h
    ext v
    rw [faceMap_apply hf hz, faceMap_apply hg hw, h]
  · intro h
    funext v
    have hv := congrArg (fun x : N.Amb => x v) h
    simp only [faceMap_apply hf hz, faceMap_apply hg hw] at hv
    exact mul_left_cancel₀ (by positivity) hv

/-- The quotient of the disjoint union of the triangles by the gluing is homeomorphic to the
surface with its flat metric (a continuous bijection from a compact space to a Hausdorff one). -/
noncomputable def glueHomeo (N : Net) : Quot N.glueRel ≃ₜ N.FlatPt :=
  let F : Quot N.glueRel → N.FlatPt :=
    Quot.lift (fun p => N.cellMap p.1.2 p.2) (fun p q h => (glueRel_iff p q).1 h)
  have hF : Function.Bijective F := by
    refine ⟨fun a b hab => ?_, fun p => ?_⟩
    · induction a using Quot.ind
      induction b using Quot.ind
      exact Quot.sound ((glueRel_iff _ _).2 hab)
    · obtain ⟨f, hf, hpf⟩ := Set.mem_iUnion₂.1 p.mem
      have hp' : p.pt ∈ N.faceMap f '' stdTri := (faceMap_image_stdTri f).symm ▸ hpf
      obtain ⟨z, hz, hzp⟩ := hp'
      exact ⟨Quot.mk _ ⟨⟨f, hf⟩, ⟨z, hz⟩⟩, FlatPt.ext hzp⟩
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF)
    (continuous_quot_lift _ (continuous_sigma fun f => continuous_cellMap f.2))

/-! ## Infinite distances, topology, shortest chains -/

theorem FaceChain.length_ne_top {x y : N.Amb} (c : N.FaceChain x y) : c.length ≠ ⊤ := by
  induction c with
  | refl => simp
  | step f hf hx hy c ih => rw [FaceChain.length_step]; exact ENNReal.add_ne_top.2 ⟨edist_ne_top _ _, ih⟩

theorem FaceChain.left_mem_or_eq {x y : N.Amb} (c : N.FaceChain x y) : x ∈ N.surface ∨ x = y := by
  cases c with
  | refl => exact Or.inr rfl
  | step f hf hx hy c => exact Or.inl (Set.mem_iUnion₂.2 ⟨f, hf, hx⟩)

theorem FaceChain.right_mem_or_eq {x y : N.Amb} (c : N.FaceChain x y) : y ∈ N.surface ∨ x = y := by
  induction c with
  | refl => exact Or.inr rfl
  | step f hf hx hy c ih =>
    rcases ih with h | h
    · exact Or.inl h
    · exact Or.inl (h ▸ Set.mem_iUnion₂.2 ⟨f, hf, hy⟩)

/-- Off the surface, a point is at infinite distance from every other point. -/
theorem flatEDist_eq_top_of_not_mem {x y : N.Amb} (hx : x ∉ N.surface) (hxy : x ≠ y) :
    N.flatEDist x y = ⊤ := by
  have : IsEmpty (N.FaceChain x y) := ⟨fun c => hxy (c.left_mem_or_eq.resolve_left hx)⟩
  exact iInf_of_empty _

theorem isCompact_faceSet (f : Fin N.V × Fin N.V × Fin N.V) : IsCompact (N.faceSet f) :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.toFinite _)

theorem isCompact_surface : IsCompact N.surface :=
  (List.finite_toSet N.faces).isCompact_biUnion fun f _ => isCompact_faceSet f

/-- Near each point, every surface point shares a face with it: the faces not containing `x`
form a compact set missing `x`. -/
theorem exists_coFacial_of_dist_lt (x : N.Amb) :
    ∃ δ > 0, ∀ y ∈ N.surface, dist x y < δ → N.CoFacial x y := by
  let B : Set N.Amb := ⋃ f ∈ {f | f ∈ N.faces ∧ x ∉ N.faceSet f}, N.faceSet f
  have hBc : IsCompact B :=
    ((List.finite_toSet N.faces).subset fun f hf => hf.1).isCompact_biUnion
      fun f _ => isCompact_faceSet f
  have hxB : x ∉ B := by
    intro hx
    obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.1 hx
    exact hf.2 hxf
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hBc.isClosed.isOpen_compl x hxB
  refine ⟨δ, hδ, fun y hy hxy => ?_⟩
  obtain ⟨f, hf, hyf⟩ := Set.mem_iUnion₂.1 hy
  by_cases hxf : x ∈ N.faceSet f
  · exact ⟨f, hf, hxf, hyf⟩
  · exact absurd (Set.mem_iUnion₂.2 ⟨f, ⟨hf, hxf⟩, hyf⟩)
      (hball (Metric.mem_ball.2 (by rwa [dist_comm])))

/-- `FlatPt` is homeomorphic to the surface with the ambient topology. -/
noncomputable def toSurface (N : Net) : N.FlatPt ≃ₜ N.surface where
  toFun p := ⟨p.pt, p.mem⟩
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (LipschitzWith.of_edist_le (f := fun p : N.FlatPt => (⟨p.pt, p.mem⟩ : N.surface))
      fun p q => edist_le_flatEDist p.pt q.pt).continuous
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro q₀
    obtain ⟨δ, hδ, hco⟩ := exists_coFacial_of_dist_lt (N := N) q₀.1
    rw [ContinuousAt, EMetric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds q₀ hδ, Metric.eball_mem_nhds q₀ hε] with q hq1 hq2
    have hc : N.CoFacial q₀.1 q.1 := hco q.1 q.2 (by rw [dist_comm]; exact hq1)
    change N.flatEDist q.1 q₀.1 < ε
    rw [flatEDist_eq_edist hc.symm]
    exact hq2

instance (N : Net) : CompactSpace N.FlatPt :=
  haveI : CompactSpace N.surface := isCompact_iff_compactSpace.1 isCompact_surface
  (toSurface N).symm.compactSpace

/-- If `f` is a face of the itinerary of `c`, then `c` passes through a point `w` of `f`, and the
rest of `c` from `w` together with one straight step to `w` is no longer than `c`. -/
theorem FaceChain.exists_tail {y z : N.Amb} (c : N.FaceChain y z)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ c.faces) :
    ∃ w ∈ N.faceSet f, ∃ c₂ : N.FaceChain w z, ∃ l : List (Fin N.V × Fin N.V × Fin N.V),
      edist y w + c₂.length ≤ c.length ∧ c.faces = l ++ f :: c₂.faces := by
  induction c with
  | refl => simp at hf
  | @step a b d g hg ha hb c ih =>
    simp only [faces_step, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact ⟨b, hb, c, [], le_rfl, rfl⟩
    · obtain ⟨w, hw, c₂, l, hle, hfl⟩ := ih hf
      refine ⟨w, hw, c₂, g :: l, ?_, by rw [faces_step, hfl, List.cons_append]⟩
      rw [length_step]
      calc edist a w + c₂.length ≤ edist a b + edist b w + c₂.length := by
            gcongr; exact edist_triangle _ _ _
        _ = edist a b + (edist b w + c₂.length) := add_assoc _ _ _
        _ ≤ edist a b + c.length := by gcongr

/-- A repeated face can be cut out of a chain without making it longer. -/
theorem FaceChain.exists_nodup {x y : N.Amb} (c : N.FaceChain x y) :
    ∃ c' : N.FaceChain x y, c'.length ≤ c.length ∧ c'.faces.Nodup := by
  induction c with
  | refl x => exact ⟨refl x, le_rfl, List.nodup_nil⟩
  | @step a b d g hg ha hb c ih =>
    obtain ⟨c', hc', hnd⟩ := ih
    by_cases hmem : g ∈ c'.faces
    · obtain ⟨w, hw, c₂, l, hle, hfl⟩ := c'.exists_tail hmem
      refine ⟨step g hg ha hw c₂, ?_, ?_⟩
      · rw [length_step, length_step]
        calc edist a w + c₂.length ≤ edist a b + edist b w + c₂.length := by
              gcongr; exact edist_triangle _ _ _
          _ = edist a b + (edist b w + c₂.length) := add_assoc _ _ _
          _ ≤ edist a b + c'.length := by gcongr
          _ ≤ edist a b + c.length := by gcongr
      · rw [faces_step]
        rw [hfl] at hnd
        exact hnd.sublist (List.sublist_append_right l _)
    · refine ⟨step g hg ha hb c', ?_, ?_⟩
      · rw [length_step, length_step]; gcongr
      · rw [faces_step]; exact List.nodup_cons.2 ⟨hmem, hnd⟩

theorem FaceChain.length_faces_le {x y : N.Amb} (c : N.FaceChain x y) (hnd : c.faces.Nodup) :
    c.faces.length ≤ N.faces.length :=
  (hnd.subperm fun _ hf => c.mem_faces_of_mem hf).length_le

/-- The chain of a tuple of points along an itinerary of faces. -/
noncomputable def FaceChain.ofTuple : ∀ {K : ℕ} (φ : Fin K → Fin N.V × Fin N.V × Fin N.V)
    (_ : ∀ i, φ i ∈ N.faces) (p : Fin (K + 1) → N.Amb)
    (_ : ∀ i, p i.castSucc ∈ N.faceSet (φ i) ∧ p i.succ ∈ N.faceSet (φ i)),
    N.FaceChain (p 0) (p (Fin.last K))
  | 0, _, _, p, _ => refl (p 0)
  | _ + 1, φ, hφ, p, hp =>
    step (φ 0) (hφ 0) (hp 0).1 (hp 0).2
      (FaceChain.ofTuple (fun i => φ i.succ) (fun i => hφ i.succ) (fun i => p i.succ)
        (fun i => ⟨(hp i.succ).1, (hp i.succ).2⟩))

theorem FaceChain.length_ofTuple : ∀ {K : ℕ} (φ : Fin K → Fin N.V × Fin N.V × Fin N.V)
    (hφ : ∀ i, φ i ∈ N.faces) (p : Fin (K + 1) → N.Amb)
    (hp : ∀ i, p i.castSucc ∈ N.faceSet (φ i) ∧ p i.succ ∈ N.faceSet (φ i)),
    (FaceChain.ofTuple φ hφ p hp).length = ∑ i : Fin K, edist (p i.castSucc) (p i.succ)
  | 0, _, _, p, _ => by simp [FaceChain.ofTuple]
  | _ + 1, φ, hφ, p, hp => by
    rw [Fin.sum_univ_succ]
    exact congrArg (edist (p 0) (p (Fin.succ 0)) + ·) (FaceChain.length_ofTuple (fun i => φ i.succ)
      (fun i => hφ i.succ) (fun i => p i.succ) (fun i => ⟨(hp i.succ).1, (hp i.succ).2⟩))

/-- A chain with at most `K` faces, padded with zero steps at its end, is a tuple of `K` steps. -/
theorem FaceChain.exists_tuple {x y : N.Amb} (c : N.FaceChain x y) :
    y ∈ N.surface → ∀ {K : ℕ}, c.faces.length ≤ K →
      ∃ φ : Fin K → Fin N.V × Fin N.V × Fin N.V, (∀ i, φ i ∈ N.faces) ∧
        ∃ p : Fin (K + 1) → N.Amb, p 0 = x ∧ p (Fin.last K) = y ∧
          (∀ i, p i.castSucc ∈ N.faceSet (φ i) ∧ p i.succ ∈ N.faceSet (φ i)) ∧
          ∑ i : Fin K, edist (p i.castSucc) (p i.succ) = c.length := by
  induction c with
  | refl x =>
    intro hy K _
    obtain ⟨g, hg, hxg⟩ := Set.mem_iUnion₂.1 hy
    exact ⟨fun _ => g, fun _ => hg, fun _ => x, rfl, rfl, fun _ => ⟨hxg, hxg⟩, by simp⟩
  | @step a b d g hg ha hb c ih =>
    intro hy K hK
    rw [faces_step, List.length_cons] at hK
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    obtain ⟨φ, hφ, p, hp0, hpl, hpm, hpL⟩ := ih hy (K := K') (by omega)
    let φ' : Fin (K' + 1) → Fin N.V × Fin N.V × Fin N.V := Fin.cons g φ
    let p' : Fin (K' + 1 + 1) → N.Amb := Fin.cons a p
    have hφ' : ∀ i, φ' i ∈ N.faces := by
      intro i
      induction i using Fin.cases with
      | zero => exact hg
      | succ j => exact hφ j
    have hp'm : ∀ i, p' i.castSucc ∈ N.faceSet (φ' i) ∧ p' i.succ ∈ N.faceSet (φ' i) := by
      intro i
      induction i using Fin.cases with
      | zero =>
        simp only [p', φ', Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hp0]
        exact ⟨ha, hb⟩
      | succ j =>
        simp only [p', φ', ← Fin.succ_castSucc, Fin.cons_succ]
        exact hpm j
    refine ⟨φ', hφ', p', rfl, ?_, hp'm, ?_⟩
    · simp only [p']
      rw [← Fin.succ_last, Fin.cons_succ, hpl]
    · rw [Fin.sum_univ_succ, length_step]
      simp only [p', Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hp0, ← Fin.succ_castSucc,
        hpL]

/-- Transport of a chain along equalities of its endpoints. -/
def FaceChain.congr {x x' y y' : N.Amb} (hx : x = x') (hy : y = y') (c : N.FaceChain x y) :
    N.FaceChain x' y' :=
  hx ▸ hy ▸ c

@[simp] theorem FaceChain.length_congr {x x' y y' : N.Amb} (hx : x = x') (hy : y = y')
    (c : N.FaceChain x y) : (c.congr hx hy).length = c.length := by
  subst hx hy; rfl

theorem isCompact_tuples {K : ℕ} {φ : Fin K → Fin N.V × Fin N.V × Fin N.V}
    (hφ : ∀ i, φ i ∈ N.faces) {x y : N.Amb} (hx : x ∈ N.surface) :
    IsCompact {p : Fin (K + 1) → N.Amb | p 0 = x ∧ p (Fin.last K) = y ∧
      ∀ i, p i.castSucc ∈ N.faceSet (φ i) ∧ p i.succ ∈ N.faceSet (φ i)} := by
  refine (isCompact_univ_pi fun _ : Fin (K + 1) => isCompact_surface (N := N)).of_isClosed_subset
    ?_ ?_
  · have e : {p : Fin (K + 1) → N.Amb | p 0 = x ∧ p (Fin.last K) = y ∧
        ∀ i, p i.castSucc ∈ N.faceSet (φ i) ∧ p i.succ ∈ N.faceSet (φ i)} =
        {p | p 0 = x} ∩ ({p | p (Fin.last K) = y} ∩ ⋂ i, ((fun p => p i.castSucc) ⁻¹' N.faceSet (φ i) ∩
          (fun p => p i.succ) ⁻¹' N.faceSet (φ i))) := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    rw [e]
    exact (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_eq (continuous_apply _) continuous_const).inter (isClosed_iInter fun i =>
        ((isCompact_faceSet (φ i)).isClosed.preimage
          (show Continuous fun p : Fin (K + 1) → N.Amb => p i.castSucc from continuous_apply _)).inter
          ((isCompact_faceSet (φ i)).isClosed.preimage
            (show Continuous fun p : Fin (K + 1) → N.Amb => p i.succ from continuous_apply _))))
  · rintro p ⟨hp0, -, hpm⟩ j -
    induction j using Fin.cases with
    | zero => rw [hp0]; exact hx
    | succ i => exact Set.mem_iUnion₂.2 ⟨φ i, hφ i, (hpm i).2⟩

theorem continuous_tupleLength (K : ℕ) :
    Continuous fun p : Fin (K + 1) → N.Amb => ∑ i : Fin K, edist (p i.castSucc) (p i.succ) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i.castSucc).edist (continuous_apply i.succ)

/-- **Finite flat distances are attained** by chains with no repeated face: finitely many
itineraries, and for each a compact set of tuples on which the length is continuous. -/
theorem exists_faceChain_eq {x y : N.Amb} (h : N.flatEDist x y ≠ ⊤) :
    ∃ c : N.FaceChain x y, c.length = N.flatEDist x y ∧ c.faces.Nodup := by
  classical
  suffices hs : ∃ c : N.FaceChain x y, c.length ≤ N.flatEDist x y by
    obtain ⟨c, hc⟩ := hs
    obtain ⟨c', hc', hnd⟩ := c.exists_nodup
    exact ⟨c', le_antisymm (hc'.trans hc) (flatEDist_le_length c'), hnd⟩
  by_cases hxy : x = y
  · subst hxy
    exact ⟨.refl x, by simp⟩
  obtain ⟨c₀⟩ : Nonempty (N.FaceChain x y) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact h (iInf_of_empty _)
  have hy : y ∈ N.surface := c₀.right_mem_or_eq.resolve_right hxy
  have hx : x ∈ N.surface := c₀.left_mem_or_eq.resolve_right hxy
  obtain ⟨K, hK⟩ : ∃ K, K = N.faces.length := ⟨_, rfl⟩
  let S : (Fin K → Fin N.V × Fin N.V × Fin N.V) → Set (Fin (K + 1) → N.Amb) := fun φ =>
    {p | p 0 = x ∧ p (Fin.last K) = y ∧
      ∀ i, p i.castSucc ∈ N.faceSet (φ i) ∧ p i.succ ∈ N.faceSet (φ i)}
  let L : (Fin (K + 1) → N.Amb) → ℝ≥0∞ := fun p => ∑ i : Fin K, edist (p i.castSucc) (p i.succ)
  have hB : ∀ c : N.FaceChain x y, ∃ φ, (∀ i, φ i ∈ N.faces) ∧ ∃ p ∈ S φ, L p ≤ c.length := by
    intro c
    obtain ⟨c', hc', hnd⟩ := c.exists_nodup
    obtain ⟨φ, hφ, p, hp0, hpl, hpm, hpL⟩ := c'.exists_tuple hy (hK ▸ c'.length_faces_le hnd)
    exact ⟨φ, hφ, p, ⟨hp0, hpl, hpm⟩, hpL.le.trans hc'⟩
  let Φ : Finset (Fin K → Fin N.V × Fin N.V × Fin N.V) :=
    Finset.univ.filter fun φ => (∀ i, φ i ∈ N.faces) ∧ (S φ).Nonempty
  have hmemΦ : ∀ φ, φ ∈ Φ ↔ (∀ i, φ i ∈ N.faces) ∧ (S φ).Nonempty := fun φ => by
    simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmin : ∀ φ ∈ Φ, ∃ p ∈ S φ, IsMinOn L (S φ) p := by
    intro φ hφ
    rw [hmemΦ] at hφ
    exact (isCompact_tuples hφ.1 hx).exists_isMinOn hφ.2
      (continuous_tupleLength (N := N) K).continuousOn
  choose! pm hpmS hpmMin using hmin
  have hΦ : Φ.Nonempty := by
    obtain ⟨φ, hφ, p, hp, -⟩ := hB c₀
    exact ⟨φ, (hmemΦ φ).2 ⟨hφ, p, hp⟩⟩
  obtain ⟨φ₀, hφ₀, hφmin⟩ := Φ.exists_min_image (fun φ => L (pm φ)) hΦ
  obtain ⟨hp0, hpl, hpm⟩ := hpmS φ₀ hφ₀
  have key : L (pm φ₀) ≤ N.flatEDist x y := by
    refine le_iInf fun c => ?_
    obtain ⟨φ, hφ, p, hp, hpc⟩ := hB c
    have hφΦ : φ ∈ Φ := (hmemΦ φ).2 ⟨hφ, p, hp⟩
    exact (hφmin φ hφΦ).trans ((hpmMin φ hφΦ hp).trans hpc)
  refine ⟨(FaceChain.ofTuple φ₀ ((hmemΦ φ₀).1 hφ₀).1 (pm φ₀) hpm).congr hp0 hpl, ?_⟩
  rw [FaceChain.length_congr, FaceChain.length_ofTuple]
  exact key

end Net

namespace FixedSep

open Net

variable {N : Net}

/-- Coordinates of the points of a face. -/
theorem faceSet_coords {f : Fin N.V × Fin N.V × Fin N.V} {x : N.Amb} (hx : x ∈ N.faceSet f) :
    (∀ i, 0 ≤ x i) ∧ (∑ i, x i = (√2)⁻¹) ∧
      ∀ j, j ≠ f.1 → j ≠ f.2.1 → j ≠ f.2.2 → x j = 0 := by
  obtain ⟨h0, hs, hj⟩ := mem_faceSet_iff.1 hx
  exact ⟨h0, hs, fun j h1 h2 h3 => hj j (by simp [verts, h1, h2, h3])⟩

/-- The cone angle at `v` is `deg v · π/3`. -/
theorem coneAngle_eq (hN : N.ClosedOriented) (v : Fin N.V) :
    N.coneAngle v = N.deg v * (π / 3) := by
  unfold Net.coneAngle
  have hc : ∀ e ∈ N.linkArcs v,
      InnerProductGeometry.angle (N.vtx e.1 - N.vtx v) (N.vtx e.2 - N.vtx v) = π / 3 := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := ne_of_mem_linkArcs hN he
    exact angle_vtx h1 h2 h3
  rw [List.map_congr_left hc, List.map_const', List.sum_replicate, length_linkArcs hN,
    nsmul_eq_mul]

theorem coFacial_of_mem_dedges {a b : Fin N.V} (h : (a, b) ∈ N.dedges) :
    N.CoFacial (N.vtx a) (N.vtx b) := by
  unfold Net.dedges at h
  simp only [List.mem_flatMap, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  obtain ⟨f, hf, h⟩ := h
  refine ⟨f, hf, mem_faceSet_vtx ?_, mem_faceSet_vtx ?_⟩ <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem coFacial_of_adj {a b : Fin N.V} (h : N.graph.Adj a b) :
    N.CoFacial (N.vtx a) (N.vtx b) := by
  obtain ⟨-, h⟩ := (graph_adj_iff_adjB N a b).1 h
  unfold Net.adjB at h
  simp only [Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact coFacial_of_mem_dedges h
  · exact (coFacial_of_mem_dedges h).symm

/-- The chain of a walk in the graph: one step along each edge. -/
noncomputable def _root_.Net.FaceChain.ofWalk {u v : Fin N.V} :
    N.graph.Walk u v → N.FaceChain (N.vtx u) (N.vtx v)
  | .nil => .refl _
  | .cons h p => .step (coFacial_of_adj h).choose (coFacial_of_adj h).choose_spec.1
      (coFacial_of_adj h).choose_spec.2.1 (coFacial_of_adj h).choose_spec.2.2
      (Net.FaceChain.ofWalk p)

theorem _root_.Net.FaceChain.length_ofWalk {u v : Fin N.V} (p : N.graph.Walk u v) :
    (Net.FaceChain.ofWalk p).length = p.length := by
  induction p with
  | nil => simp [Net.FaceChain.ofWalk]
  | cons h p ih =>
    rw [Net.FaceChain.ofWalk, FaceChain.length_step, ih, edist_vtx h.ne,
      SimpleGraph.Walk.length_cons]
    push_cast
    ring

/-- Flat distance between vertices is at most the number of steps. -/
theorem flatEDist_vtx_le_dist {u v : Fin N.V} (h : N.graph.Reachable u v) :
    N.flatEDist (N.vtx u) (N.vtx v) ≤ N.graph.dist u v := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  rw [← hp, ← Net.FaceChain.length_ofWalk p]
  exact flatEDist_le_length _

theorem reachable_of_connectedB (hC : N.connectedB = true) (u v : Fin N.V) :
    N.graph.Reachable u v := by
  classical
  have h := eq_univ_of_adj_closed (N := N) hC (s := Finset.univ.filter (N.graph.Reachable u))
    ⟨u, by simp⟩ (by
      intro w w' hw hww'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      by_cases he : w = w'
      · exact he ▸ hw
      · exact hw.trans (SimpleGraph.Adj.reachable ((graph_adj_iff_adjB N w w').2 ⟨he, hww'⟩)))
  have hv : v ∈ Finset.univ.filter (N.graph.Reachable u) := by
    rw [h]; exact Finset.mem_univ v
  simpa using hv

/-- Distinct vertices are at least 1 apart. -/
theorem one_le_flatEDist_vtx {u v : Fin N.V} (h : u ≠ v) : 1 ≤ N.flatEDist (N.vtx u) (N.vtx v) :=
  (edist_vtx h).symm.le.trans (edist_le_flatEDist _ _)

theorem flatEDist_vtx_of_adj {u v : Fin N.V} (h : N.graph.Adj u v) :
    N.flatEDist (N.vtx u) (N.vtx v) = 1 := by
  rw [flatEDist_eq_edist (coFacial_of_adj h), edist_vtx h.ne]

/-- Separation in the flat metric implies the same separation in steps. -/
theorem coneSeparated_of_flat (hC : N.connectedB = true) {S : ℕ}
    (h : N.FlatConeSeparated S) : N.ConeSeparated S := by
  intro u v huv hu hv
  have h1 := (h u v huv hu hv).trans (flatEDist_vtx_le_dist (reachable_of_connectedB hC u v))
  rw [ENNReal.ofReal_natCast] at h1
  exact_mod_cast h1

/-- **The fixed-separation theorem, as Peter stated it** (target): there is an absolute `s₀`
such that every prime 6-net whose cone points are pairwise at least `s₀` apart, in the flat
metric with unit equilateral faces, has a strictly convex decorated equilateral ideal
realization, the only convex one. -/
def conjecture_fixedSeparationFlat : Prop :=
  ∃ s₀ : ℝ, ∀ N : Net, N.IsPrimeSixNet → N.FlatConeSeparated s₀ → IdealExistence N

/-- The same with nondegeneracy (target). -/
def conjecture_fixedSeparationFlatNondeg : Prop :=
  ∃ s₀ : ℝ, ∀ N : Net, N.IsPrimeSixNet → N.FlatConeSeparated s₀ → IdealExistenceNondeg N

/-- Existence for flat-separated nets (target): the existence part of the proof, §2. -/
def SeparatedExistenceFlatTarget : Prop :=
  ∃ s₀ : ℝ, ∀ N : Net, N.IsPrimeSixNet → N.FlatConeSeparated s₀ →
    ∃ R : IdealRealization N, StrictlyConvex R

theorem flatTarget_of_graphTarget (h : conjecture_fixedSeparation) : conjecture_fixedSeparationFlat := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, fun N hN hsep => hS N hN (coneSeparated_of_flat ((isPrimeSixNet_parts hN).2.1) hsep)⟩

theorem separatedExistenceFlat_of_graph (h : SeparatedExistenceTarget) :
    SeparatedExistenceFlatTarget := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, fun N hN hsep => hS N hN (coneSeparated_of_flat ((isPrimeSixNet_parts hN).2.1) hsep)⟩

/-- **The fixed-separation theorem in the flat metric from its three parts.** -/
theorem fixedSeparationFlat_of_parts (hE : SeparatedExistenceFlatTarget)
    (hW : conjecture_weakToStrict) (hU : conjecture_strictUniqueness) : conjecture_fixedSeparationFlat := by
  obtain ⟨s₀, hS⟩ := hE
  refine ⟨s₀, fun N hN hsep => ?_⟩
  obtain ⟨R, hR⟩ := hS N hN hsep
  exact idealExistence_of_strictlyConvex hW hU hN hR

/-- On a face, a coordinate changes by at most `√(2/3)` times the distance. -/
theorem sq_coord_sub_le {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) {x y : N.Amb}
    (hx : x ∈ N.faceSet f) (hy : y ∈ N.faceSet f) {i : Fin N.V}
    (hi : i = f.1 ∨ i = f.2.1 ∨ i = f.2.2) : 3 * (x i - y i) ^ 2 ≤ 2 * dist x y ^ 2 := by
  obtain ⟨-, hxs, hx0⟩ := faceSet_coords hx
  obtain ⟨-, hys, hy0⟩ := faceSet_coords hy
  obtain ⟨h1, h2, h3⟩ := hf
  let T : Finset (Fin N.V) := {f.1, f.2.1, f.2.2}
  have hT : ∀ j, j ∉ T → x j - y j = 0 := by
    intro j hj
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [hx0 j hj.1 hj.2.1 hj.2.2, hy0 j hj.1 hj.2.1 hj.2.2, sub_zero]
  have hsum3 : ∀ g : Fin N.V → ℝ, ∑ j ∈ T, g j = g f.1 + g f.2.1 + g f.2.2 := by
    intro g
    rw [Finset.sum_insert (by simp [h1, h3.symm]), Finset.sum_pair h2, add_assoc]
  have hs : (x f.1 - y f.1) + (x f.2.1 - y f.2.1) + (x f.2.2 - y f.2.2) = 0 := by
    have h0 : ∑ j, (x j - y j) = 0 := by rw [Finset.sum_sub_distrib, hxs, hys, sub_self]
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => hT j hj), hsum3] at h0
    exact h0
  have hn : dist x y ^ 2 = (x f.1 - y f.1) ^ 2 + (x f.2.1 - y f.2.1) ^ 2 +
      (x f.2.2 - y f.2.2) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp only [Real.dist_eq, sq_abs]
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => by rw [hT j hj]; ring), hsum3]
  rw [hn]
  have hp : x f.1 - y f.1 = -(x f.2.1 - y f.2.1) - (x f.2.2 - y f.2.2) := by linarith
  rcases hi with hi | hi | hi <;> rw [hi, hp] <;>
    nlinarith [sq_nonneg ((x f.2.1 - y f.2.1) - (x f.2.2 - y f.2.2)),
      sq_nonneg ((x f.2.1 - y f.2.1) + 2 * (x f.2.2 - y f.2.2)),
      sq_nonneg (2 * (x f.2.1 - y f.2.1) + (x f.2.2 - y f.2.2))]

theorem midpoint_mem_faceSet {f : Fin N.V × Fin N.V × Fin N.V} {b c : Fin N.V}
    (hb : b = f.1 ∨ b = f.2.1 ∨ b = f.2.2) (hc : c = f.1 ∨ c = f.2.1 ∨ c = f.2.2) :
    midpoint ℝ (N.vtx b) (N.vtx c) ∈ N.faceSet f :=
  segment_subset_convexHull (by rcases hb with rfl | rfl | rfl <;> simp)
    (by rcases hc with rfl | rfl | rfl <;> simp) (midpoint_mem_segment _ _)

theorem dist_vtx_midpoint {a b c : Fin N.V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    dist (N.vtx a) (midpoint ℝ (N.vtx b) (N.vtx c)) = √3 / 2 := by
  have hm : midpoint ℝ (N.vtx b) (N.vtx c) = (1 / 2 : ℝ) • N.vtx b + (1 / 2 : ℝ) • N.vtx c := by
    rw [midpoint_eq_smul_add, smul_add, invOf_eq_inv, one_div]
  have hc2 : (√2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2 : dist (N.vtx a) (midpoint ℝ (N.vtx b) (N.vtx c)) ^ 2 = 3 / 4 := by
    rw [dist_eq_norm, hm, norm_sub_sq_real, norm_add_sq_real, inner_add_right, inner_smul_right,
      inner_smul_right, inner_smul_left, inner_smul_right, norm_smul, norm_smul, norm_vtx, norm_vtx,
      norm_vtx, inner_vtx, inner_vtx, inner_vtx, if_neg hab, if_neg hca.symm, if_neg hbc]
    simp only [Real.norm_eq_abs, mul_pow, hc2]
    norm_num
  rw [← Real.sqrt_sq dist_nonneg, h2, Real.sqrt_div (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Two faces on the same three vertices are equal (closed oriented, one-cycle links, degrees
at least 3). -/
theorem face_eq_of_verts_eq (hN : N.ClosedOriented) (hL : ∀ w, N.linkCycleB w = true)
    (h3 : ∀ v, 3 ≤ N.deg v) {f g : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (hg : g ∈ N.faces)
    (h : ({f.1, f.2.1, f.2.2} : Finset (Fin N.V)) = {g.1, g.2.1, g.2.2}) : f = g := by
  obtain ⟨a, b, c⟩ := f
  have hbcf : (b, c) ∈ N.linkArcs a := (mem_linkArcs_iff hN).2 (Or.inl hf)
  have ha : a ∈ ({g.1, g.2.1, g.2.2} : Finset (Fin N.V)) := by rw [← h]; simp
  obtain ⟨x, y, hrot⟩ : ∃ x y, N.rotAt a g = some (x, y) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    unfold Net.rotAt
    by_cases h0 : g.1 = a
    · exact ⟨_, _, by rw [if_pos h0]⟩
    · by_cases h1 : g.2.1 = a
      · exact ⟨_, _, by rw [if_neg h0, if_pos h1]⟩
      · have h2 : g.2.2 = a := by
          rcases ha with ha | ha | ha
          · exact absurd ha.symm h0
          · exact absurd ha.symm h1
          · exact ha.symm
        exact ⟨_, _, by rw [if_neg h0, if_neg h1, if_pos h2]⟩
  have hxy : (x, y) ∈ N.linkArcs a := List.mem_filterMap.2 ⟨g, hg, hrot⟩
  obtain ⟨hax, hxy', hya⟩ := ne_of_mem_linkArcs hN hxy
  have hg' := rotAt_eq_some hrot
  have hxv : x ∈ ({a, b, c} : Finset (Fin N.V)) := by
    rw [h]; rcases hg' with rfl | rfl | rfl <;> simp
  have hyv : y ∈ ({a, b, c} : Finset (Fin N.V)) := by
    rw [h]; rcases hg' with rfl | rfl | rfl <;> simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxv hyv
  rcases hxv with hx | hx | hx
  · exact absurd hx.symm hax
  · have hy : y = c := by
      rcases hyv with hy | hy | hy
      · exact absurd hy hya
      · exact absurd (hx.trans hy.symm) hxy'
      · exact hy
    subst hx hy
    exact face_eq_of_dedge hN hf hg (d := (x, y)) (by simp)
      (by rcases hg' with rfl | rfl | rfl <;> simp)
  · have hy : y = b := by
      rcases hyv with hy | hy | hy
      · exact absurd hy hya
      · exact hy
      · exact absurd (hx.trans hy.symm) hxy'
    subst hx hy
    exfalso
    have hsub : ((N.linkArcs a).map Prod.fst).toFinset ⊆ {y, x} := by
      intro z hz
      simp only [List.mem_toFinset, List.mem_map] at hz
      obtain ⟨⟨z', w⟩, hzw, rfl⟩ := hz
      rcases start_eq_of_two_cycle hN (hL a) hbcf hxy hzw with h' | h' <;> simp [h']
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (starts_nodup hN a), List.length_map,
      length_linkArcs hN] at hcard
    have h2 : ({y, x} : Finset (Fin N.V)).card ≤ 2 := Finset.card_le_two
    have := h3 a
    omega

/-- Every vertex lies on the surface. -/
theorem vtx_mem_surface (hN : N.ClosedOriented) (v : Fin N.V) : N.vtx v ∈ N.surface := by
  have h : N.closedOrientedB = true := hN
  unfold Net.closedOrientedB at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨e, he, hev⟩ := h.2 v (List.mem_finRange v)
  simp only [Net.dedges, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at he
  obtain ⟨f, hf, he⟩ := he
  refine Set.mem_iUnion₂.2 ⟨f, hf, N.mem_faceSet_vtx ?_⟩
  subst hev
  rcases he with rfl | rfl | rfl <;> simp

theorem exists_coord_ne_zero {f : Fin N.V × Fin N.V × Fin N.V} {x : N.Amb}
    (hx : x ∈ N.faceSet f) : ∃ j, x j ≠ 0 := by
  by_contra h
  push Not at h
  have hs := (faceSet_coords hx).2.1
  simp only [h, Finset.sum_const_zero] at hs
  exact absurd hs.symm (by positivity)

/-- A point of two faces is supported on their common vertices. -/
theorem faceSet_inter_support {f g : Fin N.V × Fin N.V × Fin N.V} {x : N.Amb}
    (hf : x ∈ N.faceSet f) (hg : x ∈ N.faceSet g) {j : Fin N.V} (hj : x j ≠ 0) :
    (j = f.1 ∨ j = f.2.1 ∨ j = f.2.2) ∧ (j = g.1 ∨ j = g.2.1 ∨ j = g.2.2) := by
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    exact hj ((faceSet_coords hf).2.2 j h.1 h.2.1 h.2.2)
  · by_contra h
    push Not at h
    exact hj ((faceSet_coords hg).2.2 j h.1 h.2.1 h.2.2)

/-- In a prime 6-net, faces with the same vertices are equal. -/
theorem face_eq_of_verts_eq_of_prime (h : N.IsPrimeSixNet) {f g : Fin N.V × Fin N.V × Fin N.V}
    (hf : f ∈ N.faces) (hg : g ∈ N.faces)
    (hfg : ({f.1, f.2.1, f.2.2} : Finset (Fin N.V)) = {g.1, g.2.1, g.2.2}) : f = g := by
  obtain ⟨hN, hC, hL, -, -, -⟩ := isPrimeSixNet_parts h
  exact face_eq_of_verts_eq hN hL (three_le_deg hN hC hL) hf hg hfg

/-- On a connected net, surface points are at finite distance. -/
theorem flatEDist_lt_top (hC : N.connectedB = true) {x y : N.Amb} (hx : x ∈ N.surface)
    (hy : y ∈ N.surface) : N.flatEDist x y < ⊤ := by
  obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨g, hg, hyg⟩ := Set.mem_iUnion₂.1 hy
  have h1 : N.flatEDist x (N.vtx f.1) < ⊤ := by
    rw [flatEDist_eq_edist ⟨f, hf, hxf, N.mem_faceSet_vtx (Or.inl rfl)⟩]
    exact edist_lt_top _ _
  have h2 : N.flatEDist (N.vtx f.1) (N.vtx g.1) < ⊤ :=
    (flatEDist_vtx_le_dist (reachable_of_connectedB hC _ _)).trans_lt (by simp)
  have h3 : N.flatEDist (N.vtx g.1) y < ⊤ := by
    rw [flatEDist_eq_edist ⟨g, hg, N.mem_faceSet_vtx (Or.inl rfl), hyg⟩]
    exact edist_lt_top _ _
  exact (flatEDist_triangle x (N.vtx g.1) y).trans_lt (ENNReal.add_lt_top.2
    ⟨(flatEDist_triangle x (N.vtx f.1) (N.vtx g.1)).trans_lt (ENNReal.add_lt_top.2 ⟨h1, h2⟩), h3⟩)

theorem flatNondegTarget_of_graphNondegTarget (h : conjecture_fixedSeparationNondeg) :
    conjecture_fixedSeparationFlatNondeg := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, fun N hN hsep => hS N hN (coneSeparated_of_flat (isPrimeSixNet_parts hN).2.1 hsep)⟩

theorem fixedSeparationFlatNondeg_of_parts (hE : SeparatedExistenceFlatTarget)
    (hW : conjecture_weakToStrict) (hU : conjecture_strictUniqueness) (hD : StrictNondegTarget) :
    conjecture_fixedSeparationFlatNondeg := by
  obtain ⟨s₀, hS⟩ := hE
  refine ⟨s₀, fun N hN hsep => ?_⟩
  obtain ⟨R, hR⟩ := hS N hN hsep
  exact ⟨R, hR, hD N hN R hR, fun R' hR' => hU N hN R R' hR (hW N hN R' hR')⟩

/-- Every net is flat-separated by 1. -/
theorem flatConeSeparated_one (N : Net) : N.FlatConeSeparated 1 := by
  intro u v huv _ _
  rw [ENNReal.ofReal_one]
  exact one_le_flatEDist_vtx huv

/-- In the flat form, `s₀ = 1` is the statement for every prime 6-net. -/
theorem allPrimeSixNets_iff_flat_one : conjecture_allPrimeSixNets ↔
    ∀ N : Net, N.IsPrimeSixNet → N.FlatConeSeparated 1 → IdealExistence N :=
  ⟨fun h N hN _ => h N hN, fun h N hN => h N hN (flatConeSeparated_one N)⟩

/-- In a prime 6-net two distinct faces share at most two vertices. -/
theorem card_verts_inter_le_two (h : N.IsPrimeSixNet) {f g : Fin N.V × Fin N.V × Fin N.V}
    (hf : f ∈ N.faces) (hg : g ∈ N.faces) (hfg : f ≠ g) : (verts f ∩ verts g).card ≤ 2 := by
  by_contra hc
  push Not at hc
  have h3 : ∀ e : Fin N.V × Fin N.V × Fin N.V, (verts e).card ≤ 3 := fun e => Finset.card_le_three
  have h1 : verts f ∩ verts g = verts f :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by have := h3 f; omega)
  have h2 : verts f ∩ verts g = verts g :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by have := h3 g; omega)
  exact hfg (face_eq_of_verts_eq_of_prime h hf hg (h1.symm.trans h2))

/-- Distinct vertices of a face are adjacent. -/
theorem adj_of_mem_verts {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) {j k : Fin N.V}
    (hj : j ∈ verts f) (hk : k ∈ verts f) (hjk : j ≠ k) : N.graph.Adj j k := by
  have hd : ∀ {a b : Fin N.V}, (a, b) = (f.1, f.2.1) ∨ (a, b) = (f.2.1, f.2.2) ∨
      (a, b) = (f.2.2, f.1) → N.adjB a b = true ∧ N.adjB b a = true := by
    intro a b hab
    have hmem : (a, b) ∈ N.dedges := by
      unfold Net.dedges
      exact List.mem_flatMap.2 ⟨f, hf, by rcases hab with h | h | h <;> simp [h]⟩
    exact adjB_of_dedge hmem
  refine (graph_adj_iff_adjB N j k).2 ⟨hjk, ?_⟩
  simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hj hk
  rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hjk
    | exact (hd (Or.inl rfl)).1
    | exact (hd (Or.inl rfl)).2
    | exact (hd (Or.inr (Or.inl rfl))).1
    | exact (hd (Or.inr (Or.inl rfl))).2
    | exact (hd (Or.inr (Or.inr rfl))).1
    | exact (hd (Or.inr (Or.inr rfl))).2

/-- Vertices in different components are at infinite flat distance: every point reached by a
chain from `vtx u` is supported on the component of `u`. -/
theorem flatEDist_vtx_eq_top {u v : Fin N.V} (h : ¬ N.graph.Reachable u v) :
    N.flatEDist (N.vtx u) (N.vtx v) = ⊤ := by
  have key : ∀ {a b : N.Amb} (_ : N.FaceChain a b), (∀ j, a j ≠ 0 → N.graph.Reachable u j) →
      ∀ j, b j ≠ 0 → N.graph.Reachable u j := by
    intro a b c
    induction c with
    | refl => exact id
    | @step a b' d f hf ha hb c ih =>
      intro hP
      apply ih
      obtain ⟨j₀, hj₀⟩ := exists_coord_ne_zero ha
      have hj₀f : j₀ ∈ verts f := by
        by_contra hn; exact hj₀ ((mem_faceSet_iff.1 ha).2.2 j₀ hn)
      intro k hk
      have hkf : k ∈ verts f := by
        by_contra hn; exact hk ((mem_faceSet_iff.1 hb).2.2 k hn)
      by_cases hjk : j₀ = k
      · exact hjk ▸ hP j₀ hj₀
      · exact (hP j₀ hj₀).trans (adj_of_mem_verts hf hj₀f hkf hjk).reachable
  have hvu : ∀ j, N.vtx u j ≠ 0 → N.graph.Reachable u j := by
    intro j hj
    have : j = u := by
      by_contra hn
      exact hj (by simp [vtx, hn])
    rw [this]
  have : IsEmpty (N.FaceChain (N.vtx u) (N.vtx v)) :=
    ⟨fun c => h (key c hvu v (by simp [vtx]))⟩
  exact iInf_of_empty _

theorem flatEDist_vtx_lt_top_iff {u v : Fin N.V} :
    N.flatEDist (N.vtx u) (N.vtx v) < ⊤ ↔ N.graph.Reachable u v :=
  ⟨fun h => by_contra fun hn => h.ne (flatEDist_vtx_eq_top hn),
    fun h => (flatEDist_vtx_le_dist h).trans_lt (ENNReal.natCast_lt_top _)⟩

/-- On a connected net the flat distance is finite. -/
theorem _root_.Net.FlatPt.edist_ne_top (hC : N.connectedB = true) (p q : N.FlatPt) :
    edist p q ≠ ⊤ :=
  (flatEDist_lt_top hC p.mem q.mem).ne

/-- The flat metric of a connected net as a `MetricSpace` (not an instance: it depends on
`hC`). -/
noncomputable abbrev _root_.Net.flatMetricSpace (N : Net) (hC : N.connectedB = true) :
    MetricSpace N.FlatPt :=
  EMetricSpace.toMetricSpace (Net.FlatPt.edist_ne_top hC)

/-- On a closed oriented net every cell map is an isometry. -/
theorem cellMap_isometry (hN : N.ClosedOriented) {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : f ∈ N.faces) : Isometry (N.cellMap hf) := by
  obtain ⟨h1, h2, h3⟩ := (closedOriented_parts hN).2.2 f hf
  intro z w
  rw [edist_cellMap, (faceMap_isometry h1 h2 h3).edist_eq, Subtype.edist_eq]

/-- The metric form of the gluing (Bridson–Haefliger I.5.19): the flat metric is the largest
pseudometric on `FlatPt` for which every cell map is 1-Lipschitz. -/
theorem le_edist_of_cells (hN : N.ClosedOriented) {d : N.FlatPt → N.FlatPt → ℝ≥0∞}
    (hself : ∀ p, d p p = 0) (htri : ∀ p q r, d p r ≤ d p q + d q r)
    (hcell : ∀ f (hf : f ∈ N.faces) (z w : stdTri), d (N.cellMap hf z) (N.cellMap hf w) ≤ edist z w) :
    ∀ p q, d p q ≤ edist p q := by
  have key : ∀ {x y : N.Amb} (c : N.FaceChain x y) (hx : x ∈ N.surface) (hy : y ∈ N.surface),
      d ⟨x, hx⟩ ⟨y, hy⟩ ≤ c.length := by
    intro x y c
    induction c with
    | refl x => intro hx _; exact (hself ⟨x, hx⟩).le
    | @step a b e f hf ha hb c ih =>
      intro hx hy
      have hbs : b ∈ N.surface := Set.mem_iUnion₂.2 ⟨f, hf, hb⟩
      refine (htri _ ⟨b, hbs⟩ _).trans ?_
      rw [FaceChain.length_step]
      refine add_le_add ?_ (ih hbs hy)
      have ha' : a ∈ N.faceMap f '' stdTri := (faceMap_image_stdTri f).symm ▸ ha
      have hb' : b ∈ N.faceMap f '' stdTri := (faceMap_image_stdTri f).symm ▸ hb
      obtain ⟨z, hz, rfl⟩ := ha'
      obtain ⟨w, hw, rfl⟩ := hb'
      obtain ⟨h1, h2, h3⟩ := (closedOriented_parts hN).2.2 f hf
      calc d ⟨N.faceMap f z, hx⟩ ⟨N.faceMap f w, hbs⟩
          = d (N.cellMap hf ⟨z, hz⟩) (N.cellMap hf ⟨w, hw⟩) := rfl
        _ ≤ edist (⟨z, hz⟩ : stdTri) ⟨w, hw⟩ := hcell f hf _ _
        _ = edist (N.faceMap f z) (N.faceMap f w) := ((faceMap_isometry h1 h2 h3).edist_eq z w).symm
  exact fun p q => le_iInf fun c => key c p.mem q.mem

/-- **The flat cone sphere is a sphere** (target; proof in blueprint node B1d): for a prime
6-net, `FlatPt` is homeomorphic to the round 2-sphere. -/
def FlatSphereTarget : Prop :=
  ∀ N : Net, N.IsPrimeSixNet → Nonempty (N.FlatPt ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

end FixedSep
