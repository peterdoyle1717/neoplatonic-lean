import FixedSep.FlatMargins
import FixedSep.DualCocycle

/-!
# F, packet 3: the development

`notes/f-realization/PLAN.md`, packet 3, as the math desk accepted it
(`neoconvex-archive/math-desk/audits/f-realization-plan-2026-11-02/CHECK.md`, with its correction: (H) applied to
`−κ`): a row `q` with no angle excess off the hub `h₀` and its six pins develops the disk, the faces with no corner at
`h₀`, into the plane. `DF N h₀ x y` says that a disk face holds `x → y`; the pins are `N.lv h₀ k` in order around `h₀`.

* `dir`, `faceEdge`, `sum_faceEdge`, `develop_of_faceEdge`: each face placed counterclockwise, the edge from corner
  `j` to corner `j + 1` the vector `faceEdge q f j`, of length `exp(q a + q b)` for its ends `a`, `b`; the three close
  up;
* `edgeDir`, `edgeTurn`, `kappa0`, `exp_div_kappa0`, `div_kappa0_eq`: the turn
  `ζ(x, y) = −edgeDir(x, y)/edgeDir(y, x)` across each directed edge, `edgeDir` the edge's direction in the face
  holding it, and an antisymmetric angle `κ₀` of it; around a vertex the turns multiply to `e^{−i·(angle sum)}`, so
  where the angle excess is 0 the divergence of `κ₀` lies in `2πℤ`;
* `exists_correction`, `exists_masked`: `κ₀` changed by integer multiples of `2π` along `PinnedConnected`'s walks
  (`exists_walk_flow`) to divergence 0 off `h₀` and the pins, then on the spokes and the hexagon edges to an
  antisymmetric `κ` with divergence 0 at every vertex, still `κ₀` mod `2π` on the edges both of whose faces are disk
  faces;
* `Ehat`, `Ehat_glue`, `exists_face_angles`: `exists_face_potential` applied to `−κ` gives face angles `φ` with
  `e^{i(φ g − φ f)} = ζ(x, y)` on those edges, so the turned vectors `Ehat q φ x y = e^{iφ f} faceEdge q f j` glue
  across them;
* `sig`, `sigP`, `Evec`, `Evec_cycle`, `exists_z`: the edge vectors `Evec`, `Ehat` on the disk faces' edges and the
  partial sums `σ` along the hexagon on the spokes, sum to 0 around every face (the last hub face by
  `sum_faces_eq_zero`), so `exists_potential` gives the development `z`;
* `turn_core`, `turn_at_pin`: the turn at a pin, from (Π)'s products over its corners;
* `exists_development`: (D) and (T).
-/

set_option autoImplicit false

namespace FixedSep.Develop

open FixedSep Net DualCocycle
open scoped Real

noncomputable section

variable {N : Net}

/-! ## A face in the plane -/

/-- The unit direction of the edge from corner `j` to corner `j + 1` of face `f` in its counterclockwise
placement with the edge `0 → 1` along the positive real axis: `1`, `−e^{−iθ₁}`, `−e^{iθ₀}`. -/
def dir (q : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) : Fin 3 → ℂ :=
  ![1, -Complex.exp (((-N.angle q f 1 : ℝ) : ℂ) * Complex.I),
    -Complex.exp (((N.angle q f 0 : ℝ) : ℂ) * Complex.I)]

/-- The edge vector from corner `j` to corner `j + 1` in the placement: its length is the side opposite
corner `j + 2`. -/
def faceEdge (q : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) : ℂ :=
  ((N.side q f (j + 2) : ℝ) : ℂ) * dir q f j

theorem norm_dir (q : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    ‖dir q f j‖ = 1 := by
  fin_cases j <;> simp [dir, Complex.norm_exp]

/-- Turning at corner `j`: the reversed edge into `j` is the edge out of `j` turned by `θⱼ`. -/
theorem dir_add_two {q : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : ∀ k, 0 < Real.sin (N.angle q f k)) (j : Fin 3) :
    dir q f (j + 2) = -Complex.exp (((N.angle q f j : ℝ) : ℂ) * Complex.I) * dir q f j := by
  have hs := angle_sum (hf 0)
  rw [Fin.sum_univ_three] at hs
  fin_cases j
  · simp [dir]
  · show dir q f 0 = -Complex.exp (((N.angle q f 1 : ℝ) : ℂ) * Complex.I) * dir q f 1
    simp only [dir, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [neg_mul_neg, ← Complex.exp_add]
    push_cast
    ring_nf
    simp
  · show dir q f 1 = -Complex.exp (((N.angle q f 2 : ℝ) : ℂ) * Complex.I) * dir q f 2
    simp only [dir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]
    have h2 : (((N.angle q f 2 : ℝ) : ℂ) * Complex.I + ((N.angle q f 0 : ℝ) : ℂ) * Complex.I) =
        (π : ℂ) * Complex.I + ((-N.angle q f 1 : ℝ) : ℂ) * Complex.I := by
      have : N.angle q f 2 + N.angle q f 0 = π + -N.angle q f 1 := by linarith
      rw [← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add, this, Complex.ofReal_add]
    rw [neg_mul_neg, ← Complex.exp_add, h2, Complex.exp_add, Complex.exp_pi_mul_I]
    ring

/-- The placement closes: the three edge vectors sum to `0`. -/
theorem sum_faceEdge {q : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : ∀ k, 0 < Real.sin (N.angle q f k)) : ∑ j, faceEdge q f j = 0 := by
  have h0 : TriStrict (N.side q f 0) (N.side q f 1) (N.side q f 2) := triStrict_of_sin_angle hf 0
  have h1 := h0.rot
  have hα : N.angle q f 0 = triAngle (N.side q f 0) (N.side q f 1) (N.side q f 2) := by
    rw [angle_eq_side]; rfl
  have hβ : N.angle q f 1 = triAngle (N.side q f 1) (N.side q f 2) (N.side q f 0) := by
    rw [angle_eq_side]; rfl
  have ha := side_pos q f 0
  have hb := side_pos q f 1
  have hc := side_pos q f 2
  have hK := heronK_pos h0
  rw [Fin.sum_univ_three]
  simp only [faceEdge, dir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons]
  rw [show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.zero_re,
      mul_one, sub_zero, zero_mul, Real.cos_neg]
    rw [hα, hβ, cos_triAngle h0, cos_triAngle h1]
    field_simp
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.zero_im,
      mul_one, add_zero, zero_mul, Real.sin_neg]
    rw [hα, hβ, sin_triAngle h0, sin_triAngle h1, heronK_rot]
    field_simp
    ring

/-- (D) from the edge vectors: a map sending each edge `j → j + 1` of a face to its placed edge vector
turned by one unit `u` develops the face congruently and counterclockwise. -/
theorem develop_of_faceEdge {q : Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : ∀ k, 0 < Real.sin (N.angle q f k)) {z : Fin N.V → ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    (hz : ∀ j, z (N.faceVertex f (j + 1)) - z (N.faceVertex f j) = u * faceEdge q f j) (j : Fin 3) :
    ‖z (N.faceVertex f (j + 1)) - z (N.faceVertex f j)‖ =
        Real.exp (q (N.faceVertex f j) + q (N.faceVertex f (j + 1))) ∧
      z (N.faceVertex f (j + 2)) - z (N.faceVertex f j) =
        ((Real.exp (q (N.faceVertex f j) + q (N.faceVertex f (j + 2))) /
            Real.exp (q (N.faceVertex f j) + q (N.faceVertex f (j + 1))) : ℝ) : ℂ) *
          Complex.exp (((N.angle q f j : ℝ) : ℂ) * Complex.I) *
          (z (N.faceVertex f (j + 1)) - z (N.faceVertex f j)) := by
  have hs2 : N.side q f (j + 2) = Real.exp (q (N.faceVertex f j) + q (N.faceVertex f (j + 1))) := by
    rw [Net.side, fin3_add_two_add_one, fin3_add_two_add_two]
  have hs1 : N.side q f (j + 1) = Real.exp (q (N.faceVertex f j) + q (N.faceVertex f (j + 2))) := by
    rw [Net.side, fin3_add_one_add_one, fin3_add_one_add_two, add_comm]
  constructor
  · rw [hz, faceEdge, norm_mul, norm_mul, hu, norm_dir, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (side_pos q f _), hs2]
    ring
  · have h2 := hz (j + 2)
    rw [fin3_add_two_add_one] at h2
    have hpos : (N.side q f (j + 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (side_pos q f _).ne'
    rw [hz, ← hs1, ← hs2, show z (N.faceVertex f (j + 2)) - z (N.faceVertex f j) =
        -(z (N.faceVertex f j) - z (N.faceVertex f (j + 2))) by ring, h2, faceEdge, faceEdge,
      fin3_add_two_add_two, dir_add_two hf j, Complex.ofReal_div]
    field_simp

/-! ## Sums over the faces at a directed edge -/

/-- The three corners of a face of the net carry distinct vertices. -/
theorem corner_inj (hN : N.ClosedOriented) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    {j k : Fin 3} (h : N.faceVertex f j = N.faceVertex f k) : j = k := by
  obtain ⟨h1, h2, h3⟩ := (closedOriented_parts hN).2.2 f hf
  obtain ⟨a, b, c⟩ := f
  fin_cases j <;> fin_cases k <;> simp_all [Net.faceVertex]

theorem corner_mem_fedges (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    (N.faceVertex f j, N.faceVertex f (j + 1)) ∈ fedges f := by
  obtain ⟨a, b, c⟩ := f
  fin_cases j <;> simp [Net.faceVertex, fedges]

theorem exists_corner_of_mem_fedges {f : Fin N.V × Fin N.V × Fin N.V} {x y : Fin N.V}
    (h : (x, y) ∈ fedges f) : ∃ j : Fin 3, N.faceVertex f j = x ∧ N.faceVertex f (j + 1) = y := by
  obtain ⟨a, b, c⟩ := f
  simp only [fedges, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, rfl, rfl⟩
  · exact ⟨1, rfl, rfl⟩
  · exact ⟨2, rfl, rfl⟩

/-- The sum over the faces and their corners `j` running `x → y` (to corner `j + 1`) of `F f j`. -/
def atDedge (N : Net) {M : Type*} [AddCommMonoid M] (F : Fin N.V × Fin N.V × Fin N.V → Fin 3 → M)
    (x y : Fin N.V) : M :=
  (N.faces.map fun f => ∑ j, if N.faceVertex f j = x ∧ N.faceVertex f (j + 1) = y then F f j else 0).sum

/-- A directed edge lies in one face, at one corner: the sum at it is that corner's term. -/
theorem atDedge_eq (hN : N.ClosedOriented) {M : Type*} [AddCommMonoid M]
    (F : Fin N.V × Fin N.V × Fin N.V → Fin 3 → M) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (j : Fin 3) : atDedge N F (N.faceVertex f j) (N.faceVertex f (j + 1)) = F f j := by
  unfold atDedge
  rw [List.sum_map_eq_nsmul_single f,
    @List.count_eq_one_of_mem _ instBEqOfDecidableEq _ f N.faces (faces_nodup hN) hf, one_smul]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hk (corner_inj hN hf h1)
    · simp
  · intro g hgf hg
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hgf
    have hmem := corner_mem_fedges g k
    rw [h1, h2] at hmem
    exact face_eq_of_dedge hN hg hf hmem (corner_mem_fedges f j)

/-! ## The turn across an edge -/

/-- The unit direction of `x → y` in the placement of the face holding it. -/
def edgeDir (q : Fin N.V → ℝ) (x y : Fin N.V) : ℂ := atDedge N (fun f j => dir q f j) x y

/-- The turn across `x → y`: `−edgeDir(x, y)/edgeDir(y, x)`. With face angles `φ` gluing the placements,
`ζ(x, y) = e^{i(φ(f₋) − φ(f₊))}`, `f₊` holding `x → y` and `f₋` holding `y → x`. -/
def edgeTurn (q : Fin N.V → ℝ) (x y : Fin N.V) : ℂ := -edgeDir q x y / edgeDir q y x

/-- An antisymmetric angle of the turn: `arg ζ(x, y)` when `x < y`. -/
def kappa0 (q : Fin N.V → ℝ) (x y : Fin N.V) : ℝ :=
  if x < y then Complex.arg (edgeTurn q x y) else -Complex.arg (edgeTurn q y x)

theorem norm_edgeDir (hN : N.ClosedOriented) (q : Fin N.V → ℝ) {x y : Fin N.V} (h : (x, y) ∈ N.dedges) :
    ‖edgeDir q x y‖ = 1 := by
  obtain ⟨f, hf, j, hx, hy⟩ := FlatMargins.exists_face_of_dedge h
  rw [← hx, ← hy, ← fin3_add_one_add_one j, edgeDir, atDedge_eq hN _ hf, norm_dir]

theorem edgeDir_ne_zero (hN : N.ClosedOriented) (q : Fin N.V → ℝ) {x y : Fin N.V} (h : (x, y) ∈ N.dedges) :
    edgeDir q x y ≠ 0 := by
  intro h0
  have h1 := norm_edgeDir hN q h
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

theorem norm_edgeTurn (hN : N.ClosedOriented) (q : Fin N.V → ℝ) {x y : Fin N.V} (h : (x, y) ∈ N.dedges) :
    ‖edgeTurn q x y‖ = 1 := by
  rw [edgeTurn, norm_div, norm_neg, norm_edgeDir hN q h, norm_edgeDir hN q ((closedOriented_parts hN).2.1 _ h), div_one]

theorem exp_kappa0 (hN : N.ClosedOriented) (q : Fin N.V → ℝ) {x y : Fin N.V} (h : (x, y) ∈ N.dedges) :
    Complex.exp ((kappa0 q x y : ℂ) * Complex.I) = edgeTurn q x y := by
  have h' : (y, x) ∈ N.dedges := (closedOriented_parts hN).2.1 _ h
  unfold kappa0
  split_ifs with hxy
  · have e := Complex.norm_mul_exp_arg_mul_I (edgeTurn q x y)
    rwa [norm_edgeTurn hN q h, Complex.ofReal_one, one_mul] at e
  · have e := Complex.norm_mul_exp_arg_mul_I (edgeTurn q y x)
    rw [norm_edgeTurn hN q h', Complex.ofReal_one, one_mul] at e
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, e, edgeTurn, edgeTurn, inv_div, div_neg, neg_div]

theorem kappa0_swap (q : Fin N.V → ℝ) {x y : Fin N.V} (hxy : x ≠ y) : kappa0 q y x = -kappa0 q x y := by
  unfold kappa0
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [if_neg (lt_asymm h), if_pos h]
  · rw [if_pos h, if_neg (lt_asymm h), neg_neg]

theorem prod_map_div_eq {ι : Type*} (l : List ι) (a b : ι → ℂ) :
    (l.map fun i => a i / b i).prod = (l.map a).prod / (l.map b).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.prod_cons, ih,
      div_mul_div_comm]

theorem exp_lsum_mul_I {ι : Type*} (l : List ι) (g : ι → ℝ) :
    Complex.exp ((((l.map g).sum : ℝ) : ℂ) * Complex.I) =
      (l.map fun i => Complex.exp ((g i : ℂ) * Complex.I)).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.prod_cons, Complex.ofReal_add, add_mul,
      Complex.exp_add, ih]

theorem exp_fsum_mul_I (g : Fin 3 → ℝ) :
    Complex.exp (((∑ j, g j : ℝ) : ℂ) * Complex.I) = ∏ j, Complex.exp ((g j : ℂ) * Complex.I) := by
  rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

/-- Around every vertex the turns multiply to `e^{−i·(angle sum)}`: out-edges are the faces' edges leaving the
corners at `v`, in-edges those entering them, and each corner turns by its angle. -/
theorem exp_div_kappa0 (hN : N.ClosedOriented) {q : Fin N.V → ℝ}
    (hpos : ∀ f ∈ N.faces, ∀ k, 0 < Real.sin (N.angle q f k)) (v : Fin N.V) :
    Complex.exp (((((N.dedges.filter fun d => d.1 = v).map fun d => kappa0 q d.1 d.2).sum : ℝ) : ℂ) *
        Complex.I) =
      Complex.exp ((((N.faces.map fun f => ∑ j, if N.faceVertex f j = v then -N.angle q f j else 0).sum :
        ℝ) : ℂ) * Complex.I) := by
  set L := N.dedges.filter fun d => d.1 = v with hL
  have hmemL : ∀ d ∈ L, d ∈ N.dedges := fun d hd => (List.mem_filter.1 hd).1
  have hnum : (L.map fun d => -edgeDir q d.1 d.2).prod =
      (N.faces.map fun f => ∏ j, if N.faceVertex f j = v then -dir q f j else 1).prod := by
    rw [hL, prod_out_eq (fun d => -edgeDir q d.1 d.2) v]
    refine congrArg List.prod (List.map_congr_left fun f hf => Finset.prod_congr rfl fun j _ => ?_)
    dsimp only
    split_ifs with hj
    · rw [← hj, edgeDir, atDedge_eq hN _ hf]
    · rfl
  have hden : (L.map fun d => edgeDir q d.2 d.1).prod =
      (N.faces.map fun f => ∏ j, if N.faceVertex f j = v then dir q f (j + 2) else 1).prod := by
    rw [show (L.map fun d => edgeDir q d.2 d.1) = ((L.map Prod.swap).map fun d => edgeDir q d.1 d.2) by
      rw [List.map_map]; rfl]
    rw [((perm_in_out hN v).map _).prod_eq, prod_in_eq (fun d => edgeDir q d.1 d.2) v]
    refine congrArg List.prod (List.map_congr_left fun f hf => Finset.prod_congr rfl fun j _ => ?_)
    dsimp only
    split_ifs with hj
    · have e := atDedge_eq hN (fun f j => dir q f j) hf (j + 2)
      rw [fin3_add_two_add_one, hj] at e
      rw [edgeDir, e]
    · rfl
  have hden0 : (L.map fun d => edgeDir q d.2 d.1).prod ≠ 0 := by
    apply List.prod_ne_zero
    intro h0
    obtain ⟨d, hd, hd0⟩ := List.mem_map.1 h0
    exact edgeDir_ne_zero hN q ((closedOriented_parts hN).2.1 d (hmemL d hd)) hd0
  have hsplit : (N.faces.map fun f => ∏ j, if N.faceVertex f j = v then -dir q f j else 1).prod =
      (N.faces.map fun f => ∏ j, if N.faceVertex f j = v then dir q f (j + 2) else 1).prod *
        Complex.exp ((((N.faces.map fun f => ∑ j, if N.faceVertex f j = v then -N.angle q f j else 0).sum :
          ℝ) : ℂ) * Complex.I) := by
    rw [exp_lsum_mul_I, ← List.prod_map_mul]
    refine congrArg List.prod (List.map_congr_left fun f hf => ?_)
    rw [exp_fsum_mul_I, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [dir_add_two (hpos f hf) j]
      simp only [Complex.ofReal_neg, neg_mul, Complex.exp_neg]
      have he := Complex.exp_ne_zero (((N.angle q f j : ℝ) : ℂ) * Complex.I)
      field_simp
    · simp
  rw [exp_lsum_mul_I, List.map_congr_left fun d hd => exp_kappa0 hN q (hmemL d hd)]
  simp only [edgeTurn]
  rw [prod_map_div_eq, hnum, hden, hsplit]
  rw [hden] at hden0
  exact mul_div_cancel_left₀ _ hden0

/-- At a vertex with angle sum `2π`, the angles of the turns sum to a multiple of `2π`. -/
theorem div_kappa0_eq (hN : N.ClosedOriented) {q : Fin N.V → ℝ}
    (hpos : ∀ f ∈ N.faces, ∀ k, 0 < Real.sin (N.angle q f k)) {v : Fin N.V} (hv : N.angleExcess q v = 0) :
    ∃ m : ℤ, ((N.dedges.filter fun d => d.1 = v).map fun d => kappa0 q d.1 d.2).sum = 2 * π * m := by
  have h := exp_div_kappa0 hN hpos v
  have hS : (N.faces.map fun f => ∑ j, if N.faceVertex f j = v then -N.angle q f j else 0).sum = -(2 * π) := by
    have e : (N.faces.map fun f => ∑ j, if N.faceVertex f j = v then -N.angle q f j else 0) =
        N.faces.map fun f => -∑ j, if N.faceVertex f j = v then N.angle q f j else 0 := by
      refine List.map_congr_left fun f _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [e, lsum_neg]
    unfold Net.angleExcess at hv
    linarith
  rw [hS] at h
  have h1 : Complex.exp (((((N.dedges.filter fun d => d.1 = v).map fun d => kappa0 q d.1 d.2).sum : ℝ) : ℂ) *
      Complex.I) = 1 := by
    rw [h, show (((-(2 * π) : ℝ)) : ℂ) * Complex.I = -(2 * π * Complex.I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_two_pi_mul_I, inv_one]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  refine ⟨n, ?_⟩
  rw [show (n : ℂ) * (2 * π * Complex.I) = (((n : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hn
  rw [Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hn)]
  ring

/-! ## The integer correction -/

theorem lsum_fsum {ι κ : Type*} (l : List ι) (s : Finset κ) (g : κ → ι → ℝ) :
    (l.map fun i => ∑ v ∈ s, g v i).sum = ∑ v ∈ s, (l.map (g v)).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem cast_lsum {ι : Type*} (l : List ι) (g : ι → ℤ) :
    (((l.map g).sum : ℤ) : ℝ) = (l.map fun i => (g i : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]

/-- The integer correction along walks to the pins: angles antisymmetric on the directed edges whose divergence at
each free vertex is a multiple of `2π` change, by integer multiples of `2π`, into angles with divergence `0` at the
free vertices. -/
theorem exists_correction (hN : N.ClosedOriented) {free : Finset (Fin N.V)} (hPC : N.PinnedConnected free)
    (κ₀ : Fin N.V → Fin N.V → ℝ) (hκ : ∀ x y, (x, y) ∈ N.dedges → κ₀ y x = -κ₀ x y)
    (hm : ∀ v ∈ free, ∃ m : ℤ, ((N.dedges.filter fun d => d.1 = v).map fun d => κ₀ d.1 d.2).sum = 2 * π * m) :
    ∃ κ₁ : Fin N.V → Fin N.V → ℝ, (∀ x y, (x, y) ∈ N.dedges → κ₁ y x = -κ₁ x y) ∧
      (∀ v ∈ free, ((N.dedges.filter fun d => d.1 = v).map fun d => κ₁ d.1 d.2).sum = 0) ∧
      ∀ x y, ∃ k : ℤ, κ₁ x y = κ₀ x y + 2 * π * k := by
  choose! m hm using hm
  have hPC' : ∀ v ∈ free, ∃ p, p ∉ free ∧ Relation.ReflTransGen (fun a b => N.adjB a b = true) v p := hPC
  choose! p hp using hPC'
  have hw : ∀ v ∈ free, ∃ n : Fin N.V → Fin N.V → ℤ, (∀ x y, (x, y) ∈ N.dedges → n y x = -n x y) ∧
      ∀ w, ((N.dedges.filter fun d => d.1 = w).map fun d => n d.1 d.2).sum =
        (if v = w then 1 else 0) - (if p v = w then 1 else 0) :=
    fun v hv => exists_walk_flow hN (hp v hv).2
  choose! n hn using hw
  refine ⟨fun x y => κ₀ x y - 2 * π * ∑ v ∈ free, (m v : ℝ) * (n v x y : ℝ), ?_, ?_, ?_⟩
  · intro x y hxy
    have e : ∑ v ∈ free, (m v : ℝ) * (n v y x : ℝ) = -∑ v ∈ free, (m v : ℝ) * (n v x y : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [(hn v hv).1 x y hxy]
      push_cast
      ring
    beta_reduce
    rw [hκ x y hxy, e]
    ring
  · intro w hw
    have hpw : ∀ v ∈ free, p v ≠ w := fun v hv h => (hp v hv).1 (h ▸ hw)
    have e : ∑ v ∈ free, ((N.dedges.filter fun d => d.1 = w).map fun d => (m v : ℝ) * (n v d.1 d.2 : ℝ)).sum =
        m w := by
      rw [Finset.sum_eq_single w]
      · rw [lsum_mul_left, ← cast_lsum, (hn w hw).2 w, if_pos rfl, if_neg (hpw w hw)]
        simp
      · intro v hv hvw
        rw [lsum_mul_left, ← cast_lsum, (hn v hv).2 w, if_neg hvw, if_neg (hpw v hv)]
        simp
      · intro h
        exact absurd hw h
    beta_reduce
    rw [lsum_sub, lsum_mul_left, lsum_fsum, e, hm w hw]
    ring
  · intro x y
    exact ⟨-∑ v ∈ free, m v * n v x y, by push_cast; ring⟩

/-! ## The hub: masking -/

/-- A disk face, one without a corner at `h₀`, holds `x → y`. -/
def DF (N : Net) (h₀ x y : Fin N.V) : Prop :=
  ∃ f ∈ N.faces, (¬∃ a, N.faceVertex f a = h₀) ∧ (x, y) ∈ fedges f

instance (N : Net) (h₀ x y : Fin N.V) : Decidable (DF N h₀ x y) := by
  unfold DF
  infer_instance

theorem DF_ne {h₀ x y : Fin N.V} (h : DF N h₀ x y) : x ≠ h₀ ∧ y ≠ h₀ := by
  obtain ⟨f, -, hno, hmem⟩ := h
  obtain ⟨j, hj1, hj2⟩ := exists_corner_of_mem_fedges hmem
  exact ⟨fun e => hno ⟨j, hj1.trans e⟩, fun e => hno ⟨j + 1, hj2.trans e⟩⟩

theorem DF_corner {h₀ : Fin N.V} {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (hno : ¬∃ a, N.faceVertex f a = h₀) (j : Fin 3) : DF N h₀ (N.faceVertex f j) (N.faceVertex f (j + 1)) :=
  ⟨f, hf, hno, corner_mem_fedges f j⟩

/-- No disk face holds an edge of a face with a corner at `h₀`. -/
theorem not_DF_corner (hN : N.ClosedOriented) {h₀ : Fin N.V} {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : f ∈ N.faces) (hh : ∃ a, N.faceVertex f a = h₀) (j : Fin 3) :
    ¬DF N h₀ (N.faceVertex f j) (N.faceVertex f (j + 1)) := by
  rintro ⟨g, hg, hno, hmem⟩
  have e := face_eq_of_dedge hN hg hf hmem (corner_mem_fedges f j)
  subst e
  exact hno hh

/-- A face with a free corner is a disk face. -/
theorem disk_of_free_corner (hN : N.ClosedOriented) {h₀ : Fin N.V} {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : f ∈ N.faces) {a : Fin 3} (hv : N.faceVertex f a ≠ h₀) (hadj : N.adjB h₀ (N.faceVertex f a) = false) :
    ¬∃ b, N.faceVertex f b = h₀ := by
  rintro ⟨b, hb⟩
  have hab : b ≠ a := fun e => hv (e ▸ hb)
  have e := FlatMargins.adjB_corners hN hf hab
  rw [hb, hadj] at e
  exact Bool.noConfusion e

/-- An edge with a free end is held by a disk face. -/
theorem DF_of_free (hN : N.ClosedOriented) {h₀ x y : Fin N.V} (hd : (x, y) ∈ N.dedges)
    (hfree : (x ≠ h₀ ∧ N.adjB h₀ x = false) ∨ (y ≠ h₀ ∧ N.adjB h₀ y = false)) : DF N h₀ x y := by
  obtain ⟨f, hf, j, hx, hy⟩ := FlatMargins.exists_face_of_dedge hd
  have hno : ¬∃ b, N.faceVertex f b = h₀ := by
    rcases hfree with h | h
    · exact disk_of_free_corner hN hf (a := j + 1) (hx ▸ h.1) (hx ▸ h.2)
    · exact disk_of_free_corner hN hf (a := j + 2) (hy ▸ h.1) (hy ▸ h.2)
  have e := DF_corner hf hno (j + 1)
  rwa [fin3_add_one_add_one, hx, hy] at e

theorem dedge_of_adjB (hN : N.ClosedOriented) {u w : Fin N.V} (h : N.adjB u w = true) :
    (w, u) ∈ N.dedges := by
  unfold Net.adjB at h
  rw [Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem] at h
  rcases h with h | h
  · exact (closedOriented_parts hN).2.1 _ h
  · exact h

/-- Over the directed edges leaving `w`, an indicator of the one edge `w → y` sums to its value. -/
theorem sum_out_ite (hN : N.ClosedOriented) {w y : Fin N.V} (hd : (w, y) ∈ N.dedges) (a : ℝ) :
    ((N.dedges.filter fun d => d.1 = w).map fun d => if d.2 = y then a else 0).sum = a := by
  rw [List.sum_map_eq_nsmul_single (w, y)]
  · rw [@List.count_eq_one_of_mem _ instBEqOfDecidableEq _ _ _ ((closedOriented_parts hN).1.filter _)
      (List.mem_filter.2 ⟨hd, by simp⟩)]
    simp
  · intro d hne hdm
    rw [if_neg]
    intro h2
    exact hne (Prod.ext (of_decide_eq_true (List.mem_filter.1 hdm).2) h2)

/-- The masking: from angles antisymmetric on the directed edges with divergence `0` at the free vertices, angles
equal to them on the edges both of whose faces are disk faces, with divergence `0` everywhere: `0` on the hexagon
edges, and on each spoke `h₀ → p` the divergence at `p` of the rest. -/
theorem exists_masked (hN : N.ClosedOriented) (h₀ : Fin N.V)
    (κ₁ : Fin N.V → Fin N.V → ℝ) (hκ : ∀ x y, (x, y) ∈ N.dedges → κ₁ y x = -κ₁ x y)
    (hdiv : ∀ v, v ≠ h₀ → N.adjB h₀ v = false →
      ((N.dedges.filter fun d => d.1 = v).map fun d => κ₁ d.1 d.2).sum = 0) :
    ∃ κ : Fin N.V → Fin N.V → ℝ, (∀ x y, (x, y) ∈ N.dedges → κ y x = -κ x y) ∧
      (∀ w, ((N.dedges.filter fun d => d.1 = w).map fun d => κ d.1 d.2).sum = 0) ∧
      ∀ x y, DF N h₀ x y → DF N h₀ y x → κ x y = κ₁ x y := by
  set D : Fin N.V → ℝ := fun p => ((N.dedges.filter fun d => d.1 = p).map fun d =>
    if DF N h₀ d.1 d.2 ∧ DF N h₀ d.2 d.1 then κ₁ d.1 d.2 else 0).sum with hD
  set κ : Fin N.V → Fin N.V → ℝ := fun x y => if DF N h₀ x y ∧ DF N h₀ y x then κ₁ x y
    else if x = h₀ then D y else if y = h₀ then -D x else 0 with hκdef
  have hanti : ∀ x y, (x, y) ∈ N.dedges → κ y x = -κ x y := by
    intro x y hxy
    have hne : x ≠ y := fst_ne_snd_of_mem_dedges hN hxy
    simp only [hκdef]
    by_cases hI : DF N h₀ x y ∧ DF N h₀ y x
    · rw [if_pos hI.symm, if_pos hI, hκ x y hxy]
    · have hI' : ¬(DF N h₀ y x ∧ DF N h₀ x y) := fun h => hI h.symm
      rw [if_neg hI, if_neg hI']
      by_cases hx : x = h₀
      · have hy : y ≠ h₀ := fun h => hne (hx.trans h.symm)
        simp only [if_neg hy, if_pos hx]
      · by_cases hy : y = h₀
        · simp only [if_pos hy, if_neg hx, neg_neg]
        · simp only [if_neg hx, if_neg hy, neg_zero]
  have hdivfree : ∀ w, w ≠ h₀ → N.adjB h₀ w = false →
      ((N.dedges.filter fun d => d.1 = w).map fun d => κ d.1 d.2).sum = 0 := by
    intro w hw hadj
    rw [← hdiv w hw hadj]
    refine congrArg List.sum (List.map_congr_left fun d hd => ?_)
    obtain ⟨hd, hdw⟩ := List.mem_filter.1 hd
    have hdw' : d.1 = w := of_decide_eq_true hdw
    have hfree : d.1 ≠ h₀ ∧ N.adjB h₀ d.1 = false := hdw' ▸ ⟨hw, hadj⟩
    have hI : DF N h₀ d.1 d.2 ∧ DF N h₀ d.2 d.1 :=
      ⟨DF_of_free hN hd (Or.inl hfree), DF_of_free hN ((closedOriented_parts hN).2.1 d hd) (Or.inr hfree)⟩
    simp only [hκdef]
    rw [if_pos hI]
  have hdivpin : ∀ w, w ≠ h₀ → N.adjB h₀ w = true →
      ((N.dedges.filter fun d => d.1 = w).map fun d => κ d.1 d.2).sum = 0 := by
    intro w hw hadj
    have e : ∀ d ∈ N.dedges.filter fun d => d.1 = w, κ d.1 d.2 =
        (if DF N h₀ d.1 d.2 ∧ DF N h₀ d.2 d.1 then κ₁ d.1 d.2 else 0) + (if d.2 = h₀ then -D w else 0) := by
      intro d hd
      have hdw : d.1 = w := of_decide_eq_true (List.mem_filter.1 hd).2
      simp only [hκdef]
      by_cases hI : DF N h₀ d.1 d.2 ∧ DF N h₀ d.2 d.1
      · rw [if_pos hI, if_pos hI, if_neg (DF_ne hI.1).2, add_zero]
      · have hd1 : d.1 ≠ h₀ := hdw ▸ hw
        rw [if_neg hI, if_neg hI, zero_add, if_neg hd1, hdw]
    rw [List.map_congr_left e, List.sum_map_add, sum_out_ite hN (dedge_of_adjB hN hadj)]
    simp only [hD]
    ring
  have hsum := sum_univ_div_eq_zero hN κ hanti
  refine ⟨κ, hanti, fun w => ?_, fun x y hxy hyx => ?_⟩
  · by_cases hw : w = h₀
    · rw [hw]
      rw [Finset.sum_eq_single h₀] at hsum
      · exact hsum
      · intro b _ hb
        cases hadj : N.adjB h₀ b
        · exact hdivfree b hb hadj
        · exact hdivpin b hb hadj
      · intro h
        exact absurd (Finset.mem_univ h₀) h
    · cases hadj : N.adjB h₀ w
      · exact hdivfree w hw hadj
      · exact hdivpin w hw hadj
  · simp only [hκdef]
    rw [if_pos ⟨hxy, hyx⟩]

/-! ## The hexagon -/

/-- The edge of a face with a corner at `h₀` opposite that corner is a hexagon edge `pₖ → pₖ₊₁`. -/
theorem hub_opposite (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) {a : Fin 3} (ha : N.faceVertex f a = h₀) :
    ∃ k < N.deg h₀, N.lv h₀ k = N.faceVertex f (a + 1) ∧ N.lv h₀ (k + 1) = N.faceVertex f (a + 2) := by
  have harc := FlatMargins.arc_at hN hf a
  rw [ha] at harc
  exact exists_lv_of_mem hN hL harc

/-- No disk face holds a hexagon edge `pₖ → pₖ₊₁`. -/
theorem not_DF_hex (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (k : ℕ) :
    ¬DF N h₀ (N.lv h₀ k) (N.lv h₀ (k + 1)) := by
  rintro ⟨g, hg, hno, hmem⟩
  rcases (mem_linkArcs_iff hN).1 (lv_arc hN hL k) with h | h | h
  · obtain rfl := face_eq_of_dedge hN hg h hmem (by simp)
    exact hno ⟨0, rfl⟩
  · obtain rfl := face_eq_of_dedge hN hg h hmem (by simp)
    exact hno ⟨1, rfl⟩
  · obtain rfl := face_eq_of_dedge hN hg h hmem (by simp)
    exact hno ⟨2, rfl⟩

/-- A disk face holds each hexagon edge backwards, `pₖ₊₁ → pₖ`. -/
theorem DF_hex_rev (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (k : ℕ) : DF N h₀ (N.lv h₀ (k + 1)) (N.lv h₀ k) := by
  obtain ⟨g, hg, j, h1, h2⟩ := FlatMargins.exists_hexagon_face hN hL k
  have hno : ¬∃ a, N.faceVertex g a = h₀ := fun ⟨a, ha⟩ =>
    FlatMargins.disk_of_hexagon hN hL h6 hg h1 h2 a ha
  have e := DF_corner hg hno (j + 1)
  rwa [fin3_add_one_add_one, h1, h2] at e

/-- A directed edge avoiding `h₀` is held by a disk face, or else it is a hexagon edge and its reverse is. -/
theorem DF_or_hex (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) {x y : Fin N.V}
    (hd : (x, y) ∈ N.dedges) (hx : x ≠ h₀) (hy : y ≠ h₀) :
    DF N h₀ x y ∨ ∃ k, x = N.lv h₀ k ∧ y = N.lv h₀ (k + 1) := by
  obtain ⟨f, hf, j, hx', hy'⟩ := FlatMargins.exists_face_of_dedge hd
  by_cases hh : ∃ a, N.faceVertex f a = h₀
  · right
    obtain ⟨a, ha⟩ := hh
    have haj : a = j := by
      rcases (show a = j ∨ a = j + 1 ∨ a = j + 2 by fin_cases a <;> fin_cases j <;> decide) with h | h | h
      · exact h
      · exact absurd (hx' ▸ h ▸ ha) hx
      · exact absurd (hy' ▸ h ▸ ha) hy
    rw [haj] at ha
    obtain ⟨k, -, hk1, hk2⟩ := hub_opposite hN hL hf ha
    exact ⟨k, hx'.symm.trans hk1.symm, hy'.symm.trans hk2.symm⟩
  · left
    have e := DF_corner hf hh (j + 1)
    rwa [fin3_add_one_add_one, hx', hy'] at e

/-! ## Face angles -/

/-- The placed edge vectors turned by face angles `φ`, summed at a directed edge. -/
def Ehat (q : Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ) (x y : Fin N.V) : ℂ :=
  atDedge N (fun f j => Complex.exp ((φ f : ℂ) * Complex.I) * faceEdge q f j) x y

theorem Ehat_eq (hN : N.ClosedOriented) (q : Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (j : Fin 3) :
    Ehat q φ (N.faceVertex f j) (N.faceVertex f (j + 1)) = Complex.exp ((φ f : ℂ) * Complex.I) * faceEdge q f j :=
  atDedge_eq hN _ hf j

/-- Gluing across an edge: when the face angles differ across `x → y` by the turn `ζ(x, y)`, the turned placements
of the two faces give opposite vectors on it. -/
theorem Ehat_glue (hN : N.ClosedOriented) (q : Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ)
    {f g : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hg : g ∈ N.faces) {x y : Fin N.V}
    (hxf : (x, y) ∈ fedges f) (hyg : (y, x) ∈ fedges g)
    (hζ : Complex.exp (((φ g - φ f : ℝ) : ℂ) * Complex.I) = edgeTurn q x y) :
    Ehat q φ y x = -Ehat q φ x y := by
  obtain ⟨j, hj1, hj2⟩ := exists_corner_of_mem_fedges hxf
  obtain ⟨k, hk1, hk2⟩ := exists_corner_of_mem_fedges hyg
  have hUx : edgeDir q x y = dir q f j := by rw [← hj1, ← hj2, edgeDir, atDedge_eq hN _ hf]
  have hUy : edgeDir q y x = dir q g k := by rw [← hk1, ← hk2, edgeDir, atDedge_eq hN _ hg]
  have hEx : Ehat q φ x y = Complex.exp ((φ f : ℂ) * Complex.I) * faceEdge q f j := by
    rw [← hj1, ← hj2, Ehat_eq hN q φ hf]
  have hEy : Ehat q φ y x = Complex.exp ((φ g : ℂ) * Complex.I) * faceEdge q g k := by
    rw [← hk1, ← hk2, Ehat_eq hN q φ hg]
  have hsf : N.side q f (j + 2) = Real.exp (q x + q y) := by
    rw [Net.side, fin3_add_two_add_one, fin3_add_two_add_two, hj1, hj2]
  have hsg : N.side q g (k + 2) = Real.exp (q x + q y) := by
    rw [Net.side, fin3_add_two_add_one, fin3_add_two_add_two, hk1, hk2, add_comm]
  have hdg : dir q g k ≠ 0 := by
    intro h
    have e := norm_dir q g k
    rw [h, norm_zero] at e
    exact zero_ne_one e
  rw [edgeTurn, hUx, hUy] at hζ
  have hφ : Complex.exp ((φ g : ℂ) * Complex.I) =
      Complex.exp ((φ f : ℂ) * Complex.I) * (-dir q f j / dir q g k) := by
    rw [← hζ, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hEx, hEy, faceEdge, faceEdge, hsf, hsg, hφ]
  field_simp

/-- Face angles gluing the placements across every edge both of whose faces are disk faces: the turns' angles,
corrected by integers along `PinnedConnected`'s walks and masked at the hub, have divergence `0`, so (H) makes
them `φ(f₋) − φ(f₊)`. -/
theorem exists_face_angles (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} {q : Fin N.V → ℝ}
    (hpos : ∀ f ∈ N.faces, ∀ k, 0 < Real.sin (N.angle q f k))
    (hPC : N.PinnedConnected (Finset.univ.filter fun v => v ≠ h₀ ∧ N.adjB h₀ v = false))
    (hF : ∀ v ∈ Finset.univ.filter (fun v => v ≠ h₀ ∧ N.adjB h₀ v = false), N.angleExcess q v = 0) :
    ∃ φ : Fin N.V × Fin N.V × Fin N.V → ℝ,
      ∀ x y, DF N h₀ x y → DF N h₀ y x → Ehat q φ y x = -Ehat q φ x y := by
  obtain ⟨hN, hC, hL, hE, -, -⟩ := isPrimeSixNet_parts hP
  obtain ⟨κ₁, hκ₁, hdiv₁, hk₁⟩ := exists_correction hN hPC (kappa0 q)
    (fun x y hxy => kappa0_swap q (fst_ne_snd_of_mem_dedges hN hxy))
    (fun v hv => div_kappa0_eq hN hpos (hF v hv))
  obtain ⟨κ, hκ, hdiv, hκeq⟩ := exists_masked hN h₀ κ₁ hκ₁
    (fun v hv hadj => hdiv₁ v (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv, hadj⟩))
  obtain ⟨φ₀, hφ₀⟩ := exists_face_potential hN hC hL hE (fun x y => -κ x y)
    (fun x y hxy => by beta_reduce; rw [hκ x y hxy]) (fun w => by rw [lsum_neg, hdiv w, neg_zero])
  refine ⟨fun f => if h : f ∈ N.faces then φ₀ ⟨f, h⟩ else 0, fun x y hxy hyx => ?_⟩
  have hI := hκeq x y hxy hyx
  obtain ⟨f, hf, -, hxf⟩ := hxy
  obtain ⟨g, hg, -, hyg⟩ := hyx
  apply Ehat_glue hN q _ hf hg hxf hyg
  have e := hφ₀ ⟨f, hf⟩ ⟨g, hg⟩ x y hxf hyg
  obtain ⟨k, hk⟩ := hk₁ x y
  have e2 : φ₀ ⟨g, hg⟩ - φ₀ ⟨f, hf⟩ = kappa0 q x y + 2 * π * k := by
    beta_reduce at e
    rw [← hk, ← hI]
    linarith
  rw [dif_pos hg, dif_pos hf, e2, ← exp_kappa0 hN q (mem_dedges_of_mem hf hxf)]
  push_cast
  rw [add_mul, Complex.exp_add, show 2 * (π : ℂ) * (k : ℂ) * Complex.I = (k : ℂ) * (2 * π * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ## The edge vectors -/

/-- `σ k = −Σ_{i<k} Ê(pᵢ₊₁, pᵢ)`: the spoke vector `h₀ → pₖ` built around the hexagon from `σ 0 = 0`. -/
def sig (h₀ : Fin N.V) (q : Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ) (k : ℕ) : ℂ :=
  -∑ i ∈ Finset.range k, Ehat q φ (N.lv h₀ (i + 1)) (N.lv h₀ i)

/-- The spoke vector at a pin: `σ k` at `pₖ`, `k < 6`. -/
def sigP (h₀ : Fin N.V) (q : Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ) (p : Fin N.V) : ℂ :=
  ∑ k ∈ Finset.range 6, if N.lv h₀ k = p then sig h₀ q φ k else 0

/-- The edge vectors: the turned placements on the edges of the disk faces, their negatives on the reverses, and the
spoke vectors on the spokes. -/
def Evec (h₀ : Fin N.V) (q : Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ) (x y : Fin N.V) : ℂ :=
  if DF N h₀ x y then Ehat q φ x y else if DF N h₀ y x then -Ehat q φ y x
  else if x = h₀ then sigP h₀ q φ y else -sigP h₀ q φ x

theorem sigP_lv (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (q : Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ) {k : ℕ} (hk : k < 6) :
    sigP h₀ q φ (N.lv h₀ k) = sig h₀ q φ k := by
  unfold sigP
  rw [Finset.sum_eq_single k]
  · rw [if_pos rfl]
  · intro b hb hbk
    rw [if_neg]
    intro h
    rw [FlatMargins.lv_eq_iff hN hL h6] at h
    have := Finset.mem_range.1 hb
    omega
  · intro h
    exact absurd (Finset.mem_range.2 hk) h

theorem fsum_rot {M : Type*} [AddCommMonoid M] (g : Fin 3 → M) (j : Fin 3) :
    ∑ k, g k = g j + g (j + 1) + g (j + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases j
  · rfl
  · show g 0 + g 1 + g 2 = g 1 + g (1 + 1) + g (1 + 2)
    rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
    abel
  · show g 0 + g 1 + g 2 = g 2 + g (2 + 1) + g (2 + 2)
    rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    abel

theorem face_sum_eq {M : Type*} [AddCommMonoid M] (c : Fin N.V → Fin N.V → M) (f : Fin N.V × Fin N.V × Fin N.V) :
    c f.1 f.2.1 + c f.2.1 f.2.2 + c f.2.2 f.1 = ∑ j, c (N.faceVertex f j) (N.faceVertex f (j + 1)) := by
  rw [Fin.sum_univ_three]
  rfl

theorem Evec_disk (hN : N.ClosedOriented) {h₀ : Fin N.V} (q : Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hno : ¬∃ a, N.faceVertex f a = h₀) (j : Fin 3) :
    Evec h₀ q φ (N.faceVertex f j) (N.faceVertex f (j + 1)) = Complex.exp ((φ f : ℂ) * Complex.I) * faceEdge q f j := by
  rw [Evec, if_pos (DF_corner hf hno j), Ehat_eq hN q φ hf]

theorem Evec_swap (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (q : Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ)
    (hgl : ∀ x y, DF N h₀ x y → DF N h₀ y x → Ehat q φ y x = -Ehat q φ x y) {x y : Fin N.V}
    (hd : (x, y) ∈ N.dedges) : Evec h₀ q φ y x = -Evec h₀ q φ x y := by
  have hne : x ≠ y := fst_ne_snd_of_mem_dedges hN hd
  unfold Evec
  by_cases h1 : DF N h₀ x y
  · by_cases h2 : DF N h₀ y x
    · rw [if_pos h2, if_pos h1, hgl x y h1 h2]
    · rw [if_neg h2, if_pos h1, if_pos h1]
  · by_cases h2 : DF N h₀ y x
    · rw [if_pos h2, if_neg h1, if_pos h2, neg_neg]
    · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]
      by_cases hx : x = h₀
      · have hy : y ≠ h₀ := fun h => hne (hx.trans h.symm)
        simp only [if_neg hy, if_pos hx]
      · by_cases hy : y = h₀
        · simp only [if_pos hy, if_neg hx, neg_neg]
        · rcases DF_or_hex hN hL hd hx hy with h | ⟨k, rfl, rfl⟩
          · exact absurd h h1
          · exact absurd (DF_hex_rev hN hL h6 k) h2

/-- The sum of the edge vectors around a face with a corner at `h₀`, whose opposite edge is `pₖ → pₖ₊₁`:
`σ(k + 1) − σ̃(pₖ₊₁)`. -/
theorem Evec_hub_sum (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    (q : Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ) {f : Fin N.V × Fin N.V × Fin N.V}
    {a : Fin 3} (ha : N.faceVertex f a = h₀) {k : ℕ} (hk : k < 6)
    (hk1 : N.lv h₀ k = N.faceVertex f (a + 1)) (hk2 : N.lv h₀ (k + 1) = N.faceVertex f (a + 2)) :
    ∑ j, Evec h₀ q φ (N.faceVertex f j) (N.faceVertex f (j + 1)) =
      sig h₀ q φ (k + 1) - sigP h₀ q φ (N.lv h₀ (k + 1)) := by
  rw [fsum_rot _ a, fin3_add_one_add_one, fin3_add_two_add_one, ha, ← hk1, ← hk2]
  have hp0 : N.lv h₀ k ≠ h₀ := (lv_ne hN hL k).1.symm
  have hp1 : N.lv h₀ (k + 1) ≠ h₀ := (lv_ne hN hL k).2.2
  have e1 : Evec h₀ q φ h₀ (N.lv h₀ k) = sig h₀ q φ k := by
    rw [Evec, if_neg (fun h => (DF_ne h).1 rfl), if_neg (fun h => (DF_ne h).2 rfl), if_pos rfl,
      sigP_lv hN hL h6 q φ hk]
  have e2 : Evec h₀ q φ (N.lv h₀ k) (N.lv h₀ (k + 1)) = -Ehat q φ (N.lv h₀ (k + 1)) (N.lv h₀ k) := by
    rw [Evec, if_neg (not_DF_hex hN hL k), if_pos (DF_hex_rev hN hL h6 k)]
  have e3 : Evec h₀ q φ (N.lv h₀ (k + 1)) h₀ = -sigP h₀ q φ (N.lv h₀ (k + 1)) := by
    rw [Evec, if_neg (fun h => (DF_ne h).2 rfl), if_neg (fun h => (DF_ne h).1 rfl), if_neg hp1]
  rw [e1, e2, e3, sig, sig, Finset.sum_range_succ]
  ring

/-- The edge vectors close up around every face: around a disk face by `sum_faceEdge`; around the six faces at `h₀`
by the recursion for `σ`, but for the face holding `h₀ → p₅`, whose sum is `σ 6`; and `σ 6 = 0` by (Σ). -/
theorem Evec_cycle (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    {q : Fin N.V → ℝ} (hpos : ∀ f ∈ N.faces, ∀ k, 0 < Real.sin (N.angle q f k))
    (φ : Fin N.V × Fin N.V × Fin N.V → ℝ)
    (hgl : ∀ x y, DF N h₀ x y → DF N h₀ y x → Ehat q φ y x = -Ehat q φ x y) (f : Fin N.V × Fin N.V × Fin N.V)
    (hf : f ∈ N.faces) :
    Evec h₀ q φ f.1 f.2.1 + Evec h₀ q φ f.2.1 f.2.2 + Evec h₀ q φ f.2.2 f.1 = 0 := by
  -- the face holding `h₀ → p₅`
  obtain ⟨f₅, hf₅, j₅, h51, h52⟩ := FlatMargins.exists_face_of_dedge
    (dedges_of_mem_linkArcs (lv_arc hN hL 5)).1
  -- each face sum: `σ 6` at `f₅`, `0` elsewhere
  have hval : ∀ g ∈ N.faces, ∑ j, Evec h₀ q φ (N.faceVertex g j) (N.faceVertex g (j + 1)) =
      if g = f₅ then sig h₀ q φ 6 else 0 := by
    intro g hg
    by_cases hh : ∃ a, N.faceVertex g a = h₀
    · obtain ⟨a, ha⟩ := hh
      obtain ⟨k, hk, hk1, hk2⟩ := hub_opposite hN hL hg ha
      rw [h6] at hk
      rw [Evec_hub_sum hN hL h6 q φ ha hk hk1 hk2]
      by_cases hk5 : k = 5
      · subst hk5
        have hg5 : g = f₅ := by
          refine face_eq_of_dedge hN hg hf₅ (d := (h₀, N.lv h₀ 5)) ?_ ?_
          · have e := corner_mem_fedges g a
            rwa [ha, ← hk1] at e
          · have e := corner_mem_fedges f₅ (j₅ + 1)
            rwa [fin3_add_one_add_one, h51, h52] at e
        rw [if_pos hg5, show (5 : ℕ) + 1 = 6 * 1 + 0 from rfl, FlatMargins.lv_six_mul_add hN hL h6,
          sigP_lv hN hL h6 q φ (by norm_num : 0 < 6)]
        simp [sig]
      · have hne : g ≠ f₅ := by
          rintro rfl
          have hj : j₅ + 1 = a := corner_inj hN hg (h51.trans ha.symm)
          rw [← hj, fin3_add_one_add_one, h52] at hk1
          rw [FlatMargins.lv_eq_iff hN hL h6] at hk1
          omega
        rw [if_neg hne, sigP_lv hN hL h6 q φ (by omega : k + 1 < 6), sub_self]
    · have hne : g ≠ f₅ := by
        rintro rfl
        exact hh ⟨j₅ + 1, h51⟩
      rw [if_neg hne]
      simp only [Evec_disk hN q φ hg hh]
      rw [← Finset.mul_sum, sum_faceEdge (hpos g hg), mul_zero]
  -- (Σ): the face sums add to `0`
  have hsum := sum_faces_eq_zero hN (Evec h₀ q φ) (fun x y hxy => Evec_swap hN hL h6 q φ hgl hxy)
  rw [List.map_congr_left fun g hg => (face_sum_eq _ g).trans (hval g hg),
    List.sum_map_eq_nsmul_single f₅ _ (fun g hne _ => if_neg hne),
    @List.count_eq_one_of_mem _ instBEqOfDecidableEq _ _ _ (faces_nodup hN) hf₅, if_pos rfl, one_smul] at hsum
  rw [face_sum_eq (Evec h₀ q φ) f, hval f hf, hsum]
  split_ifs <;> rfl

/-- A map of the vertices into the plane with edge vectors `z y − z x` the edge vectors `E(x, y)`. -/
theorem exists_z (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} (h6 : N.deg h₀ = 6) {q : Fin N.V → ℝ}
    (hpos : ∀ f ∈ N.faces, ∀ k, 0 < Real.sin (N.angle q f k)) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ)
    (hgl : ∀ x y, DF N h₀ x y → DF N h₀ y x → Ehat q φ y x = -Ehat q φ x y) :
    ∃ z : Fin N.V → ℂ, ∀ x y, (x, y) ∈ N.dedges → z y - z x = Evec h₀ q φ x y := by
  obtain ⟨hN, hC, hL, hE, -, -⟩ := isPrimeSixNet_parts hP
  have hanti := fun x y (hxy : (x, y) ∈ N.dedges) => Evec_swap hN (hL h₀) h6 q φ hgl hxy
  have hcyc := Evec_cycle hN (hL h₀) h6 hpos φ hgl
  obtain ⟨a, ha⟩ := exists_potential hN hC hL hE (fun x y => (Evec h₀ q φ x y).re)
    (fun x y hxy => by beta_reduce; rw [hanti x y hxy, Complex.neg_re])
    (fun f hf => by
      have e := congrArg Complex.re (hcyc f hf)
      simpa only [Complex.add_re, Complex.zero_re] using e)
  obtain ⟨b, hb⟩ := exists_potential hN hC hL hE (fun x y => (Evec h₀ q φ x y).im)
    (fun x y hxy => by beta_reduce; rw [hanti x y hxy, Complex.neg_im])
    (fun f hf => by
      have e := congrArg Complex.im (hcyc f hf)
      simpa only [Complex.add_im, Complex.zero_im] using e)
  refine ⟨fun v => (a v : ℂ) + (b v : ℂ) * Complex.I, fun x y hxy => ?_⟩
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one]
    rw [ha x y hxy]
    ring
  · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
    rw [hb x y hxy]
    ring

/-! ## The turn at a pin -/

theorem faceEdge_ne_zero (q : Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) : faceEdge q f j ≠ 0 := by
  rw [faceEdge]
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (side_pos q f _).ne') fun h => ?_
  have e := norm_dir q f j
  rw [h, norm_zero] at e
  exact zero_ne_one e

theorem mem_dedges_of_DF {h₀ x y : Fin N.V} (h : DF N h₀ x y) : (x, y) ∈ N.dedges := by
  obtain ⟨f, hf, -, hm⟩ := h
  exact mem_dedges_of_mem hf hm

theorem Evec_of_DF {h₀ : Fin N.V} (q : Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ) {x y : Fin N.V}
    (h : DF N h₀ x y) : Evec h₀ q φ x y = Ehat q φ x y := by
  rw [Evec, if_pos h]

theorem prod_out_ite (hN : N.ClosedOriented) {M : Type*} [CommMonoid M] {w y : Fin N.V}
    (hd : (w, y) ∈ N.dedges) (a : M) :
    ((N.dedges.filter fun d => d.1 = w).map fun d => if d.2 = y then a else 1).prod = a := by
  rw [List.prod_map_eq_pow_single (w, y)]
  · rw [@List.count_eq_one_of_mem _ instBEqOfDecidableEq _ _ _ ((closedOriented_parts hN).1.filter _)
      (List.mem_filter.2 ⟨hd, by simp⟩)]
    simp
  · intro d hne hdm
    rw [if_neg]
    intro h2
    exact hne (Prod.ext (of_decide_eq_true (List.mem_filter.1 hdm).2) h2)

theorem cast_lprod {ι : Type*} (l : List ι) (g : ι → ℝ) :
    (((l.map g).prod : ℝ) : ℂ) = (l.map fun i => (g i : ℂ)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The last step of the turn: from `E₋ = R e^{iS} · (−E₊)`, `R > 0`, `E₊ = R⁻¹ e^{i(π − S)} E₋`. -/
theorem turn_algebra {Epp Epn PC : ℂ} {R S : ℝ} (hR : 0 < R)
    (hPC : PC = (R : ℂ) * Complex.exp ((S : ℂ) * Complex.I)) (key : Epn = PC * -Epp) :
    Epp = ((R⁻¹ : ℝ) : ℂ) * Complex.exp (((π - S : ℝ) : ℂ) * Complex.I) * Epn := by
  subst key hPC
  have hexp : Complex.exp (((π - S : ℝ) : ℂ) * Complex.I) * Complex.exp ((S : ℂ) * Complex.I) = -1 := by
    rw [← Complex.exp_add, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  have hu : ((R⁻¹ : ℝ) : ℂ) * (R : ℂ) = 1 := by
    rw [Complex.ofReal_inv]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne')
  linear_combination (Epp * (((R⁻¹ : ℝ) : ℂ) * (R : ℂ))) * hexp - Epp * hu

/-- The turn at a vertex `p` whose edge to `pn` no disk face holds but whose edge from `pn` one does, whose edge from
`pp` no disk face holds but whose edge to `pp` one does, and each of whose other edges but the one to `h₀` both of
whose faces are disk faces: `Ê(p, pp)` is `Ê(pn, p)` turned by `π` less the disk faces' angles at `p` and scaled by a
positive factor, the product of their sides' ratios. -/
theorem turn_core (hN : N.ClosedOriented) {h₀ : Fin N.V} {q : Fin N.V → ℝ}
    (hpos : ∀ f ∈ N.faces, ∀ k, 0 < Real.sin (N.angle q f k)) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ)
    (hgl : ∀ x y, DF N h₀ x y → DF N h₀ y x → Ehat q φ y x = -Ehat q φ x y) {p pn pp : Fin N.V}
    (hpn : (p, pn) ∈ N.dedges) (hpp : (p, pp) ∈ N.dedges) (hne : pn ≠ pp)
    (n1 : ¬DF N h₀ p pn) (d1 : DF N h₀ pn p) (n5 : ¬DF N h₀ pp p) (d5 : DF N h₀ p pp)
    (hother : ∀ y, (p, y) ∈ N.dedges → y ≠ pn → y ≠ pp → y ≠ h₀ → DF N h₀ p y ∧ DF N h₀ y p) :
    ∃ r : ℝ, 0 < r ∧ Ehat q φ p pp =
      (r : ℂ) * Complex.exp (((π - BlendLoad.cornerStar N
        (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q F j) p : ℝ) : ℂ) * Complex.I) *
        Ehat q φ pn p := by
  have hpn0 : pn ≠ h₀ := (DF_ne d1).1
  have hpp0 : pp ≠ h₀ := (DF_ne d5).2
  -- the factors on the out-edges, termwise
  have hterm : ∀ d ∈ N.dedges.filter (fun d => d.1 = p),
      (if DF N h₀ d.1 d.2 then -Ehat q φ d.1 d.2 else 1) * (if d.2 = pn then Ehat q φ pn p else 1) =
        (if DF N h₀ d.2 d.1 then Ehat q φ d.2 d.1 else 1) * (if d.2 = pp then -Ehat q φ p pp else 1) := by
    rintro ⟨x, y⟩ hd
    obtain ⟨hd, hx⟩ := List.mem_filter.1 hd
    have hx : x = p := of_decide_eq_true hx
    dsimp only
    rw [hx]
    rw [hx] at hd
    by_cases h1 : y = pn
    · rw [h1, if_neg n1, if_pos rfl, if_pos d1, if_neg hne, one_mul, mul_one]
    · by_cases h2 : y = pp
      · rw [h2, if_pos d5, if_neg (Ne.symm hne), if_neg n5, if_pos rfl, one_mul, mul_one]
      · by_cases h3 : y = h₀
        · rw [h3, if_neg (fun h => (DF_ne h).2 rfl), if_neg (Ne.symm hpn0), if_neg (fun h => (DF_ne h).1 rfl),
            if_neg (Ne.symm hpp0)]
        · obtain ⟨e1, e2⟩ := hother y hd h1 h2 h3
          rw [if_pos e1, if_neg h1, if_pos e2, if_neg h2, hgl _ _ e1 e2]
  have hprod := congrArg List.prod (List.map_congr_left hterm)
  rw [List.prod_map_mul, List.prod_map_mul, prod_out_ite hN hpn, prod_out_ite hN hpp] at hprod
  -- the out-edges' product over the corners at `p`
  have hout : ((N.dedges.filter fun d => d.1 = p).map fun d =>
      if DF N h₀ d.1 d.2 then -Ehat q φ d.1 d.2 else 1).prod =
      (N.faces.map fun f => ∏ j, if N.faceVertex f j = p then
        (if ∃ a, N.faceVertex f a = h₀ then 1 else -(Complex.exp ((φ f : ℂ) * Complex.I) * faceEdge q f j))
        else 1).prod := by
    rw [prod_out_eq]
    refine congrArg List.prod (List.map_congr_left fun f hf => Finset.prod_congr rfl fun j _ => ?_)
    dsimp only
    by_cases hj : N.faceVertex f j = p
    · rw [if_pos hj, if_pos hj]
      by_cases hh : ∃ a, N.faceVertex f a = h₀
      · have hD : ¬DF N h₀ p (N.faceVertex f (j + 1)) := by
          have e := not_DF_corner hN hf hh j
          rwa [hj] at e
        rw [if_neg hD, if_pos hh]
      · have hD : DF N h₀ p (N.faceVertex f (j + 1)) := by
          have e := DF_corner hf hh j
          rwa [hj] at e
        rw [if_pos hD, if_neg hh, ← hj, Ehat_eq hN q φ hf]
    · rw [if_neg hj, if_neg hj]
  -- the in-edges' product over the corners at `p`
  have hin : ((N.dedges.filter fun d => d.1 = p).map fun d =>
      if DF N h₀ d.2 d.1 then Ehat q φ d.2 d.1 else 1).prod =
      (N.faces.map fun f => ∏ j, if N.faceVertex f j = p then
        (if ∃ a, N.faceVertex f a = h₀ then 1 else -(Complex.exp ((φ f : ℂ) * Complex.I) * faceEdge q f j))
        else 1).prod *
      (N.faces.map fun f => ∏ j, if N.faceVertex f j = p then
        (if ∃ a, N.faceVertex f a = h₀ then 1 else
          ((N.side q f (j + 1) / N.side q f (j + 2) : ℝ) : ℂ) *
            Complex.exp (((N.angle q f j : ℝ) : ℂ) * Complex.I)) else 1).prod := by
    rw [show ((N.dedges.filter fun d => d.1 = p).map fun d =>
        if DF N h₀ d.2 d.1 then Ehat q φ d.2 d.1 else 1) =
        (((N.dedges.filter fun d => d.1 = p).map Prod.swap).map fun d =>
          if DF N h₀ d.1 d.2 then Ehat q φ d.1 d.2 else 1) by
      rw [List.map_map]; rfl]
    rw [((perm_in_out hN p).map _).prod_eq, prod_in_eq, ← List.prod_map_mul]
    refine congrArg List.prod (List.map_congr_left fun f hf => ?_)
    beta_reduce
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : N.faceVertex f j = p
    · rw [if_pos hj, if_pos hj, if_pos hj]
      by_cases hh : ∃ a, N.faceVertex f a = h₀
      · have hD : ¬DF N h₀ (N.faceVertex f (j + 2)) p := by
          have e := not_DF_corner hN hf hh (j + 2)
          rwa [fin3_add_two_add_one, hj] at e
        rw [if_neg hD, if_pos hh, if_pos hh, mul_one]
      · have hD : DF N h₀ (N.faceVertex f (j + 2)) p := by
          have e := DF_corner hf hh (j + 2)
          rwa [fin3_add_two_add_one, hj] at e
        rw [if_pos hD, if_neg hh, if_neg hh]
        have e := Ehat_eq hN q φ hf (j + 2)
        rw [fin3_add_two_add_one, hj] at e
        rw [e, faceEdge, faceEdge, fin3_add_two_add_two, dir_add_two (hpos f hf) j]
        have hs : ((N.side q f (j + 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (side_pos q f _).ne'
        rw [Complex.ofReal_div]
        field_simp
    · rw [if_neg hj, if_neg hj, if_neg hj, mul_one]
  -- the in-edges' turn and scale
  have hR : 0 < (N.faces.map fun f => ∏ j, if N.faceVertex f j = p then
      (if ∃ a, N.faceVertex f a = h₀ then 1 else N.side q f (j + 1) / N.side q f (j + 2)) else 1).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hx
    apply Finset.prod_pos
    intro j _
    split_ifs
    · exact one_pos
    · exact div_pos (side_pos q f _) (side_pos q f _)
    · exact one_pos
  have hPC : (N.faces.map fun f => ∏ j, if N.faceVertex f j = p then
      (if ∃ a, N.faceVertex f a = h₀ then 1 else
        ((N.side q f (j + 1) / N.side q f (j + 2) : ℝ) : ℂ) *
          Complex.exp (((N.angle q f j : ℝ) : ℂ) * Complex.I)) else 1).prod =
      (((N.faces.map fun f => ∏ j, if N.faceVertex f j = p then
        (if ∃ a, N.faceVertex f a = h₀ then 1 else N.side q f (j + 1) / N.side q f (j + 2)) else 1).prod : ℝ) : ℂ) *
        Complex.exp (((BlendLoad.cornerStar N
          (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q F j) p : ℝ) : ℂ) * Complex.I) := by
    rw [cast_lprod, BlendLoad.cornerStar, exp_lsum_mul_I, ← List.prod_map_mul]
    refine congrArg List.prod (List.map_congr_left fun f _ => ?_)
    beta_reduce
    rw [Complex.ofReal_prod, exp_fsum_mul_I, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  -- cancel the out-edges' product
  have hPA : (N.faces.map fun f => ∏ j, if N.faceVertex f j = p then
      (if ∃ a, N.faceVertex f a = h₀ then 1 else -(Complex.exp ((φ f : ℂ) * Complex.I) * faceEdge q f j)) else 1).prod ≠
      0 := by
    apply List.prod_ne_zero
    intro h0
    obtain ⟨f, -, hf0⟩ := List.mem_map.1 h0
    obtain ⟨j, -, hj0⟩ := Finset.prod_eq_zero_iff.1 hf0
    split_ifs at hj0
    all_goals first
      | exact one_ne_zero hj0
      | exact neg_ne_zero.2 (mul_ne_zero (Complex.exp_ne_zero _) (faceEdge_ne_zero q f j)) hj0
  rw [hout, hin] at hprod
  exact ⟨_, inv_pos.2 hR, turn_algebra hR hPC (mul_left_cancel₀ hPA (hprod.trans (mul_assoc _ _ _)))⟩

/-- **(T).** At each pin `pᵢ`, the edge `pᵢ → pᵢ₋₁` is the edge `pᵢ₊₁ → pᵢ` turned by `π` less the sector at `pᵢ` and
scaled by a positive factor. -/
theorem turn_at_pin (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h6 : N.deg h₀ = 6)
    {q : Fin N.V → ℝ} (hpos : ∀ f ∈ N.faces, ∀ k, 0 < Real.sin (N.angle q f k))
    (φ : Fin N.V × Fin N.V × Fin N.V → ℝ)
    (hgl : ∀ x y, DF N h₀ x y → DF N h₀ y x → Ehat q φ y x = -Ehat q φ x y) (i : ℕ) :
    ∃ r : ℝ, 0 < r ∧ Ehat q φ (N.lv h₀ i) (N.lv h₀ (i + 5)) =
      (r : ℂ) * Complex.exp (((π - BlendLoad.cornerStar N
        (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q F j) (N.lv h₀ i) : ℝ) : ℂ) *
          Complex.I) * Ehat q φ (N.lv h₀ (i + 1)) (N.lv h₀ i) := by
  have h6i : N.lv h₀ (i + 5 + 1) = N.lv h₀ i := by
    rw [show i + 5 + 1 = 6 * 1 + i by omega, FlatMargins.lv_six_mul_add hN hL h6]
  have hpp' : (N.lv h₀ (i + 5), N.lv h₀ i) ∈ N.dedges := by
    have e := (dedges_of_mem_linkArcs (lv_arc hN hL (i + 5))).2.1
    rwa [h6i] at e
  have hp0 : N.lv h₀ i ≠ h₀ := (lv_ne hN hL i).1.symm
  refine turn_core hN hpos φ hgl (dedges_of_mem_linkArcs (lv_arc hN hL i)).2.1
    (show (N.lv h₀ i, N.lv h₀ (i + 5)) ∈ N.dedges from (closedOriented_parts hN).2.1 _ hpp') ?_
    (not_DF_hex hN hL i) (DF_hex_rev hN hL h6 i) ?_ ?_ ?_
  · rw [Ne, FlatMargins.lv_eq_iff hN hL h6]
    omega
  · have e := not_DF_hex hN hL (i + 5)
    rwa [h6i] at e
  · have e := DF_hex_rev hN hL h6 (i + 5)
    rwa [h6i] at e
  · intro y hy h1 h2 h3
    constructor
    · rcases DF_or_hex hN hL hy hp0 h3 with h | ⟨k, hk1, hk2⟩
      · exact h
      · exfalso
        apply h1
        rw [hk2]
        rw [FlatMargins.lv_eq_iff hN hL h6] at hk1 ⊢
        omega
    · rcases DF_or_hex hN hL (show (y, N.lv h₀ i) ∈ N.dedges from (closedOriented_parts hN).2.1 _ hy) h3 hp0
        with h | ⟨k, hk1, hk2⟩
      · exact h
      · exfalso
        apply h2
        rw [hk1]
        rw [FlatMargins.lv_eq_iff hN hL h6] at hk2 ⊢
        omega

/-! ## The development -/

/-- **(D) and (T).** On a prime six-net with hub `h₀` of degree `6`, from a sine margin, with the free vertices joined
to the pins and flat: a map of the vertices into the plane developing every disk face congruently and
counterclockwise, and turning at every pin `pᵢ` by `π` less its sector:
`z pᵢ₋₁ − z pᵢ = r e^{i(π − sector)} (z pᵢ − z pᵢ₊₁)`, `r > 0`. -/
theorem exists_development (hP : N.IsPrimeSixNet) {h₀ : Fin N.V} (h6 : N.deg h₀ = 6) {q : Fin N.V → ℝ} {τ : ℝ}
    (hτ : 0 < τ) (hS : N.SineMargin q τ)
    (hPC : N.PinnedConnected (Finset.univ.filter fun v => v ≠ h₀ ∧ N.adjB h₀ v = false))
    (hF : ∀ v ∈ Finset.univ.filter (fun v => v ≠ h₀ ∧ N.adjB h₀ v = false), N.angleExcess q v = 0) :
    ∃ z : Fin N.V → ℂ,
      (∀ f ∈ N.faces, (¬∃ a, N.faceVertex f a = h₀) → ∀ j : Fin 3,
        ‖z (N.faceVertex f (j + 1)) - z (N.faceVertex f j)‖ =
            Real.exp (q (N.faceVertex f j) + q (N.faceVertex f (j + 1))) ∧
          z (N.faceVertex f (j + 2)) - z (N.faceVertex f j) =
            ((Real.exp (q (N.faceVertex f j) + q (N.faceVertex f (j + 2))) /
                Real.exp (q (N.faceVertex f j) + q (N.faceVertex f (j + 1))) : ℝ) : ℂ) *
              Complex.exp (((N.angle q f j : ℝ) : ℂ) * Complex.I) *
              (z (N.faceVertex f (j + 1)) - z (N.faceVertex f j))) ∧
      ∀ i : ℕ, ∃ r : ℝ, 0 < r ∧
        z (N.lv h₀ (i + 5)) - z (N.lv h₀ i) =
          (r : ℂ) * Complex.exp (((π - BlendLoad.cornerStar N
            (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else N.angle q F j) (N.lv h₀ i) : ℝ) : ℂ) *
              Complex.I) * (z (N.lv h₀ i) - z (N.lv h₀ (i + 1))) := by
  obtain ⟨hN, -, hL, -, -, -⟩ := isPrimeSixNet_parts hP
  have hpos : ∀ f ∈ N.faces, ∀ k, 0 < Real.sin (N.angle q f k) := fun f hf k => hτ.trans_le (hS f hf k)
  obtain ⟨φ, hgl⟩ := exists_face_angles hP hpos hPC hF
  obtain ⟨z, hz⟩ := exists_z hP h6 hpos φ hgl
  refine ⟨z, fun f hf hno j => ?_, fun i => ?_⟩
  · refine develop_of_faceEdge (hpos f hf) (u := Complex.exp ((φ f : ℂ) * Complex.I))
      (Complex.norm_exp_ofReal_mul_I _) (fun k => ?_) j
    rw [hz _ _ (mem_dedges_of_mem hf (corner_mem_fedges f k)), Evec_disk hN q φ hf hno]
  · obtain ⟨r, hr, he⟩ := turn_at_pin hN (hL h₀) h6 hpos φ hgl i
    have h6i : N.lv h₀ (i + 5 + 1) = N.lv h₀ i := by
      rw [show i + 5 + 1 = 6 * 1 + i by omega, FlatMargins.lv_six_mul_add hN (hL h₀) h6]
    have hd5 : DF N h₀ (N.lv h₀ i) (N.lv h₀ (i + 5)) := by
      have e := DF_hex_rev hN (hL h₀) h6 (i + 5)
      rwa [h6i] at e
    have hd1 := DF_hex_rev hN (hL h₀) h6 i
    rw [hz _ _ (mem_dedges_of_DF hd5), hz _ _ (mem_dedges_of_DF hd1), Evec_of_DF q φ hd5, Evec_of_DF q φ hd1]
    exact ⟨r, hr, he⟩

end

end FixedSep.Develop
