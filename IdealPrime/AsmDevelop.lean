import IdealPrime.AsmHub
import FixedSep.Embed

/-!
# The assembly, packet A2: the development

G1 spec `notes/g1-specs/2026-11-06-idealprime-asm-develop.md` (addendum to
`notes/g1-specs/2026-11-06-idealprime-assembly.md`). F's packet 3 (`FixedSep/Develop.lean`) with the lengths
`exp(q a + q b)` replaced by any lengths `L x y` symmetric on the directed edges, triangle inequalities on every face,
and the hub of any degree `n = N.deg h₀ ≥ 3` (F: `6`):

* `sideL`, `angleL`, `dirL`, `faceEdgeL`, …, `EvecL`: F's `side`, `angle`, `dir`, `faceEdge`, …, `Evec` for `L`;
* `lv_add_inj`, `lv_add_congr`, `disk_of_rev_arc`, `DF_rev_arc`: the `n`-general hub lemmas, for F's `lv_eq_iff`,
  `disk_of_hexagon`, `DF_hex_rev`;
* `exists_developmentL`: (D) on the disk faces and (T) at the pins.

For `R : Realizable N` the lengths are `Lx`: `R.len`, but `big` on the edges at `vinf`, so that the faces at `vinf`
are triangles by construction and nothing is asked of `R` there; only disk faces and masked angle sums reach
`Realizable.exists_development`.
-/

set_option autoImplicit false

namespace IdealPrime.AsmDev

open FixedSep Net DualCocycle FixedSep.Develop
open scoped Real

noncomputable section

variable {N : Net}

/-! ## A face in the plane -/

/-- The side opposite corner `j` of face `f`: `L` from corner `j + 1` to corner `j + 2`. -/
def sideL (L : Fin N.V → Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) : ℝ :=
  L (N.faceVertex f (j + 1)) (N.faceVertex f (j + 2))

/-- The angle at corner `j` of face `f`, opposite `sideL L f j`. -/
def angleL (L : Fin N.V → Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) : ℝ :=
  triAngle (sideL L f j) (sideL L f (j + 1)) (sideL L f (j + 2))

theorem triStrict_rotL {L : Fin N.V → Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : TriStrict (sideL L f 0) (sideL L f 1) (sideL L f 2)) (j : Fin 3) :
    TriStrict (sideL L f j) (sideL L f (j + 1)) (sideL L f (j + 2)) := by
  fin_cases j
  · exact hf
  · show TriStrict (sideL L f 1) (sideL L f 2) (sideL L f 0)
    exact hf.rot
  · show TriStrict (sideL L f 2) (sideL L f 0) (sideL L f 1)
    exact hf.rot.rot

theorem sideL_pos {L : Fin N.V → Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : TriStrict (sideL L f 0) (sideL L f 1) (sideL L f 2)) (j : Fin 3) : 0 < sideL L f j :=
  (triStrict_rotL hf j).1

theorem angleL_sum {L : Fin N.V → Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : TriStrict (sideL L f 0) (sideL L f 1) (sideL L f 2)) : ∑ j, angleL L f j = π := by
  rw [Fin.sum_univ_three]
  exact triAngle_add_add hf

/-- The unit direction of the edge from corner `j` to corner `j + 1` of face `f` placed counterclockwise with the
edge `0 → 1` along the positive real axis. -/
def dirL (L : Fin N.V → Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) : Fin 3 → ℂ :=
  ![1, -Complex.exp (((-angleL L f 1 : ℝ) : ℂ) * Complex.I),
    -Complex.exp (((angleL L f 0 : ℝ) : ℂ) * Complex.I)]

/-- The edge vector from corner `j` to corner `j + 1` in the placement. -/
def faceEdgeL (L : Fin N.V → Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) : ℂ :=
  ((sideL L f (j + 2) : ℝ) : ℂ) * dirL L f j

theorem norm_dirL (L : Fin N.V → Fin N.V → ℝ) (f : Fin N.V × Fin N.V × Fin N.V) (j : Fin 3) :
    ‖dirL L f j‖ = 1 := by
  fin_cases j <;> simp [dirL, Complex.norm_exp]

theorem dir_add_twoL {L : Fin N.V → Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : TriStrict (sideL L f 0) (sideL L f 1) (sideL L f 2)) (j : Fin 3) :
    dirL L f (j + 2) = -Complex.exp (((angleL L f j : ℝ) : ℂ) * Complex.I) * dirL L f j := by
  have hs := angleL_sum hf
  rw [Fin.sum_univ_three] at hs
  fin_cases j
  · simp [dirL]
  · show dirL L f 0 = -Complex.exp (((angleL L f 1 : ℝ) : ℂ) * Complex.I) * dirL L f 1
    simp only [dirL, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [neg_mul_neg, ← Complex.exp_add]
    push_cast
    ring_nf
    simp
  · show dirL L f 1 = -Complex.exp (((angleL L f 2 : ℝ) : ℂ) * Complex.I) * dirL L f 2
    simp only [dirL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]
    have h2 : (((angleL L f 2 : ℝ) : ℂ) * Complex.I + ((angleL L f 0 : ℝ) : ℂ) * Complex.I) =
        (π : ℂ) * Complex.I + ((-angleL L f 1 : ℝ) : ℂ) * Complex.I := by
      have : angleL L f 2 + angleL L f 0 = π + -angleL L f 1 := by linarith
      rw [← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add, this, Complex.ofReal_add]
    rw [neg_mul_neg, ← Complex.exp_add, h2, Complex.exp_add, Complex.exp_pi_mul_I]
    ring

/-- The placement closes: the three edge vectors sum to `0`. -/
theorem sum_faceEdgeL {L : Fin N.V → Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : TriStrict (sideL L f 0) (sideL L f 1) (sideL L f 2)) : ∑ j, faceEdgeL L f j = 0 := by
  have h0 := hf
  have h1 := h0.rot
  have hα : angleL L f 0 = triAngle (sideL L f 0) (sideL L f 1) (sideL L f 2) := rfl
  have hβ : angleL L f 1 = triAngle (sideL L f 1) (sideL L f 2) (sideL L f 0) := rfl
  have ha := sideL_pos hf 0
  have hb := sideL_pos hf 1
  have hc := sideL_pos hf 2
  have hK := heronK_pos h0
  rw [Fin.sum_univ_three]
  simp only [faceEdgeL, dirL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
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

/-- (D) from the edge vectors: a map sending each edge `j → j + 1` of a face to its placed edge vector turned by one
unit `u` develops the face congruently and counterclockwise. -/
theorem develop_of_faceEdgeL {L : Fin N.V → Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : TriStrict (sideL L f 0) (sideL L f 1) (sideL L f 2)) {z : Fin N.V → ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    (hz : ∀ j, z (N.faceVertex f (j + 1)) - z (N.faceVertex f j) = u * faceEdgeL L f j) (j : Fin 3) :
    ‖z (N.faceVertex f (j + 1)) - z (N.faceVertex f j)‖ = sideL L f (j + 2) ∧
      z (N.faceVertex f (j + 2)) - z (N.faceVertex f j) =
        ((sideL L f (j + 1) / sideL L f (j + 2) : ℝ) : ℂ) * Complex.exp (((angleL L f j : ℝ) : ℂ) * Complex.I) *
          (z (N.faceVertex f (j + 1)) - z (N.faceVertex f j)) := by
  constructor
  · rw [hz, faceEdgeL, norm_mul, norm_mul, hu, norm_dirL, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sideL_pos hf _)]
    ring
  · have h2 := hz (j + 2)
    rw [fin3_add_two_add_one] at h2
    have hpos : ((sideL L f (j + 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sideL_pos hf _).ne'
    rw [hz, show z (N.faceVertex f (j + 2)) - z (N.faceVertex f j) =
        -(z (N.faceVertex f j) - z (N.faceVertex f (j + 2))) by ring, h2, faceEdgeL, faceEdgeL,
      fin3_add_two_add_two, dir_add_twoL hf j, Complex.ofReal_div]
    field_simp

/-! ## The turn across an edge -/

/-- The unit direction of `x → y` in the placement of the face holding it. -/
def edgeDirL (L : Fin N.V → Fin N.V → ℝ) (x y : Fin N.V) : ℂ := atDedge N (fun f j => dirL L f j) x y

/-- The turn across `x → y`: `−edgeDirL(x, y)/edgeDirL(y, x)`. -/
def edgeTurnL (L : Fin N.V → Fin N.V → ℝ) (x y : Fin N.V) : ℂ := -edgeDirL L x y / edgeDirL L y x

/-- An antisymmetric angle of the turn: `arg ζ(x, y)` when `x < y`. -/
def kappaL (L : Fin N.V → Fin N.V → ℝ) (x y : Fin N.V) : ℝ :=
  if x < y then Complex.arg (edgeTurnL L x y) else -Complex.arg (edgeTurnL L y x)

theorem norm_edgeDirL (hN : N.ClosedOriented) (L : Fin N.V → Fin N.V → ℝ) {x y : Fin N.V}
    (h : (x, y) ∈ N.dedges) : ‖edgeDirL L x y‖ = 1 := by
  obtain ⟨f, hf, j, hx, hy⟩ := FlatMargins.exists_face_of_dedge h
  rw [← hx, ← hy, ← fin3_add_one_add_one j, edgeDirL, atDedge_eq hN _ hf, norm_dirL]

theorem edgeDirL_ne_zero (hN : N.ClosedOriented) (L : Fin N.V → Fin N.V → ℝ) {x y : Fin N.V}
    (h : (x, y) ∈ N.dedges) : edgeDirL L x y ≠ 0 := by
  intro h0
  have h1 := norm_edgeDirL hN L h
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

theorem norm_edgeTurnL (hN : N.ClosedOriented) (L : Fin N.V → Fin N.V → ℝ) {x y : Fin N.V}
    (h : (x, y) ∈ N.dedges) : ‖edgeTurnL L x y‖ = 1 := by
  rw [edgeTurnL, norm_div, norm_neg, norm_edgeDirL hN L h,
    norm_edgeDirL hN L ((closedOriented_parts hN).2.1 _ h), div_one]

theorem exp_kappaL (hN : N.ClosedOriented) (L : Fin N.V → Fin N.V → ℝ) {x y : Fin N.V} (h : (x, y) ∈ N.dedges) :
    Complex.exp ((kappaL L x y : ℂ) * Complex.I) = edgeTurnL L x y := by
  have h' : (y, x) ∈ N.dedges := (closedOriented_parts hN).2.1 _ h
  unfold kappaL
  split_ifs with hxy
  · have e := Complex.norm_mul_exp_arg_mul_I (edgeTurnL L x y)
    rwa [norm_edgeTurnL hN L h, Complex.ofReal_one, one_mul] at e
  · have e := Complex.norm_mul_exp_arg_mul_I (edgeTurnL L y x)
    rw [norm_edgeTurnL hN L h', Complex.ofReal_one, one_mul] at e
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, e, edgeTurnL, edgeTurnL, inv_div, div_neg, neg_div]

theorem kappaL_swap (L : Fin N.V → Fin N.V → ℝ) {x y : Fin N.V} (hxy : x ≠ y) :
    kappaL L y x = -kappaL L x y := by
  unfold kappaL
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [if_neg (lt_asymm h), if_pos h]
  · rw [if_pos h, if_neg (lt_asymm h), neg_neg]

/-- Around every vertex the turns multiply to `e^{−i·(angle sum)}`. -/
theorem exp_div_kappaL (hN : N.ClosedOriented) {L : Fin N.V → Fin N.V → ℝ}
    (htri : ∀ f ∈ N.faces, TriStrict (sideL L f 0) (sideL L f 1) (sideL L f 2)) (v : Fin N.V) :
    Complex.exp (((((N.dedges.filter fun d => d.1 = v).map fun d => kappaL L d.1 d.2).sum : ℝ) : ℂ) *
        Complex.I) =
      Complex.exp ((((N.faces.map fun f => ∑ j, if N.faceVertex f j = v then -angleL L f j else 0).sum :
        ℝ) : ℂ) * Complex.I) := by
  set Ls := N.dedges.filter fun d => d.1 = v with hLs
  have hmemL : ∀ d ∈ Ls, d ∈ N.dedges := fun d hd => (List.mem_filter.1 hd).1
  have hnum : (Ls.map fun d => -edgeDirL L d.1 d.2).prod =
      (N.faces.map fun f => ∏ j, if N.faceVertex f j = v then -dirL L f j else 1).prod := by
    rw [hLs, prod_out_eq (fun d => -edgeDirL L d.1 d.2) v]
    refine congrArg List.prod (List.map_congr_left fun f hf => Finset.prod_congr rfl fun j _ => ?_)
    dsimp only
    split_ifs with hj
    · rw [← hj, edgeDirL, atDedge_eq hN _ hf]
    · rfl
  have hden : (Ls.map fun d => edgeDirL L d.2 d.1).prod =
      (N.faces.map fun f => ∏ j, if N.faceVertex f j = v then dirL L f (j + 2) else 1).prod := by
    rw [show (Ls.map fun d => edgeDirL L d.2 d.1) = ((Ls.map Prod.swap).map fun d => edgeDirL L d.1 d.2) by
      rw [List.map_map]; rfl]
    rw [((perm_in_out hN v).map _).prod_eq, prod_in_eq (fun d => edgeDirL L d.1 d.2) v]
    refine congrArg List.prod (List.map_congr_left fun f hf => Finset.prod_congr rfl fun j _ => ?_)
    dsimp only
    split_ifs with hj
    · have e := atDedge_eq hN (fun f j => dirL L f j) hf (j + 2)
      rw [fin3_add_two_add_one, hj] at e
      rw [edgeDirL, e]
    · rfl
  have hden0 : (Ls.map fun d => edgeDirL L d.2 d.1).prod ≠ 0 := by
    apply List.prod_ne_zero
    intro h0
    obtain ⟨d, hd, hd0⟩ := List.mem_map.1 h0
    exact edgeDirL_ne_zero hN L ((closedOriented_parts hN).2.1 d (hmemL d hd)) hd0
  have hsplit : (N.faces.map fun f => ∏ j, if N.faceVertex f j = v then -dirL L f j else 1).prod =
      (N.faces.map fun f => ∏ j, if N.faceVertex f j = v then dirL L f (j + 2) else 1).prod *
        Complex.exp ((((N.faces.map fun f => ∑ j, if N.faceVertex f j = v then -angleL L f j else 0).sum :
          ℝ) : ℂ) * Complex.I) := by
    rw [exp_lsum_mul_I, ← List.prod_map_mul]
    refine congrArg List.prod (List.map_congr_left fun f hf => ?_)
    rw [exp_fsum_mul_I, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [dir_add_twoL (htri f hf) j]
      simp only [Complex.ofReal_neg, neg_mul, Complex.exp_neg]
      have he := Complex.exp_ne_zero (((angleL L f j : ℝ) : ℂ) * Complex.I)
      field_simp
    · simp
  rw [exp_lsum_mul_I, List.map_congr_left fun d hd => exp_kappaL hN L (hmemL d hd)]
  simp only [edgeTurnL]
  rw [prod_map_div_eq, hnum, hden, hsplit]
  rw [hden] at hden0
  exact mul_div_cancel_left₀ _ hden0

/-- At a vertex with angle sum `2π`, the angles of the turns sum to a multiple of `2π`. -/
theorem div_kappaL_eq (hN : N.ClosedOriented) {L : Fin N.V → Fin N.V → ℝ}
    (htri : ∀ f ∈ N.faces, TriStrict (sideL L f 0) (sideL L f 1) (sideL L f 2)) {v : Fin N.V}
    (hv : (N.faces.map fun f => ∑ j, if N.faceVertex f j = v then angleL L f j else 0).sum = 2 * π) :
    ∃ m : ℤ, ((N.dedges.filter fun d => d.1 = v).map fun d => kappaL L d.1 d.2).sum = 2 * π * m := by
  have h := exp_div_kappaL hN htri v
  have hS : (N.faces.map fun f => ∑ j, if N.faceVertex f j = v then -angleL L f j else 0).sum = -(2 * π) := by
    have e : (N.faces.map fun f => ∑ j, if N.faceVertex f j = v then -angleL L f j else 0) =
        N.faces.map fun f => -∑ j, if N.faceVertex f j = v then angleL L f j else 0 := by
      refine List.map_congr_left fun f _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [e, lsum_neg, hv]
  rw [hS] at h
  have h1 : Complex.exp (((((N.dedges.filter fun d => d.1 = v).map fun d => kappaL L d.1 d.2).sum : ℝ) : ℂ) *
      Complex.I) = 1 := by
    rw [h, show (((-(2 * π) : ℝ)) : ℂ) * Complex.I = -(2 * π * Complex.I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_two_pi_mul_I, inv_one]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  refine ⟨n, ?_⟩
  rw [show (n : ℂ) * (2 * π * Complex.I) = (((n : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hn
  rw [Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hn)]
  ring

/-! ## The hub of degree `n` -/

theorem lv_mul_add (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (m r : ℕ) :
    N.lv h₀ (N.deg h₀ * m + r) = N.lv h₀ r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show N.deg h₀ * (m + 1) + r = N.deg h₀ + (N.deg h₀ * m + r) by ring, lv_deg_add hN hL, ih]

theorem lv_mod (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (m : ℕ) :
    N.lv h₀ m = N.lv h₀ (m % N.deg h₀) := by
  conv_lhs => rw [← Nat.div_add_mod m (N.deg h₀)]
  exact lv_mul_add hN hL _ _

theorem lv_eq_iff_mod (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true)
    (hpos : 0 < N.deg h₀) (m k : ℕ) : N.lv h₀ m = N.lv h₀ k ↔ m % N.deg h₀ = k % N.deg h₀ := by
  rw [lv_mod hN hL m, lv_mod hN hL k]
  constructor
  · exact lv_inj hN hL (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos)
  · intro h
    rw [h]

/-- Equal pins stay equal along the link. -/
theorem lv_add_congr (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true)
    (hpos : 0 < N.deg h₀) {k i : ℕ} (h : N.lv h₀ k = N.lv h₀ i) (c : ℕ) : N.lv h₀ (k + c) = N.lv h₀ (i + c) := by
  rw [lv_eq_iff_mod hN hL hpos] at h ⊢
  exact Nat.ModEq.add_right c h

/-- Shifts by less than `n` give different pins. -/
theorem lv_add_inj (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) {i a b : ℕ}
    (ha : a < N.deg h₀) (hb : b < N.deg h₀) (h : N.lv h₀ (i + a) = N.lv h₀ (i + b)) : a = b := by
  have hpos : 0 < N.deg h₀ := by omega
  rw [lv_eq_iff_mod hN hL hpos] at h
  have e := Nat.ModEq.add_left_cancel' i h
  unfold Nat.ModEq at e
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e

/-- `p_{i + n} = p_i`. -/
theorem lv_add_deg (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (i : ℕ) :
    N.lv h₀ (i + N.deg h₀) = N.lv h₀ i := by
  rw [add_comm]
  exact lv_deg_add hN hL i

/-- The face holding a link edge backwards, `p_{i+1} → p_i`, has no corner at `h₀`. -/
theorem disk_of_rev_arc (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true)
    (h3 : 3 ≤ N.deg h₀) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) {j : Fin 3} {i : ℕ}
    (h1 : N.faceVertex f (j + 1) = N.lv h₀ (i + 1)) (h2 : N.faceVertex f (j + 2) = N.lv h₀ i) (a : Fin 3) :
    N.faceVertex f a ≠ h₀ := by
  intro ha
  rcases (show a = j ∨ a = j + 1 ∨ a = j + 2 by fin_cases a <;> fin_cases j <;> decide) with rfl | rfl | rfl
  · have harc := FlatMargins.arc_at hN hf a
    rw [ha, h1, h2] at harc
    obtain ⟨m, -, hm1, hm2⟩ := exists_lv_of_mem hN hL harc
    have e := lv_add_congr hN hL (by omega) hm1 1
    rw [hm2, show i + 1 + 1 = i + 2 by ring] at e
    have := lv_add_inj hN hL (i := i) (a := 0) (b := 2) (by omega) (by omega) (by simpa using e)
    omega
  · exact (lv_ne hN hL (i + 1)).1 (ha.symm.trans h1)
  · exact (lv_ne hN hL i).1 (ha.symm.trans h2)

/-- A disk face holds each link edge backwards, `p_{k+1} → p_k`. -/
theorem DF_rev_arc (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (k : ℕ) : DF N h₀ (N.lv h₀ (k + 1)) (N.lv h₀ k) := by
  obtain ⟨g, hg, j, h1, h2⟩ := FlatMargins.exists_hexagon_face hN hL k
  have hno : ¬∃ a, N.faceVertex g a = h₀ := fun ⟨a, ha⟩ => disk_of_rev_arc hN hL h3 hg h1 h2 a ha
  have e := DF_corner hg hno (j + 1)
  rwa [fin3_add_one_add_one, h1, h2] at e

/-! ## Face angles -/

/-- The placed edge vectors turned by face angles `φ`, summed at a directed edge. -/
def EhatL (L : Fin N.V → Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ) (x y : Fin N.V) : ℂ :=
  atDedge N (fun f j => Complex.exp ((φ f : ℂ) * Complex.I) * faceEdgeL L f j) x y

theorem EhatL_eq (hN : N.ClosedOriented) (L : Fin N.V → Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (j : Fin 3) :
    EhatL L φ (N.faceVertex f j) (N.faceVertex f (j + 1)) =
      Complex.exp ((φ f : ℂ) * Complex.I) * faceEdgeL L f j :=
  atDedge_eq hN _ hf j

/-- Gluing across an edge: when the face angles differ across `x → y` by the turn, the turned placements of the two
faces give opposite vectors on it (the lengths agree by `hsym`). -/
theorem EhatL_glue (hN : N.ClosedOriented) {L : Fin N.V → Fin N.V → ℝ}
    (hsym : ∀ x y, (x, y) ∈ N.dedges → L y x = L x y) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ)
    {f g : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hg : g ∈ N.faces) {x y : Fin N.V}
    (hxf : (x, y) ∈ fedges f) (hyg : (y, x) ∈ fedges g)
    (hζ : Complex.exp (((φ g - φ f : ℝ) : ℂ) * Complex.I) = edgeTurnL L x y) :
    EhatL L φ y x = -EhatL L φ x y := by
  obtain ⟨j, hj1, hj2⟩ := exists_corner_of_mem_fedges hxf
  obtain ⟨k, hk1, hk2⟩ := exists_corner_of_mem_fedges hyg
  have hUx : edgeDirL L x y = dirL L f j := by rw [← hj1, ← hj2, edgeDirL, atDedge_eq hN _ hf]
  have hUy : edgeDirL L y x = dirL L g k := by rw [← hk1, ← hk2, edgeDirL, atDedge_eq hN _ hg]
  have hEx : EhatL L φ x y = Complex.exp ((φ f : ℂ) * Complex.I) * faceEdgeL L f j := by
    rw [← hj1, ← hj2, EhatL_eq hN L φ hf]
  have hEy : EhatL L φ y x = Complex.exp ((φ g : ℂ) * Complex.I) * faceEdgeL L g k := by
    rw [← hk1, ← hk2, EhatL_eq hN L φ hg]
  have hsf : sideL L f (j + 2) = L x y := by
    rw [sideL, fin3_add_two_add_one, fin3_add_two_add_two, hj1, hj2]
  have hsg : sideL L g (k + 2) = L x y := by
    rw [sideL, fin3_add_two_add_one, fin3_add_two_add_two, hk1, hk2]
    exact hsym x y (mem_dedges_of_mem hf hxf)
  have hdg : dirL L g k ≠ 0 := by
    intro h
    have e := norm_dirL L g k
    rw [h, norm_zero] at e
    exact zero_ne_one e
  rw [edgeTurnL, hUx, hUy] at hζ
  have hφ : Complex.exp ((φ g : ℂ) * Complex.I) =
      Complex.exp ((φ f : ℂ) * Complex.I) * (-dirL L f j / dirL L g k) := by
    rw [← hζ, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hEx, hEy, faceEdgeL, faceEdgeL, hsf, hsg, hφ]
  field_simp

/-- Face angles gluing the placements across every edge both of whose faces are disk faces. -/
theorem exists_face_anglesL (hN : N.ClosedOriented) (hC : N.connectedB = true) (hL : ∀ w, N.linkCycleB w = true)
    (hE : N.eulerB = true) {h₀ : Fin N.V} {L : Fin N.V → Fin N.V → ℝ}
    (hsym : ∀ x y, (x, y) ∈ N.dedges → L y x = L x y)
    (htri : ∀ f ∈ N.faces, TriStrict (sideL L f 0) (sideL L f 1) (sideL L f 2))
    (hPC : N.PinnedConnected (Finset.univ.filter fun v => v ≠ h₀ ∧ N.adjB h₀ v = false))
    (hF : ∀ v ∈ Finset.univ.filter (fun v => v ≠ h₀ ∧ N.adjB h₀ v = false),
      (N.faces.map fun f => ∑ j, if N.faceVertex f j = v then angleL L f j else 0).sum = 2 * π) :
    ∃ φ : Fin N.V × Fin N.V × Fin N.V → ℝ,
      ∀ x y, DF N h₀ x y → DF N h₀ y x → EhatL L φ y x = -EhatL L φ x y := by
  obtain ⟨κ₁, hκ₁, hdiv₁, hk₁⟩ := exists_correction hN hPC (kappaL L)
    (fun x y hxy => kappaL_swap L (fst_ne_snd_of_mem_dedges hN hxy))
    (fun v hv => div_kappaL_eq hN htri (hF v hv))
  obtain ⟨κ, hκ, hdiv, hκeq⟩ := exists_masked hN h₀ κ₁ hκ₁
    (fun v hv hadj => hdiv₁ v (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv, hadj⟩))
  obtain ⟨φ₀, hφ₀⟩ := exists_face_potential hN hC hL hE (fun x y => -κ x y)
    (fun x y hxy => by beta_reduce; rw [hκ x y hxy]) (fun w => by rw [lsum_neg, hdiv w, neg_zero])
  refine ⟨fun f => if h : f ∈ N.faces then φ₀ ⟨f, h⟩ else 0, fun x y hxy hyx => ?_⟩
  have hI := hκeq x y hxy hyx
  obtain ⟨f, hf, -, hxf⟩ := hxy
  obtain ⟨g, hg, -, hyg⟩ := hyx
  apply EhatL_glue hN hsym _ hf hg hxf hyg
  have e := hφ₀ ⟨f, hf⟩ ⟨g, hg⟩ x y hxf hyg
  obtain ⟨k, hk⟩ := hk₁ x y
  have e2 : φ₀ ⟨g, hg⟩ - φ₀ ⟨f, hf⟩ = kappaL L x y + 2 * π * k := by
    beta_reduce at e
    rw [← hk, ← hI]
    linarith
  rw [dif_pos hg, dif_pos hf, e2, ← exp_kappaL hN L (mem_dedges_of_mem hf hxf)]
  push_cast
  rw [add_mul, Complex.exp_add, show 2 * (π : ℂ) * (k : ℂ) * Complex.I = (k : ℂ) * (2 * π * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ## The edge vectors -/

/-- `σ k = −Σ_{i<k} Ê(pᵢ₊₁, pᵢ)`: the spoke vector `h₀ → pₖ` built around the boundary from `σ 0 = 0`. -/
def sigL (h₀ : Fin N.V) (L : Fin N.V → Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ) (k : ℕ) : ℂ :=
  -∑ i ∈ Finset.range k, EhatL L φ (N.lv h₀ (i + 1)) (N.lv h₀ i)

/-- The spoke vector at a pin: `σ k` at `pₖ`, `k < n`. -/
def sigPL (h₀ : Fin N.V) (L : Fin N.V → Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ) (p : Fin N.V) : ℂ :=
  ∑ k ∈ Finset.range (N.deg h₀), if N.lv h₀ k = p then sigL h₀ L φ k else 0

/-- The edge vectors: the turned placements on the edges of the disk faces, their negatives on the reverses, and the
spoke vectors on the spokes. -/
def EvecL (h₀ : Fin N.V) (L : Fin N.V → Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ) (x y : Fin N.V) : ℂ :=
  if DF N h₀ x y then EhatL L φ x y else if DF N h₀ y x then -EhatL L φ y x
  else if x = h₀ then sigPL h₀ L φ y else -sigPL h₀ L φ x

theorem sigPL_lv (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true)
    (L : Fin N.V → Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ) {k : ℕ} (hk : k < N.deg h₀) :
    sigPL h₀ L φ (N.lv h₀ k) = sigL h₀ L φ k := by
  unfold sigPL
  rw [Finset.sum_eq_single k]
  · rw [if_pos rfl]
  · intro b hb hbk
    rw [if_neg]
    intro h
    exact hbk (lv_inj hN hL (Finset.mem_range.1 hb) hk h)
  · intro h
    exact absurd (Finset.mem_range.2 hk) h

theorem EvecL_disk (hN : N.ClosedOriented) {h₀ : Fin N.V} (L : Fin N.V → Fin N.V → ℝ)
    (φ : Fin N.V × Fin N.V × Fin N.V → ℝ) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (hno : ¬∃ a, N.faceVertex f a = h₀) (j : Fin 3) :
    EvecL h₀ L φ (N.faceVertex f j) (N.faceVertex f (j + 1)) =
      Complex.exp ((φ f : ℂ) * Complex.I) * faceEdgeL L f j := by
  rw [EvecL, if_pos (DF_corner hf hno j), EhatL_eq hN L φ hf]

theorem EvecL_swap (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (L : Fin N.V → Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ)
    (hgl : ∀ x y, DF N h₀ x y → DF N h₀ y x → EhatL L φ y x = -EhatL L φ x y) {x y : Fin N.V}
    (hd : (x, y) ∈ N.dedges) : EvecL h₀ L φ y x = -EvecL h₀ L φ x y := by
  have hne : x ≠ y := fst_ne_snd_of_mem_dedges hN hd
  unfold EvecL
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
          · exact absurd (DF_rev_arc hN hL h3 k) h2

/-- The sum of the edge vectors around a face with a corner at `h₀`, whose opposite edge is `pₖ → pₖ₊₁`:
`σ(k + 1) − σ̃(pₖ₊₁)`. -/
theorem EvecL_hub_sum (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    (L : Fin N.V → Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ) {f : Fin N.V × Fin N.V × Fin N.V}
    {a : Fin 3} (ha : N.faceVertex f a = h₀) {k : ℕ} (hk : k < N.deg h₀)
    (hk1 : N.lv h₀ k = N.faceVertex f (a + 1)) (hk2 : N.lv h₀ (k + 1) = N.faceVertex f (a + 2)) :
    ∑ j, EvecL h₀ L φ (N.faceVertex f j) (N.faceVertex f (j + 1)) =
      sigL h₀ L φ (k + 1) - sigPL h₀ L φ (N.lv h₀ (k + 1)) := by
  rw [fsum_rot _ a, fin3_add_one_add_one, fin3_add_two_add_one, ha, ← hk1, ← hk2]
  have hp1 : N.lv h₀ (k + 1) ≠ h₀ := (lv_ne hN hL k).2.2
  have e1 : EvecL h₀ L φ h₀ (N.lv h₀ k) = sigL h₀ L φ k := by
    rw [EvecL, if_neg (fun h => (DF_ne h).1 rfl), if_neg (fun h => (DF_ne h).2 rfl), if_pos rfl,
      sigPL_lv hN hL L φ hk]
  have e2 : EvecL h₀ L φ (N.lv h₀ k) (N.lv h₀ (k + 1)) = -EhatL L φ (N.lv h₀ (k + 1)) (N.lv h₀ k) := by
    rw [EvecL, if_neg (not_DF_hex hN hL k), if_pos (DF_rev_arc hN hL h3 k)]
  have e3 : EvecL h₀ L φ (N.lv h₀ (k + 1)) h₀ = -sigPL h₀ L φ (N.lv h₀ (k + 1)) := by
    rw [EvecL, if_neg (fun h => (DF_ne h).2 rfl), if_neg (fun h => (DF_ne h).1 rfl), if_neg hp1]
  rw [e1, e2, e3, sigL, sigL, Finset.sum_range_succ]
  ring

/-- The edge vectors close up around every face: around a disk face by `sum_faceEdgeL`; around the `n` faces at
`h₀` by the recursion for `σ`, but for the face holding `h₀ → p_{n−1}`, whose sum is `σ n`; and `σ n = 0` by (Σ). -/
theorem EvecL_cycle (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    {L : Fin N.V → Fin N.V → ℝ} (htri : ∀ f ∈ N.faces, TriStrict (sideL L f 0) (sideL L f 1) (sideL L f 2))
    (φ : Fin N.V × Fin N.V × Fin N.V → ℝ)
    (hgl : ∀ x y, DF N h₀ x y → DF N h₀ y x → EhatL L φ y x = -EhatL L φ x y) (f : Fin N.V × Fin N.V × Fin N.V)
    (hf : f ∈ N.faces) :
    EvecL h₀ L φ f.1 f.2.1 + EvecL h₀ L φ f.2.1 f.2.2 + EvecL h₀ L φ f.2.2 f.1 = 0 := by
  set n := N.deg h₀ with hn
  -- the face holding `h₀ → p_{n−1}`
  obtain ⟨f₅, hf₅, j₅, h51, h52⟩ := FlatMargins.exists_face_of_dedge
    (dedges_of_mem_linkArcs (lv_arc hN hL (n - 1))).1
  -- each face sum: `σ n` at `f₅`, `0` elsewhere
  have hval : ∀ g ∈ N.faces, ∑ j, EvecL h₀ L φ (N.faceVertex g j) (N.faceVertex g (j + 1)) =
      if g = f₅ then sigL h₀ L φ n else 0 := by
    intro g hg
    by_cases hh : ∃ a, N.faceVertex g a = h₀
    · obtain ⟨a, ha⟩ := hh
      obtain ⟨k, hk, hk1, hk2⟩ := hub_opposite hN hL hg ha
      rw [EvecL_hub_sum hN hL h3 L φ ha hk hk1 hk2]
      by_cases hk5 : k = n - 1
      · subst hk5
        have hg5 : g = f₅ := by
          refine face_eq_of_dedge hN hg hf₅ (d := (h₀, N.lv h₀ (n - 1))) ?_ ?_
          · have e := corner_mem_fedges g a
            rwa [ha, ← hk1] at e
          · have e := corner_mem_fedges f₅ (j₅ + 1)
            rwa [fin3_add_one_add_one, h51, h52] at e
        have hn1 : n - 1 + 1 = n := by omega
        have hl0 : N.lv h₀ n = N.lv h₀ 0 := by simpa using lv_deg_add hN hL 0
        rw [if_pos hg5, hn1, hl0, sigPL_lv hN hL L φ (by omega : 0 < N.deg h₀)]
        simp [sigL]
      · have hne : g ≠ f₅ := by
          rintro rfl
          have hj : j₅ + 1 = a := corner_inj hN hg (h51.trans ha.symm)
          rw [← hj, fin3_add_one_add_one, h52] at hk1
          exact hk5 (lv_inj hN hL hk (by omega) hk1)
        rw [if_neg hne, sigPL_lv hN hL L φ (by omega : k + 1 < N.deg h₀), sub_self]
    · have hne : g ≠ f₅ := by
        rintro rfl
        exact hh ⟨j₅ + 1, h51⟩
      rw [if_neg hne]
      simp only [EvecL_disk hN L φ hg hh]
      rw [← Finset.mul_sum, sum_faceEdgeL (htri g hg), mul_zero]
  -- (Σ): the face sums add to `0`
  have hsum := sum_faces_eq_zero hN (EvecL h₀ L φ) (fun x y hxy => EvecL_swap hN hL h3 L φ hgl hxy)
  rw [List.map_congr_left fun g hg => (face_sum_eq _ g).trans (hval g hg),
    List.sum_map_eq_nsmul_single f₅ _ (fun g hne _ => if_neg hne),
    @List.count_eq_one_of_mem _ instBEqOfDecidableEq _ _ _ (faces_nodup hN) hf₅, if_pos rfl, one_smul] at hsum
  rw [face_sum_eq (EvecL h₀ L φ) f, hval f hf, hsum]
  split_ifs <;> rfl

/-- A map of the vertices into the plane with edge vectors `z y − z x` the edge vectors `EvecL`. -/
theorem exists_zL (hN : N.ClosedOriented) (hC : N.connectedB = true) (hL : ∀ w, N.linkCycleB w = true)
    (hE : N.eulerB = true) {h₀ : Fin N.V} {L : Fin N.V → Fin N.V → ℝ}
    (htri : ∀ f ∈ N.faces, TriStrict (sideL L f 0) (sideL L f 1) (sideL L f 2))
    (φ : Fin N.V × Fin N.V × Fin N.V → ℝ)
    (hgl : ∀ x y, DF N h₀ x y → DF N h₀ y x → EhatL L φ y x = -EhatL L φ x y) :
    ∃ z : Fin N.V → ℂ, ∀ x y, (x, y) ∈ N.dedges → z y - z x = EvecL h₀ L φ x y := by
  have h3 := three_le_deg hN hC hL h₀
  have hanti := fun x y (hxy : (x, y) ∈ N.dedges) => EvecL_swap hN (hL h₀) h3 L φ hgl hxy
  have hcyc := EvecL_cycle hN (hL h₀) h3 htri φ hgl
  obtain ⟨a, ha⟩ := exists_potential hN hC hL hE (fun x y => (EvecL h₀ L φ x y).re)
    (fun x y hxy => by beta_reduce; rw [hanti x y hxy, Complex.neg_re])
    (fun f hf => by
      have e := congrArg Complex.re (hcyc f hf)
      simpa only [Complex.add_re, Complex.zero_re] using e)
  obtain ⟨b, hb⟩ := exists_potential hN hC hL hE (fun x y => (EvecL h₀ L φ x y).im)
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

theorem faceEdgeL_ne_zero {L : Fin N.V → Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : TriStrict (sideL L f 0) (sideL L f 1) (sideL L f 2)) (j : Fin 3) : faceEdgeL L f j ≠ 0 := by
  rw [faceEdgeL]
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (sideL_pos hf _).ne') fun h => ?_
  have e := norm_dirL L f j
  rw [h, norm_zero] at e
  exact zero_ne_one e

theorem EvecL_of_DF {h₀ : Fin N.V} (L : Fin N.V → Fin N.V → ℝ) (φ : Fin N.V × Fin N.V × Fin N.V → ℝ)
    {x y : Fin N.V} (h : DF N h₀ x y) : EvecL h₀ L φ x y = EhatL L φ x y := by
  rw [EvecL, if_pos h]

/-- The turn at a vertex `p` whose edge to `pn` no disk face holds but whose edge from `pn` one does, whose edge from
`pp` no disk face holds but whose edge to `pp` one does, and each of whose other edges but the one to `h₀` both of
whose faces are disk faces. -/
theorem turn_coreL (hN : N.ClosedOriented) {h₀ : Fin N.V} {L : Fin N.V → Fin N.V → ℝ}
    (htri : ∀ f ∈ N.faces, TriStrict (sideL L f 0) (sideL L f 1) (sideL L f 2))
    (φ : Fin N.V × Fin N.V × Fin N.V → ℝ)
    (hgl : ∀ x y, DF N h₀ x y → DF N h₀ y x → EhatL L φ y x = -EhatL L φ x y) {p pn pp : Fin N.V}
    (hpn : (p, pn) ∈ N.dedges) (hpp : (p, pp) ∈ N.dedges) (hne : pn ≠ pp)
    (n1 : ¬DF N h₀ p pn) (d1 : DF N h₀ pn p) (n5 : ¬DF N h₀ pp p) (d5 : DF N h₀ p pp)
    (hother : ∀ y, (p, y) ∈ N.dedges → y ≠ pn → y ≠ pp → y ≠ h₀ → DF N h₀ p y ∧ DF N h₀ y p) :
    ∃ r : ℝ, 0 < r ∧ EhatL L φ p pp =
      (r : ℂ) * Complex.exp (((π - BlendLoad.cornerStar N
        (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else angleL L F j) p : ℝ) : ℂ) * Complex.I) *
        EhatL L φ pn p := by
  have hpn0 : pn ≠ h₀ := (DF_ne d1).1
  have hpp0 : pp ≠ h₀ := (DF_ne d5).2
  -- the factors on the out-edges, termwise
  have hterm : ∀ d ∈ N.dedges.filter (fun d => d.1 = p),
      (if DF N h₀ d.1 d.2 then -EhatL L φ d.1 d.2 else 1) * (if d.2 = pn then EhatL L φ pn p else 1) =
        (if DF N h₀ d.2 d.1 then EhatL L φ d.2 d.1 else 1) * (if d.2 = pp then -EhatL L φ p pp else 1) := by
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
      if DF N h₀ d.1 d.2 then -EhatL L φ d.1 d.2 else 1).prod =
      (N.faces.map fun f => ∏ j, if N.faceVertex f j = p then
        (if ∃ a, N.faceVertex f a = h₀ then 1 else -(Complex.exp ((φ f : ℂ) * Complex.I) * faceEdgeL L f j))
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
        rw [if_pos hD, if_neg hh, ← hj, EhatL_eq hN L φ hf]
    · rw [if_neg hj, if_neg hj]
  -- the in-edges' product over the corners at `p`
  have hin : ((N.dedges.filter fun d => d.1 = p).map fun d =>
      if DF N h₀ d.2 d.1 then EhatL L φ d.2 d.1 else 1).prod =
      (N.faces.map fun f => ∏ j, if N.faceVertex f j = p then
        (if ∃ a, N.faceVertex f a = h₀ then 1 else -(Complex.exp ((φ f : ℂ) * Complex.I) * faceEdgeL L f j))
        else 1).prod *
      (N.faces.map fun f => ∏ j, if N.faceVertex f j = p then
        (if ∃ a, N.faceVertex f a = h₀ then 1 else
          ((sideL L f (j + 1) / sideL L f (j + 2) : ℝ) : ℂ) *
            Complex.exp (((angleL L f j : ℝ) : ℂ) * Complex.I)) else 1).prod := by
    rw [show ((N.dedges.filter fun d => d.1 = p).map fun d =>
        if DF N h₀ d.2 d.1 then EhatL L φ d.2 d.1 else 1) =
        (((N.dedges.filter fun d => d.1 = p).map Prod.swap).map fun d =>
          if DF N h₀ d.1 d.2 then EhatL L φ d.1 d.2 else 1) by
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
        have e := EhatL_eq hN L φ hf (j + 2)
        rw [fin3_add_two_add_one, hj] at e
        rw [e, faceEdgeL, faceEdgeL, fin3_add_two_add_two, dir_add_twoL (htri f hf) j]
        have hs : ((sideL L f (j + 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sideL_pos (htri f hf) _).ne'
        rw [Complex.ofReal_div]
        field_simp
    · rw [if_neg hj, if_neg hj, if_neg hj, mul_one]
  -- the in-edges' turn and scale
  have hR : 0 < (N.faces.map fun f => ∏ j, if N.faceVertex f j = p then
      (if ∃ a, N.faceVertex f a = h₀ then 1 else sideL L f (j + 1) / sideL L f (j + 2)) else 1).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    apply Finset.prod_pos
    intro j _
    split_ifs
    · exact one_pos
    · exact div_pos (sideL_pos (htri f hf) _) (sideL_pos (htri f hf) _)
    · exact one_pos
  have hPC : (N.faces.map fun f => ∏ j, if N.faceVertex f j = p then
      (if ∃ a, N.faceVertex f a = h₀ then 1 else
        ((sideL L f (j + 1) / sideL L f (j + 2) : ℝ) : ℂ) *
          Complex.exp (((angleL L f j : ℝ) : ℂ) * Complex.I)) else 1).prod =
      (((N.faces.map fun f => ∏ j, if N.faceVertex f j = p then
        (if ∃ a, N.faceVertex f a = h₀ then 1 else sideL L f (j + 1) / sideL L f (j + 2)) else 1).prod : ℝ) : ℂ) *
        Complex.exp (((BlendLoad.cornerStar N
          (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else angleL L F j) p : ℝ) : ℂ) * Complex.I) := by
    rw [cast_lprod, BlendLoad.cornerStar, exp_lsum_mul_I, ← List.prod_map_mul]
    refine congrArg List.prod (List.map_congr_left fun f _ => ?_)
    beta_reduce
    rw [Complex.ofReal_prod, exp_fsum_mul_I, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  -- cancel the out-edges' product
  have hPA : (N.faces.map fun f => ∏ j, if N.faceVertex f j = p then
      (if ∃ a, N.faceVertex f a = h₀ then 1 else -(Complex.exp ((φ f : ℂ) * Complex.I) * faceEdgeL L f j))
        else 1).prod ≠ 0 := by
    apply List.prod_ne_zero
    intro h0
    obtain ⟨f, hf, hf0⟩ := List.mem_map.1 h0
    obtain ⟨j, -, hj0⟩ := Finset.prod_eq_zero_iff.1 hf0
    split_ifs at hj0
    all_goals first
      | exact one_ne_zero hj0
      | exact neg_ne_zero.2 (mul_ne_zero (Complex.exp_ne_zero _) (faceEdgeL_ne_zero (htri f hf) j)) hj0
  rw [hout, hin] at hprod
  exact ⟨_, inv_pos.2 hR, turn_algebra hR hPC (mul_left_cancel₀ hPA (hprod.trans (mul_assoc _ _ _)))⟩

/-- **(T).** At each pin `pᵢ`, the edge `pᵢ → pᵢ₋₁` is the edge `pᵢ₊₁ → pᵢ` turned by `π` less the sector at `pᵢ`
and scaled by a positive factor. -/
theorem turn_at_pinL (hN : N.ClosedOriented) {h₀ : Fin N.V} (hL : N.linkCycleB h₀ = true) (h3 : 3 ≤ N.deg h₀)
    {L : Fin N.V → Fin N.V → ℝ} (htri : ∀ f ∈ N.faces, TriStrict (sideL L f 0) (sideL L f 1) (sideL L f 2))
    (φ : Fin N.V × Fin N.V × Fin N.V → ℝ)
    (hgl : ∀ x y, DF N h₀ x y → DF N h₀ y x → EhatL L φ y x = -EhatL L φ x y) (i : ℕ) :
    ∃ r : ℝ, 0 < r ∧ EhatL L φ (N.lv h₀ i) (N.lv h₀ (i + N.deg h₀ - 1)) =
      (r : ℂ) * Complex.exp (((π - BlendLoad.cornerStar N
        (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else angleL L F j) (N.lv h₀ i) : ℝ) : ℂ) *
          Complex.I) * EhatL L φ (N.lv h₀ (i + 1)) (N.lv h₀ i) := by
  have hpos : 0 < N.deg h₀ := by omega
  have hni : N.lv h₀ (i + N.deg h₀ - 1 + 1) = N.lv h₀ i := by
    rw [show i + N.deg h₀ - 1 + 1 = i + N.deg h₀ by omega, lv_add_deg hN hL]
  have hpp' : (N.lv h₀ (i + N.deg h₀ - 1), N.lv h₀ i) ∈ N.dedges := by
    have e := (dedges_of_mem_linkArcs (lv_arc hN hL (i + N.deg h₀ - 1))).2.1
    rwa [hni] at e
  have hp0 : N.lv h₀ i ≠ h₀ := (lv_ne hN hL i).1.symm
  refine turn_coreL hN htri φ hgl (dedges_of_mem_linkArcs (lv_arc hN hL i)).2.1
    (show (N.lv h₀ i, N.lv h₀ (i + N.deg h₀ - 1)) ∈ N.dedges from (closedOriented_parts hN).2.1 _ hpp') ?_
    (not_DF_hex hN hL i) (DF_rev_arc hN hL h3 i) ?_ ?_ ?_
  · intro h
    rw [show i + N.deg h₀ - 1 = i + (N.deg h₀ - 1) by omega] at h
    have := lv_add_inj hN hL (by omega) (by omega) h
    omega
  · have e := not_DF_hex hN hL (i + N.deg h₀ - 1)
    rwa [hni] at e
  · have e := DF_rev_arc hN hL h3 (i + N.deg h₀ - 1)
    rwa [hni] at e
  · intro y hy h1 h2 h3'
    constructor
    · rcases DF_or_hex hN hL hy hp0 h3' with h | ⟨k, hk1, hk2⟩
      · exact h
      · exfalso
        apply h1
        rw [hk2]
        exact lv_add_congr hN hL hpos hk1.symm 1
    · rcases DF_or_hex hN hL (show (y, N.lv h₀ i) ∈ N.dedges from (closedOriented_parts hN).2.1 _ hy) h3' hp0
        with h | ⟨k, hk1, hk2⟩
      · exact h
      · exfalso
        apply h2
        rw [hk1]
        have e := lv_add_congr hN hL hpos hk2.symm (N.deg h₀ - 1)
        rw [show k + 1 + (N.deg h₀ - 1) = k + N.deg h₀ by omega, lv_add_deg hN hL] at e
        rw [e, show i + (N.deg h₀ - 1) = i + N.deg h₀ - 1 by omega]

/-! ## The development -/

/-- **(D) and (T)**, for symmetric lengths `L` with triangle inequalities on every face, flat at the free vertices
joined to the pins: a map of the vertices into the plane developing every disk face congruently and
counterclockwise, and turning at every pin `pᵢ` by `π` less its sector:
`z pᵢ₋₁ − z pᵢ = r e^{i(π − sector)} (z pᵢ − z pᵢ₊₁)`, `r > 0`. -/
theorem exists_developmentL (hN : N.ClosedOriented) (hC : N.connectedB = true) (hL : ∀ w, N.linkCycleB w = true)
    (hE : N.eulerB = true) {h₀ : Fin N.V} {L : Fin N.V → Fin N.V → ℝ}
    (hsym : ∀ x y, (x, y) ∈ N.dedges → L y x = L x y)
    (htri : ∀ f ∈ N.faces, TriStrict (sideL L f 0) (sideL L f 1) (sideL L f 2))
    (hPC : N.PinnedConnected (Finset.univ.filter fun v => v ≠ h₀ ∧ N.adjB h₀ v = false))
    (hF : ∀ v ∈ Finset.univ.filter (fun v => v ≠ h₀ ∧ N.adjB h₀ v = false),
      (N.faces.map fun f => ∑ j, if N.faceVertex f j = v then angleL L f j else 0).sum = 2 * π) :
    ∃ z : Fin N.V → ℂ,
      (∀ f ∈ N.faces, (¬∃ a, N.faceVertex f a = h₀) → ∀ j : Fin 3,
        ‖z (N.faceVertex f (j + 1)) - z (N.faceVertex f j)‖ = sideL L f (j + 2) ∧
          z (N.faceVertex f (j + 2)) - z (N.faceVertex f j) =
            ((sideL L f (j + 1) / sideL L f (j + 2) : ℝ) : ℂ) *
              Complex.exp (((angleL L f j : ℝ) : ℂ) * Complex.I) *
              (z (N.faceVertex f (j + 1)) - z (N.faceVertex f j))) ∧
      ∀ i : ℕ, ∃ r : ℝ, 0 < r ∧
        z (N.lv h₀ (i + N.deg h₀ - 1)) - z (N.lv h₀ i) =
          (r : ℂ) * Complex.exp (((π - BlendLoad.cornerStar N
            (fun F j => if ∃ a, N.faceVertex F a = h₀ then 0 else angleL L F j) (N.lv h₀ i) : ℝ) : ℂ) *
              Complex.I) * (z (N.lv h₀ i) - z (N.lv h₀ (i + 1))) := by
  have h3 := three_le_deg hN hC hL h₀
  obtain ⟨φ, hgl⟩ := exists_face_anglesL hN hC hL hE hsym htri hPC hF
  obtain ⟨z, hz⟩ := exists_zL hN hC hL hE htri φ hgl
  refine ⟨z, fun f hf hno j => ?_, fun i => ?_⟩
  · refine develop_of_faceEdgeL (htri f hf) (u := Complex.exp ((φ f : ℂ) * Complex.I))
      (Complex.norm_exp_ofReal_mul_I _) (fun k => ?_) j
    rw [hz _ _ (mem_dedges_of_mem hf (corner_mem_fedges f k)), EvecL_disk hN L φ hf hno]
  · obtain ⟨r, hr, he⟩ := turn_at_pinL hN (hL h₀) h3 htri φ hgl i
    have hni : N.lv h₀ (i + N.deg h₀ - 1 + 1) = N.lv h₀ i := by
      rw [show i + N.deg h₀ - 1 + 1 = i + N.deg h₀ by omega, lv_add_deg hN (hL h₀)]
    have hd5 : DF N h₀ (N.lv h₀ i) (N.lv h₀ (i + N.deg h₀ - 1)) := by
      have e := DF_rev_arc hN (hL h₀) h3 (i + N.deg h₀ - 1)
      rwa [hni] at e
    have hd1 := DF_rev_arc hN (hL h₀) h3 i
    rw [hz _ _ (mem_dedges_of_DF hd5), hz _ _ (mem_dedges_of_DF hd1), EvecL_of_DF L φ hd5, EvecL_of_DF L φ hd1]
    exact ⟨r, hr, he⟩

end

end IdealPrime.AsmDev

namespace IdealPrime

open FixedSep FixedSep.Develop AsmDev
open scoped Real

variable {N : Net}

/-- Three sides each positive and below the sum of the other two make a strict triangle. -/
theorem AsmDev.triStrict_of_forall {N : Net} {L : Fin N.V → Fin N.V → ℝ} {f : Fin N.V × Fin N.V × Fin N.V}
    (h : ∀ k : Fin 3, 0 < sideL L f k ∧ sideL L f k < sideL L f (k + 1) + sideL L f (k + 2)) :
    TriStrict (sideL L f 0) (sideL L f 1) (sideL L f 2) :=
  ⟨(h 0).1, (h 1).1, (h 2).1, (h 0).2, (h 1).2, (h 2).2⟩

namespace Realizable

variable (R : Realizable N)

/-! ## The auxiliary lengths -/

/-- A length above every `R.len`. -/
noncomputable def big : ℝ := 1 + ∑ x, ∑ y, |R.len x y|

/-- The auxiliary lengths: `R.len`, but `big` on the edges at `vinf`, so that the faces at `vinf` are triangles. -/
noncomputable def Lx (x y : Fin N.V) : ℝ := if x = R.vinf ∨ y = R.vinf then R.big else R.len x y

theorem big_pos : 0 < R.big := by
  unfold big
  positivity

theorem len_lt_big (x y : Fin N.V) : R.len x y < R.big := by
  have h1 : |R.len x y| ≤ ∑ y', |R.len x y'| :=
    Finset.single_le_sum (f := fun y' => |R.len x y'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
  have h2 : ∑ y', |R.len x y'| ≤ ∑ x', ∑ y', |R.len x' y'| :=
    Finset.single_le_sum (f := fun x' => ∑ y', |R.len x' y'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  unfold big
  linarith [le_abs_self (R.len x y)]

theorem Lx_symm {x y : Fin N.V} (h : (x, y) ∈ R.M.dedges) : R.Lx y x = R.Lx x y := by
  unfold Lx
  by_cases hx : x = R.vinf
  · rw [if_pos (Or.inr hx), if_pos (Or.inl hx)]
  · by_cases hy : y = R.vinf
    · rw [if_pos (Or.inl hy), if_pos (Or.inr hy)]
    · rw [if_neg (by tauto), if_neg (by tauto), R.len_symm h]

theorem fv_ne_vinf {t : Fin N.V × Fin N.V × Fin N.V} (hoff : OffInf R.vinf t) (k : Fin 3) :
    R.M.faceVertex t k ≠ R.vinf := by
  obtain ⟨h0, h1, h2⟩ := hoff
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

theorem sideL_eq_len {t : Fin N.V × Fin N.V × Fin N.V} (hoff : OffInf R.vinf t) (j : Fin 3) :
    sideL (N := R.M) R.Lx t j = R.len (R.M.faceVertex t (j + 1)) (R.M.faceVertex t (j + 2)) := by
  unfold sideL Lx
  rw [if_neg (by push Not; exact ⟨R.fv_ne_vinf hoff _, R.fv_ne_vinf hoff _⟩)]

/-- On a disk face the auxiliary side opposite corner `j` is `elen` of edge `j + 1`. -/
theorem sideL_disk {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) (hoff : OffInf R.vinf t) (j : Fin 3) :
    sideL (N := R.M) R.Lx t j = elen R.u R.lift t (j + 1).val := by
  rw [R.sideL_eq_len hoff, ← fin3_add_one_add_one, R.len_face ht]

/-- On a disk face the auxiliary angle is `R.ang` (`triAngle_swap`). -/
theorem angleL_disk {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) (hoff : OffInf R.vinf t) (j : Fin 3) :
    angleL (N := R.M) R.Lx t j = R.ang t j := by
  rw [angleL, R.sideL_disk ht hoff, R.sideL_disk ht hoff, R.sideL_disk ht hoff, ang, cornerAng_eq_triAngle,
    triAngle_swap (elen R.u R.lift t (j.val + 1))]
  fin_cases j
  · rfl
  · show triAngle (elen R.u R.lift t 2) (elen R.u R.lift t 0) (elen R.u R.lift t 1) =
      triAngle (elen R.u R.lift t 2) (elen R.u R.lift t 3) (elen R.u R.lift t 1)
    rw [elen_add_three _ _ t 0]
  · show triAngle (elen R.u R.lift t 0) (elen R.u R.lift t 1) (elen R.u R.lift t 2) =
      triAngle (elen R.u R.lift t 3) (elen R.u R.lift t 4) (elen R.u R.lift t 2)
    rw [elen_add_three _ _ t 0, elen_add_three _ _ t 1]

/-- The faces of `T` are triangles for `Lx`: disk faces by `tri`, faces at `vinf` (sides `big`, `big`, `ℓ`,
`0 < ℓ < big`) by construction. -/
theorem tri_Lx {t : Fin N.V × Fin N.V × Fin N.V} (ht : t ∈ R.T) :
    TriStrict (sideL (N := R.M) R.Lx t 0) (sideL (N := R.M) R.Lx t 1) (sideL (N := R.M) R.Lx t 2) := by
  by_cases hh : ∃ a, R.M.faceVertex t a = R.vinf
  · obtain ⟨a, ha⟩ := hh
    have hne1 : R.M.faceVertex t (a + 1) ≠ R.vinf := fun e =>
      absurd (corner_inj (N := R.M) R.closed ht (e.trans ha.symm)) (by fin_cases a <;> decide)
    have hne2 : R.M.faceVertex t (a + 2) ≠ R.vinf := fun e =>
      absurd (corner_inj (N := R.M) R.closed ht (e.trans ha.symm)) (by fin_cases a <;> decide)
    have hd : (R.M.faceVertex t (a + 1), R.M.faceVertex t (a + 2)) ∈ R.M.dedges := by
      have e := mem_dedges_of_mem (N := R.M) ht (corner_mem_fedges (N := R.M) t (a + 1))
      rwa [fin3_add_one_add_one] at e
    have sa : sideL (N := R.M) R.Lx t a = R.len (R.M.faceVertex t (a + 1)) (R.M.faceVertex t (a + 2)) := by
      unfold sideL Lx
      rw [if_neg (by push Not; exact ⟨hne1, hne2⟩)]
    have s1 : sideL (N := R.M) R.Lx t (a + 1) = R.big := by
      unfold sideL Lx
      rw [fin3_add_one_add_one, fin3_add_one_add_two, if_pos (Or.inr ha)]
    have s2 : sideL (N := R.M) R.Lx t (a + 2) = R.big := by
      unfold sideL Lx
      rw [fin3_add_two_add_one, fin3_add_two_add_two, if_pos (Or.inl ha)]
    have hl := R.len_pos hd
    have hb := R.len_lt_big (R.M.faceVertex t (a + 1)) (R.M.faceVertex t (a + 2))
    refine AsmDev.triStrict_of_forall fun k => ?_
    rcases (show k = a ∨ k = a + 1 ∨ k = a + 2 by fin_cases k <;> fin_cases a <;> decide) with rfl | rfl | rfl
    · rw [sa, s1, s2]
      constructor <;> linarith
    · rw [fin3_add_one_add_one, fin3_add_one_add_two, s1, s2, sa]
      constructor <;> linarith
    · rw [fin3_add_two_add_one, fin3_add_two_add_two, s2, sa, s1]
      constructor <;> linarith
  · have hoff := R.offInf_of_not hh
    rw [R.sideL_disk ht hoff, R.sideL_disk ht hoff, R.sideL_disk ht hoff]
    show TriStrict (elen R.u R.lift t 1) (elen R.u R.lift t 2) (elen R.u R.lift t 0)
    have h0 := R.tri t ht hoff 0
    have h1 := R.tri t ht hoff 1
    have h2 := R.tri t ht hoff 2
    rw [show (1 : ℕ) + 2 = 0 + 3 by rfl, elen_add_three] at h1
    rw [show (2 : ℕ) + 1 = 0 + 3 by rfl, show (2 : ℕ) + 2 = 1 + 3 by rfl, elen_add_three, elen_add_three] at h2
    exact ⟨R.elen_pos ht _, R.elen_pos ht _, R.elen_pos ht _, by linarith, by linarith, by linarith⟩

/-- The masked angle sum of `Lx` at any vertex is `angSum`. -/
theorem cornerStar_masked (p : Fin N.V) :
    BlendLoad.cornerStar R.M
        (fun F j => if ∃ a, R.M.faceVertex F a = R.vinf then 0 else angleL (N := R.M) R.Lx F j) p =
      angSum R.T R.u R.lift R.vinf p := by
  unfold BlendLoad.cornerStar angSum
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  by_cases hh : ∃ a, R.M.faceVertex t a = R.vinf
  · have hoff : ¬OffInf R.vinf t := fun hoff => by
      obtain ⟨a, ha⟩ := hh
      exact R.fv_ne_vinf hoff a ha
    rw [if_neg hoff]
    simp only [if_pos hh, ite_self, Finset.sum_const_zero]
  · have hoff := R.offInf_of_not hh
    rw [if_pos hoff]
    have e : ∀ i : Fin 3, (if R.M.faceVertex t i = p then
        (if ∃ a, R.M.faceVertex t a = R.vinf then 0 else angleL (N := R.M) R.Lx t i) else 0) =
        (if (rot3^[i.val] t).1 = p then cornerAng R.u R.lift t i.val else 0) := by
      intro i
      rw [if_neg hh, R.angleL_disk ht hoff, R.rot3_iter_eq]
      rfl
    rw [Finset.sum_congr rfl fun i _ => e i, Fin.sum_univ_three]
    simp [List.range_succ, add_assoc]

/-- Flatness of `Lx` at the free vertices: their faces are disk faces, and `R.flat`. -/
theorem flat_Lx (v : Fin N.V)
    (hv : v ∈ Finset.univ.filter fun v => v ≠ R.vinf ∧ R.M.adjB R.vinf v = false) :
    (R.M.faces.map fun f => ∑ j, if R.M.faceVertex f j = v then angleL (N := R.M) R.Lx f j else 0).sum =
      2 * π := by
  obtain ⟨-, hne, hadj⟩ := Finset.mem_filter.1 hv
  have hnadj : ¬AdjInf R.T R.vinf v := fun h => by
    have e := (adjB_of_dedge (N := R.M) ((R.adjInf_iff v).1 h)).2
    rw [hadj] at e
    exact Bool.noConfusion e
  rw [← R.flat v hne hnadj, ← R.cornerStar_masked]
  unfold BlendLoad.cornerStar
  refine congrArg List.sum (List.map_congr_left fun f hf => Finset.sum_congr rfl fun j _ => ?_)
  dsimp only
  by_cases h1 : R.M.faceVertex f j = v
  · by_cases h2 : ∃ a, R.M.faceVertex f a = R.vinf
    · exact absurd h2 (disk_of_free_corner (N := R.M) R.closed hf (a := j) (by rw [h1]; exact hne)
        (by rw [h1]; exact hadj))
    · rw [if_pos h1, if_pos h1, if_neg h2]
  · rw [if_neg h1, if_neg h1]

/-- Every free vertex is joined to `vinf`: the vertices joined to `vinf` are closed under adjacency, so they are all
of them. -/
theorem pinned :
    R.M.PinnedConnected (Finset.univ.filter fun v => v ≠ R.vinf ∧ R.M.adjB R.vinf v = false) := by
  classical
  have hall : (Finset.univ.filter fun w =>
      Relation.ReflTransGen (fun a b => R.M.adjB a b = true) w R.vinf) = Finset.univ := by
    refine eq_univ_of_adj_closed (N := R.M) R.connectedM
      ⟨R.vinf, Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩ ?_
    intro u w hu huw
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    exact Relation.ReflTransGen.head (by rw [adjB_comm]; exact huw) (Finset.mem_filter.1 hu).2
  intro v _
  refine ⟨R.vinf, fun h => (Finset.mem_filter.1 h).2.1 rfl, ?_⟩
  have h := Finset.mem_univ v
  rw [← hall] at h
  exact (Finset.mem_filter.1 h).2

/-- **A2, the development.** The faces off `vinf` develop into the plane with the lengths `R.len` and the angles
`R.ang`, and the boundary turns at each pin `p` by `π − angSum p`. -/
theorem exists_development :
    ∃ z : Fin N.V → ℂ, Embed.Developed R.M R.vinf z R.ang ∧
      (∀ t ∈ R.T, OffInf R.vinf t → ∀ j : Fin 3,
        ‖z (R.M.faceVertex t (j + 1)) - z (R.M.faceVertex t j)‖ =
          R.len (R.M.faceVertex t j) (R.M.faceVertex t (j + 1))) ∧
      TurningN R.M R.vinf (R.M.deg R.vinf) z (fun p => π - angSum R.T R.u R.lift R.vinf p) := by
  obtain ⟨z, hD, hT⟩ := exists_developmentL (N := R.M) R.closed R.connectedM R.linkCycleM R.eulerM
    (h₀ := R.vinf) (L := R.Lx) (fun x y h => R.Lx_symm h) (fun t ht => R.tri_Lx ht) R.pinned
    (fun v hv => R.flat_Lx v hv)
  refine ⟨z, fun f hf hno j => ?_, fun t ht hoff j => ?_, ⟨fun i => ?_, R.turn_sum⟩⟩
  · obtain ⟨h1, h2⟩ := hD f hf hno j
    have hoff := R.offInf_of_not hno
    have hs := R.tri_Lx hf
    refine ⟨fun e => ?_, R.cornerAng_pos hf hoff _, R.cornerAng_lt_pi hf hoff _,
      sideL (N := R.M) R.Lx f (j + 1) / sideL (N := R.M) R.Lx f (j + 2),
      div_pos (sideL_pos hs (j + 1)) (sideL_pos hs (j + 2)), ?_⟩
    · rw [e, sub_self, norm_zero] at h1
      exact (sideL_pos hs _).ne h1
    · rw [h2, R.angleL_disk hf hoff]
  · have hno : ¬∃ a, R.M.faceVertex t a = R.vinf := fun ⟨a, ha⟩ => R.fv_ne_vinf hoff a ha
    rw [(hD t ht hno j).1, R.sideL_eq_len hoff, fin3_add_two_add_one, fin3_add_two_add_two]
  · obtain ⟨r, hr, he⟩ := hT i
    rw [R.cornerStar_masked] at he
    exact ⟨(R.turn_mem i).1, (R.turn_mem i).2, r, hr, he⟩

end Realizable

end IdealPrime
